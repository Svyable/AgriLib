-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.RobustTail
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Adaptive stopping under a single ex ante tail criterion

A leaf gives total scenario losses, including all delays incurred on its path.
At a choice the controller commits to one child before any further observation.
At a signal the observed bit determines which child policy to follow. In
particular, choosing between a leaf and a signal models stopping or waiting.
No independence or positive probability of reaching a history is required.

A Rockafellar–Uryasev threshold is fixed at the root. Bellman recursion then
uses *unnormalized* excess charges, with the same threshold at every depth.
-/
@[expose] public noncomputable section
namespace AgriLib.Risk

/-- Finite decision tree. A choice can offer different experiments or a stop. -/
inductive StopTree (S : Type*) where
  | stop (loss : S → ℝ)
  | choose (left right : StopTree S)
  | observe (bit : S → Bool) (yes no : StopTree S)

namespace StopTree
variable {S : Type*}

/-- A loss vector is attainable by a deterministic nonanticipating rule. -/
def Allows : StopTree S → (S → ℝ) → Prop
  | .stop x, y => y = x
  | .choose l r, y => l.Allows y ∨ r.Allows y
  | .observe b l r, y => ∃ u v, l.Allows u ∧ r.Allows v ∧
      y = fun i => if b i then u i else v i

variable [Fintype S]

/-- The charge entering the common threshold objective. -/
def excess (c : S → ℝ) (t : ℝ) (x : S → ℝ) : ℝ :=
  ∑ i, c i * max 0 (x i - t)

/-- Dynamic program. A signal splits the caps without conditioning the law. -/
def cost : StopTree S → (S → ℝ) → ℝ → ℝ
  | .stop x, c, t => excess c t x
  | .choose l r, c, t => min (l.cost c t) (r.cost c t)
  | .observe b l r, c, t =>
      l.cost (fun i => if b i then c i else 0) t +
      r.cost (fun i => if b i then 0 else c i) t

private theorem split_charge (c : S → ℝ) (t : ℝ) (b : S → Bool) (x y : S → ℝ) :
    excess c t (fun i => if b i then x i else y i) =
      excess (fun i => if b i then c i else 0) t x +
      excess (fun i => if b i then 0 else c i) t y := by
  unfold excess
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : b i <;> simp [h]

/-- Bellman optimality and attainment at every threshold. -/
theorem cost_exact (T : StopTree S) (c : S → ℝ) (t : ℝ) :
    (∀ x, T.Allows x → T.cost c t ≤ excess c t x) ∧
    ∃ x, T.Allows x ∧ excess c t x = T.cost c t := by
  induction T generalizing c with
  | stop x => simp [Allows, cost]
  | choose l r il ir =>
    obtain ⟨hl, u, hu, eu⟩ := il c
    obtain ⟨hr, v, hv, ev⟩ := ir c
    simp only [Allows, cost]
    constructor
    · rintro x (h | h)
      · exact (min_le_left _ _).trans (hl x h)
      · exact (min_le_right _ _).trans (hr x h)
    · rcases le_total (l.cost c t) (r.cost c t) with h | h
      · exact ⟨u, Or.inl hu, eu.trans (min_eq_left h).symm⟩
      · exact ⟨v, Or.inr hv, ev.trans (min_eq_right h).symm⟩
  | observe b l r il ir =>
    obtain ⟨hl, u, hu, eu⟩ := il (fun i => if b i then c i else 0)
    obtain ⟨hr, v, hv, ev⟩ := ir (fun i => if b i then 0 else c i)
    simp only [Allows, cost]
    constructor
    · rintro x ⟨a, d, ha, hd, rfl⟩
      rw [split_charge]
      exact add_le_add (hl a ha) (hr d hd)
    · exact ⟨_, ⟨u, v, hu, hv, rfl⟩, (split_charge c t b u v).trans (congrArg₂ (· + ·) eu ev)⟩

/-- All potential loss breakpoints, plus the fallback used by tailCut. -/
def grid : StopTree S → Finset ℝ
  | .stop x => insert 0 (Finset.univ.image x)
  | .choose l r | .observe _ l r => l.grid ∪ r.grid

theorem zero_mem (T : StopTree S) : (0 : ℝ) ∈ T.grid := by
  induction T <;> simp_all [grid]

private theorem in_grid (T : StopTree S) (x : S → ℝ) (h : T.Allows x) (i : S) :
    x i ∈ T.grid := by
  induction T generalizing x with
  | stop y =>
    rw [Allows] at h
    subst x
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem y (Finset.mem_univ i))
  | choose l r il ir =>
    rw [Allows] at h
    rw [grid, Finset.mem_union]
    exact h.imp (il x) (ir x)
  | observe b l r il ir =>
    rw [Allows] at h
    obtain ⟨u, v, hu, hv, rfl⟩ := h
    rw [grid, Finset.mem_union]
    change (if b i then u i else v i) ∈ l.grid ∨ (if b i then u i else v i) ∈ r.grid
    cases e : b i
    · exact Or.inr (ir v hv)
    · exact Or.inl (il u hu)

private theorem cut_mem (T : StopTree S) (c x : S → ℝ) (τ : ℝ) (h : T.Allows x) :
    tailCut c x τ ∈ T.grid := by
  unfold tailCut
  dsimp only
  split
  · rename_i ne
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.max'_mem _ ne)).1
    exact hi ▸ T.in_grid x h i
  · exact T.zero_mem

/-- Optimal robust loss requires one backward pass per distinct breakpoint. -/
def value (T : StopTree S) (c : S → ℝ) (τ : ℝ) : ℝ :=
  T.grid.inf' ⟨0, T.zero_mem⟩ fun t => t + T.cost c t / τ

variable (T : StopTree S) (c : S → ℝ) (τ : ℝ)

/-- Every feasible policy gives an upper bound on the swept value. -/
theorem value_le (ht : 0 < τ) (x : S → ℝ) (hx : T.Allows x) :
    T.value c τ ≤ tailMean c x τ := by
  let t := tailCut c x τ
  have h : T.value c τ ≤ t + T.cost c t / τ :=
    Finset.inf'_le (fun z => z + T.cost c z / τ) (T.cut_mem c x τ hx)
  exact h.trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right ((T.cost_exact c t).1 x hx) ht.le))

/-- The minimizing threshold and the minimizing policy can be chosen together. -/
theorem attain (hn : ∀ i, 0 ≤ c i) (ht : 0 < τ) (hc : τ ≤ ∑ i, c i) :
    ∃ t ∈ T.grid, ∃ x, T.Allows x ∧ excess c t x = T.cost c t ∧
      t + T.cost c t / τ = T.value c τ ∧ tailMean c x τ = T.value c τ := by
  obtain ⟨t, hmem, he⟩ := Finset.exists_mem_eq_inf' (show T.grid.Nonempty from
    ⟨0, T.zero_mem⟩) (fun z => z + T.cost c z / τ)
  obtain ⟨x, hx, hx'⟩ := (T.cost_exact c t).2
  obtain ⟨_, _, _, _, hmin, _⟩ := tail_duality c x τ hn ht hc
  have e : tailRiskAtThreshold c x τ t = T.value c τ := by
    change t + excess c t x / τ = T.value c τ
    rw [hx']
    exact he.symm
  exact ⟨t, hmem, x, hx, hx', he.symm,
    le_antisymm ((hmin t).trans_eq e) (T.value_le c τ ht x hx)⟩

/-- Under probability ceilings, the Bellman value is the least guarantee
against one ex ante law. The maximizing law may depend on the policy. -/
theorem guarantee_iff (hn : ∀ i, 0 ≤ c i) (hc : 1 ≤ ∑ i, c i)
    (ht : 0 < τ) (hu : τ ≤ 1) (k : ℝ) :
    (∃ x, T.Allows x ∧ ∀ p, CappedLaw c p → tailMean p x τ ≤ k) ↔
      T.value c τ ≤ k := by
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨p, hp, he, _⟩ := (robust_tail c x τ hn hc ht hu).2
    exact (T.value_le c τ ht x hx).trans (he.ge.trans (h p hp))
  · intro h
    obtain ⟨_, _, x, hx, _, _, he⟩ := T.attain c τ hn ht (hu.trans hc)
    exact ⟨x, hx, fun p hp => ((robust_tail c x τ hn hc ht hu).1 p hp).trans
      (he.le.trans h)⟩

/-- Stop now or enter an arbitrary adaptive continuation. -/
theorem choose_value (W : StopTree S) (hn : ∀ i, 0 ≤ c i) (ht : 0 < τ)
    (hc : τ ≤ ∑ i, c i) :
    (choose T W).value c τ = min (T.value c τ) (W.value c τ) := by
  obtain ⟨_, _, x, hx, _, _, ex⟩ := T.attain c τ hn ht hc
  obtain ⟨_, _, y, hy, _, _, ey⟩ := W.attain c τ hn ht hc
  obtain ⟨_, _, z, hz, _, _, ez⟩ := (choose T W).attain c τ hn ht hc
  apply le_antisymm
  · apply le_min
    · exact ((choose T W).value_le c τ ht x (by rw [Allows]; exact Or.inl hx)).trans_eq ex
    · exact ((choose T W).value_le c τ ht y (by rw [Allows]; exact Or.inr hy)).trans_eq ey
  · rw [Allows] at hz
    rcases hz with h | h
    · exact (min_le_left _ _).trans ((T.value_le c τ ht z h).trans_eq ez)
    · exact (min_le_right _ _).trans ((W.value_le c τ ht z h).trans_eq ez)

/-- W starts with the new observation and may stop at different later dates
on each branch. Delay damage may already be in its leaves. An additional
uniform charge d is measured in the same loss units. Equality permits waiting. -/
theorem worth_waiting_iff (b : S → Bool) (yes no : StopTree S)
    (hn : ∀ i, 0 ≤ c i) (hc : 1 ≤ ∑ i, c i) (ht : 0 < τ) (hu : τ ≤ 1) (d : ℝ) :
    (∃ x, (observe b yes no).Allows x ∧
      ∀ p, CappedLaw c p → d + tailMean p x τ ≤ T.value c τ) ↔
    d ≤ T.value c τ - (observe b yes no).value c τ := by
  let W := observe b yes no
  have h := W.guarantee_iff c τ hn hc ht hu (T.value c τ - d)
  simp only [le_sub_iff_add_le, add_comm d] at h ⊢
  exact h

end StopTree
end AgriLib.Risk
