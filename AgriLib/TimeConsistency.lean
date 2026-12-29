-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.AdaptiveStop
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Replanning with a fresh tail budget

At each decision evaluate the two *unrestricted* continuation trees under
the current caps. Future selves repeat this operation. This models naive
replanning. The update is a parameter because caps alone do not specify
which conditional model a decision maker will use. A robust interpretation
requires feasible caps at each live history. Null histories may use any
fallback since their outcomes have zero weight at the root.
-/
@[expose] public noncomputable section
namespace AgriLib.Risk.StopTree
open scoped Classical
variable {S : Type*} [Fintype S]

/-- Reweight caps on the observed cell to unit mass. For a prior this
is ordinary conditioning on positive mass. Otherwise this is a specific
model choice. Keep the old model as the null-cell fallback. -/
def normalizeCell (c : S → ℝ) (b : S → Bool) (a : Bool) : S → ℝ :=
  let w := fun i => if b i = a then c i else 0
  let m := ∑ i, w i
  if 0 < m then fun i => w i / m else c

variable (update : (S → ℝ) → (S → Bool) → Bool → S → ℝ) (τ : ℝ)

/-- All realized losses, retaining both actions in a conditional tie. -/
def restart : StopTree S → (S → ℝ) → Finset (S → ℝ)
  | .stop x, _ => {x}
  | .choose l r, c =>
    if l.value c τ < r.value c τ then restart l c
    else if r.value c τ < l.value c τ then restart r c
    else restart l c ∪ restart r c
  | .observe b l r, c =>
    ((restart l (update c b true)) ×ˢ (restart r (update c b false))).image
      (fun p i => if b i then p.1 i else p.2 i)

variable (T : StopTree S) (c : S → ℝ)

theorem restart_nonempty : (restart update τ T c).Nonempty := by
  induction T generalizing c with
  | stop x => simp [restart]
  | choose l r il ir =>
    rw [restart]
    split
    · exact il c
    split
    · exact ir c
    obtain ⟨x, hx⟩ := il c
    exact ⟨x, Finset.mem_union_left _ hx⟩
  | observe b l r il ir =>
    rw [restart]
    exact ((il _).product (ir _)).image _

theorem restart_allows (x : S → ℝ) (hx : x ∈ restart update τ T c) : T.Allows x := by
  induction T generalizing c x with
  | stop y => simpa [restart, Allows] using hx
  | choose l r il ir =>
    rw [restart] at hx
    rw [Allows]
    split at hx
    · exact Or.inl (il c x hx)
    split at hx
    · exact Or.inr (ir c x hx)
    exact (Finset.mem_union.mp hx).imp (il c x) (ir c x)
  | observe b l r il ir =>
    rw [restart] at hx
    obtain ⟨⟨u, v⟩, h, rfl⟩ := Finset.mem_image.mp hx
    rw [Allows]
    exact ⟨u, v, il _ u (Finset.mem_product.mp h).1, ir _ v (Finset.mem_product.mp h).2, rfl⟩

/-- A single root-optimal threshold simultaneously certifies every
decision of this particular realized policy, in aggregate. -/
def Aligned (x : S → ℝ) : Prop :=
  ∃ t ∈ T.grid, t + T.cost c t / τ = T.value c τ ∧ excess c t x = T.cost c t

/-- Evaluate the two nonnegative charges at the restarted policy's own cut.
The first prices threshold drift, the second prices suboptimal choices. -/
theorem loss_split (ht : 0 < τ) (x : S → ℝ) (hx : T.Allows x) :
    let t := tailCut c x τ
    let a := t + T.cost c t / τ - T.value c τ
    let d := (excess c t x - T.cost c t) / τ
    0 ≤ a ∧ 0 ≤ d ∧ tailMean c x τ - T.value c τ = a + d := by
  intro t a d
  refine ⟨sub_nonneg.mpr (Finset.inf'_le (fun z => z + T.cost c z / τ)
    (T.cut_mem c x τ hx)), div_nonneg (sub_nonneg.mpr ((T.cost_exact c t).1 x hx)) ht.le, ?_⟩
  change t + excess c t x / τ - T.value c τ =
    t + T.cost c t / τ - T.value c τ + (excess c t x - T.cost c t) / τ
  rw [sub_div]
  linarith

theorem aligned_iff (hn : ∀ i, 0 ≤ c i) (ht : 0 < τ) (hc : τ ≤ ∑ i, c i)
    (x : S → ℝ) (hx : T.Allows x) :
    Aligned τ T c x ↔ tailMean c x τ = T.value c τ := by
  constructor
  · rintro ⟨t, _, he, hx'⟩
    obtain ⟨_, _, _, _, hm, _⟩ := tail_duality c x τ hn ht hc
    apply le_antisymm _ (T.value_le c τ ht x hx)
    apply (hm t).trans
    change t + excess c t x / τ ≤ T.value c τ
    rw [hx', he]
  · intro e
    obtain ⟨ha, hd, hs⟩ := loss_split τ T c ht x hx
    refine ⟨_, T.cut_mem c x τ hx, ?_, ?_⟩
    · linarith
    · have hz : (excess c (tailCut c x τ) x - T.cost c (tailCut c x τ)) / τ = 0 := by
        linarith
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right ht.ne')

/-- The smallest uniform indemnity over conditional tie resolutions. -/
def damage : ℝ :=
  (restart update τ T c).sup' (restart_nonempty update τ T c)
    (fun x => tailMean c x τ - T.value c τ)

/-- One restart and one feasible original law attain the bound jointly. -/
theorem sharp_damage (hn : ∀ i, 0 ≤ c i) (ht : 0 < τ) (hu : τ ≤ 1)
    (hc : 1 ≤ ∑ i, c i) :
    (∀ x ∈ restart update τ T c, ∀ p, CappedLaw c p →
      tailMean p x τ - T.value c τ ≤ damage update τ T c) ∧
    ∃ x ∈ restart update τ T c, ∃ p, CappedLaw c p ∧
      tailMean p x τ - T.value c τ = damage update τ T c := by
  constructor
  · intro x hx p hp
    exact (sub_le_sub ((robust_tail c x τ hn hc ht hu).1 p hp) (le_refl (T.value c τ))).trans
      (Finset.le_sup' (fun y => tailMean c y τ - T.value c τ) hx)
  · obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_sup' (restart_nonempty update τ T c)
      (fun y => tailMean c y τ - T.value c τ)
    obtain ⟨p, hp, ep, _⟩ := (robust_tail c x τ hn hc ht hu).2
    exact ⟨x, hx, p, hp, by rw [ep]; exact he.symm⟩

/-- Strong time consistency in value, including all local ties. -/
theorem consistent_iff (hn : ∀ i, 0 ≤ c i) (ht : 0 < τ) (hc : τ ≤ ∑ i, c i) :
    damage update τ T c = 0 ↔ ∀ x ∈ restart update τ T c, Aligned τ T c x := by
  constructor
  · intro h x hx
    have ha := restart_allows update τ T c x hx
    apply (aligned_iff τ T c hn ht hc x ha).mpr
    have bound : tailMean c x τ - T.value c τ ≤ damage update τ T c :=
      Finset.le_sup' (fun y => tailMean c y τ - T.value c τ) hx
    rw [h] at bound
    exact le_antisymm (sub_nonpos.mp bound) (T.value_le c τ ht x ha)
  · intro h
    obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_sup' (restart_nonempty update τ T c)
      (fun y => tailMean c y τ - T.value c τ)
    exact he.trans (sub_eq_zero.mpr ((aligned_iff τ T c hn ht hc x
      (restart_allows update τ T c x hx)).mp (h x hx)))

/-- Weak consistency permits selecting a favorable conditional tie. -/
theorem compatible_iff (hn : ∀ i, 0 ≤ c i) (ht : 0 < τ) (hc : τ ≤ ∑ i, c i) :
    (∃ x ∈ restart update τ T c, tailMean c x τ = T.value c τ) ↔
    ∃ x ∈ restart update τ T c, Aligned τ T c x := by
  constructor
  · rintro ⟨x, hx, he⟩
    exact ⟨x, hx, (aligned_iff τ T c hn ht hc x (restart_allows update τ T c x hx)).mpr he⟩
  · rintro ⟨x, hx, he⟩
    exact ⟨x, hx, (aligned_iff τ T c hn ht hc x (restart_allows update τ T c x hx)).mp he⟩

end AgriLib.Risk.StopTree
