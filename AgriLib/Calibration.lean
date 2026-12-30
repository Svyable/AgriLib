-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.Endpoint
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Scheduling independent calibration checks

Each history has a true posterior p and an operational belief q. A check
replaces q by p immediately before a choice or signal. The corrected law
propagates until the next update. Local decisions compare unrestricted
continuations as in restart. The planner commits to a contingent schedule
before seeing the state. A path pays for its own checks, and either child
may use the full remaining allowance. All ties are adversarial.

Keep whole loss profiles through the recursion. Minimizing separate
conditional tail means would discard the common root tail criterion.
-/
@[expose] public noncomputable section
namespace AgriLib.Risk.StopTree.Calibration
open scoped Classical

inductive Plan where
  | done
  | fork (checkNow : Bool) (left right : Plan)

open Plan

/-- Maximum number of checks on any path, including off-policy paths. -/
def usage : Plan → ℕ
  | done => 0
  | fork a x y => max (usage x) (usage y) + (if a then 1 else 0)

variable {S : Type*}

def fits : StopTree S → Plan → Prop
  | .stop _, done => True
  | .choose l r, fork _ x y | .observe _ l r, fork _ x y => fits l x ∧ fits r y
  | _, _ => False

private def combine (a : Bool) (L R : Finset Plan) : Finset Plan :=
  (L ×ˢ R).image (fun z => fork a z.1 z.2)

/-- Budget-indexed construction. The second product spends a check now. -/
def plans : StopTree S → ℕ → Finset Plan
  | .stop _, _ => {done}
  | .choose l r, k | .observe _ l r, k =>
    combine false (plans l k) (plans r k) ∪
      if k = 0 then ∅ else combine true (plans l (k-1)) (plans r (k-1))

theorem plans_exact (T : StopTree S) (s : Plan) (k : ℕ) :
    s ∈ plans T k ↔ fits T s ∧ usage s ≤ k := by
  induction T generalizing s k with
  | stop x => cases s <;> simp [plans, fits, usage]
  | choose l r il ir | observe _ l r il ir =>
    cases s with
    | done => cases k <;> simp [plans, combine, fits]
    | fork a x y =>
      cases a <;> cases k <;>
        simp [plans, combine, fits, usage, il, ir, max_le_iff, and_assoc,
          and_left_comm, and_comm]

def skip : StopTree S → Plan
  | .stop _ => done
  | .choose l r | .observe _ l r => fork false (skip l) (skip r)

theorem skip_mem (T : StopTree S) (k : ℕ) : skip T ∈ plans T k := by
  induction T with
  | stop x => simp [skip, plans]
  | choose l r il ir | observe _ l r il ir =>
    rw [skip, plans]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(_, _), Finset.mem_product.mpr ⟨il, ir⟩, rfl⟩)

def check : Plan → Bool
  | done => false
  | fork a _ _ => a

def left : Plan → Plan
  | done => done
  | fork _ x _ => x

def right : Plan → Plan
  | done => done
  | fork _ _ y => y

variable [Fintype S] (u : (S → ℝ) → (S → Bool) → Bool → S → ℝ) (τ : ℝ)

/-- The losses that can arise under a schedule, allowing all tie resolutions. -/
def run : StopTree S → Plan → (S → ℝ) → (S → ℝ) → Finset (S → ℝ)
  | .stop x, _, _, _ => {x}
  | .choose l r, s, p, q =>
    let w := if check s then p else q
    let L := run l (left s) p w
    let R := run r (right s) p w
    if l.value w τ < r.value w τ then L
    else if r.value w τ < l.value w τ then R else L ∪ R
  | .observe b l r, s, p, q =>
    let w := if check s then p else q
    let L := run l (left s) (normalizeCell p b true) (u w b true)
    let R := run r (right s) (normalizeCell p b false) (u w b false)
    (L ×ˢ R).image (fun z i => if b i then z.1 i else z.2 i)

variable (T : StopTree S) (s : Plan) (p q : S → ℝ)

theorem run_nonempty : (run u τ T s p q).Nonempty := by
  induction T generalizing s p q with
  | stop x => simp [run]
  | choose l r il ir =>
    rw [run]
    dsimp only
    split
    · exact il _ _ _
    split
    · exact ir _ _ _
    exact (il _ _ _).mono Finset.subset_union_left
  | observe b l r il ir =>
    rw [run]
    exact ((il _ _ _).product (ir _ _ _)).image _

theorem run_allows (x : S → ℝ) (hx : x ∈ run u τ T s p q) : T.Allows x := by
  induction T generalizing s p q x with
  | stop y => simpa [run, Allows] using hx
  | choose l r il ir =>
    rw [run] at hx
    dsimp only at hx
    rw [Allows]
    split at hx
    · exact Or.inl (il _ _ _ _ hx)
    split at hx
    · exact Or.inr (ir _ _ _ _ hx)
    rcases Finset.mem_union.mp hx with h | h
    · exact Or.inl (il _ _ _ _ h)
    · exact Or.inr (ir _ _ _ _ h)
  | observe b l r il ir =>
    rw [run] at hx
    obtain ⟨⟨a, d⟩, h, rfl⟩ := Finset.mem_image.mp hx
    rw [Allows]
    exact ⟨a, d, il _ _ _ _ (Finset.mem_product.mp h).1,
      ir _ _ _ _ (Finset.mem_product.mp h).2, rfl⟩

theorem skip_run : run u τ T (skip T) p q = restart u τ T q := by
  induction T generalizing p q with
  | stop x => simp [run, restart]
  | choose l r il ir | observe _ l r il ir =>
    simp only [skip, run, check, left, right, Bool.false_eq_true, ite_false, il, ir, restart]

/-- Original risk above the ex ante commitment optimum. -/
def loss : ℝ :=
  (run u τ T s p q).sup' (run_nonempty u τ T s p q)
    (fun x => tailMean p x τ - T.value p τ)

theorem skip_loss : loss u τ T (skip T) p p = damage u τ T p := by
  unfold loss damage
  simp only [skip_run]

def optimum (k : ℕ) : ℝ :=
  (plans T k).inf' ⟨_, skip_mem T k⟩ (fun a => loss u τ T a p q)

/-- A concrete schedule attains the minimum, and one of its possible
outcomes attains the worst loss. Every competing plan has a worst case
at least that large. -/
theorem optimal_timing (k : ℕ) :
    ∃ a, fits T a ∧ usage a ≤ k ∧
      (∀ y ∈ run u τ T a p q, tailMean p y τ - T.value p τ ≤ optimum u τ T p q k) ∧
      (∃ x ∈ run u τ T a p q, tailMean p x τ - T.value p τ = optimum u τ T p q k) ∧
      ∀ b, fits T b → usage b ≤ k →
        ∃ z ∈ run u τ T b p q, optimum u τ T p q k ≤ tailMean p z τ - T.value p τ := by
  obtain ⟨a, ha, ea⟩ := Finset.exists_mem_eq_inf' (show (plans T k).Nonempty from
    ⟨_, skip_mem T k⟩) (fun b => loss u τ T b p q)
  have e : optimum u τ T p q k = loss u τ T a p q := ea
  have h := (plans_exact T a k).mp ha
  refine ⟨a, h.1, h.2, ?_, ?_, ?_⟩
  · intro y hy
    rw [e]
    exact Finset.le_sup' (fun x => tailMean p x τ - T.value p τ) hy
  · obtain ⟨x, hx, ex⟩ := Finset.exists_mem_eq_sup' (run_nonempty u τ T a p q)
      (fun y => tailMean p y τ - T.value p τ)
    exact ⟨x, hx, (e.trans ex).symm⟩
  · intro b hb hk
    obtain ⟨z, hz, ez⟩ := Finset.exists_mem_eq_sup' (run_nonempty u τ T b p q)
      (fun y => tailMean p y τ - T.value p τ)
    have hle : optimum u τ T p q k ≤ loss u τ T b p q :=
      Finset.inf'_le (fun a => loss u τ T a p q) ((plans_exact T b k).mpr ⟨hb, hk⟩)
    exact ⟨z, hz, hle.trans_eq ez⟩

theorem guarantee_iff (k : ℕ) (D : ℝ) :
    (∃ a, fits T a ∧ usage a ≤ k ∧
      ∀ x ∈ run u τ T a p q, tailMean p x τ - T.value p τ ≤ D) ↔
    optimum u τ T p q k ≤ D := by
  obtain ⟨a, ha, hk, h, _, bound⟩ := optimal_timing u τ T p q k
  constructor
  · rintro ⟨b, hb, hbk, h'⟩
    obtain ⟨z, hz, ez⟩ := bound b hb hbk
    exact ez.trans (h' z hz)
  · exact fun hD => ⟨a, ha, hk, fun x hx => (h x hx).trans hD⟩

theorem antitone : Antitone (optimum u τ T p q) := by
  intro k m hkm
  obtain ⟨a, ha, hk, h, _, _⟩ := optimal_timing u τ T p q k
  exact (guarantee_iff u τ T p q m _).mp ⟨a, ha, hk.trans hkm, h⟩

theorem nonneg (ht : 0 < τ) (k : ℕ) : 0 ≤ optimum u τ T p q k := by
  obtain ⟨a, _, _, _, ⟨x, hx, e⟩, _⟩ := optimal_timing u τ T p q k
  rw [← e]
  exact sub_nonneg.mpr (T.value_le p τ ht x (run_allows u τ T a p q x hx))


omit [Fintype S] in
theorem zero_unique (h : fits T s) (hz : usage s ≤ 0) : s = skip T := by
  induction T generalizing s with
  | stop x => cases s <;> simp_all [fits, skip]
  | choose l r il ir | observe _ l r il ir =>
    cases s with
    | done => simp [fits] at h
    | fork a x y =>
      cases a with
      | true => simp [usage] at hz
      | false =>
        simp only [fits] at h
        simp only [usage, Bool.false_eq_true, ite_false, Nat.add_zero, max_le_iff] at hz
        rw [skip, il x h.1 hz.1, ir y h.2 hz.2]

theorem zero_budget : optimum u τ T p p 0 = damage u τ T p := by
  obtain ⟨a, ha, ea⟩ := Finset.exists_mem_eq_inf' (show (plans T 0).Nonempty from
    ⟨_, skip_mem T 0⟩) (fun b => loss u τ T b p p)
  obtain ⟨hf, hz⟩ := (plans_exact T a 0).mp ha
  have e : optimum u τ T p p 0 = loss u τ T a p p := ea
  rw [zero_unique T a hf hz] at e
  exact e.trans (skip_loss u τ T p)

open Odds

private theorem settled (v : Rule) (x m n : State → ℝ) :
    run v τ (settle x) s m n = {x} := by
  simp [settle, run]

/-- Audit on the warning branch at the last instant before signing. -/
def before : Plan :=
  let finish := fork false done done
  fork false (fork true finish finish) finish

/-- Checking at settlement consumes the same allowance. -/
def late : Plan :=
  let finish := fork true done done
  fork false (fork false finish finish) finish

theorem timing_cost (a : ℝ) :
    fits (contract a) before ∧ fits (contract a) late ∧ usage before = 1 ∧ usage late = 1 := by
  simp [contract, settle, fits, before, late, usage]

/-- An audit elsewhere cannot affect the contract. -/
theorem classify (v : Rule) (a : ℝ) (m : State → ℝ) :
    run v τ (contract a) s m m =
      if check (left s) then restart normalizeCell τ (contract a) m
      else restart v τ (contract a) m := by
  rw [← skip_run normalizeCell τ (contract a) m m, ← skip_run v τ (contract a) m m]
  unfold contract
  cases h : check (left s) <;>
    simp only [skip, run, settled, right, left, check, h, Bool.false_eq_true, ite_false,
      ite_true, ite_self]

theorem classify_loss (v : Rule) (a : ℝ) (m : State → ℝ) :
    loss v τ (contract a) s m m =
      if check (left s) then damage normalizeCell τ (contract a) m
      else damage v τ (contract a) m := by
  unfold loss damage
  cases h : check (left s) <;> simp only [classify, h, Bool.false_eq_true, ite_false, ite_true]

theorem late_loss (v : Rule) (a : ℝ) (m : State → ℝ) :
    loss v τ (contract a) late m m = damage v τ (contract a) m := by
  rw [classify_loss]
  rfl

/-- A single check suffices to reach the best result at any positive
budget. Use it before signing exactly when the Bayesian alternative wins. -/
theorem contract_optimum (v : Rule) (a : ℝ) (m : State → ℝ) (k : ℕ) :
    optimum v τ (contract a) m m (k+1) =
      min (damage v τ (contract a) m) (damage normalizeCell τ (contract a) m) := by
  have hi : optimum v τ (contract a) m m (k+1) ≤ loss v τ (contract a) before m m := by
    have h := timing_cost a
    exact Finset.inf'_le (fun b => loss v τ (contract a) b m m)
      ((plans_exact _ _ _).mpr ⟨h.1, by rw [h.2.2.1]; exact Nat.succ_le_succ (Nat.zero_le k)⟩)
  rw [classify_loss] at hi
  have hlo := antitone v τ (contract a) m m (Nat.zero_le (k+1))
  rw [zero_budget] at hlo
  refine le_antisymm (le_min hlo hi) ?_
  obtain ⟨b, _, e⟩ := Finset.exists_mem_eq_inf' (show (plans (contract a) (k+1)).Nonempty from
    ⟨_, skip_mem _ _⟩) (fun j => loss v τ (contract a) j m m)
  apply le_trans _ e.ge
  rw [classify_loss]
  split
  · exact min_le_right _ _
  · exact min_le_left _ _

/-- The original worst tail cost of a late check can exceed any fixed
multiple of the optimally timed one-check cost, even under terminal repair. -/
theorem timing_gap (C : ℝ) (ht : 0 < τ) (hu : τ ≤ 1) (hc : 1 ≤ C) :
    ∃ (m : State → ℝ) (a : ℝ) (v : Rule),
      (∀ i, 0 ≤ m i) ∧ (∑ i, m i = 1) ∧ Calibrated m v ∧
      0 < (contract a).value m τ ∧
      C * ((contract a).value m τ + optimum v τ (contract a) m m 1) <
        (contract a).value m τ + loss v τ (contract a) late m m := by
  have hC : 1 ≤ C / τ := (le_div_iff₀ ht).mpr (by rw [one_mul]; exact hu.trans hc)
  obtain ⟨m, a, v, hn, hm, cal, _, _, hl, _, pos, x, hx, hbad⟩ :=
    endpoint_failure τ (C / τ) ht hu hC
  let W := contract a
  obtain ⟨y, hy, ey⟩ := Finset.exists_mem_eq_sup' (restart_nonempty normalizeCell τ W m)
    (fun z => tailMean m z τ - W.value m τ)
  have hp := bayes_price τ W m hn hm ht hu y hy 0
    (leaf_bound W hl y (restart_allows normalizeCell τ W m y hy))
  simp only [sub_zero] at hp
  have ha : W.value m τ + damage normalizeCell τ W m ≤ W.value m τ / τ := by
    unfold damage
    rw [ey]
    apply (le_div_iff₀ ht).mpr
    linarith
  have hb : tailMean m x τ - W.value m τ ≤ damage v τ W m :=
    Finset.le_sup' (fun z => tailMean m z τ - W.value m τ) hx
  refine ⟨m, a, v, hn, hm, cal, pos, ?_⟩
  rw [late_loss, contract_optimum τ v a m 0]
  have hle := (add_le_add (le_refl (W.value m τ)) (min_le_right (damage v τ W m)
    (damage normalizeCell τ W m))).trans ha
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (zero_le_one.trans hc))
  have eq : C * (W.value m τ / τ) = C / τ * W.value m τ := by ring
  rw [eq]
  exact hbad.trans_le (by change tailMean m x τ ≤ W.value m τ + damage v τ W m; linarith)

end AgriLib.Risk.StopTree.Calibration
