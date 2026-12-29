-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.Risk
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Basic

/-!
# Finite tail certificates (A056)

Rockafellar–Uryasev threshold objective and finite linear programming duality.
The event-mass estimate in constantterm/gln, ForMathlib/Probability/Uniform.lean
(mul_prob_le_expect, 9924a353), motivated replacing hard events by fractional
scenario mass. Independent proof, no donor code or imports.
-/

@[expose] public section
namespace AgriLib.Risk

variable {S : Type*} [Fintype S] {w q : S → ℝ} {τ : ℝ}

private theorem charge (x a b : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) :
    a * x ≤ b * max 0 x :=
  (mul_le_mul_of_nonneg_left (le_max_right _ _) ha).trans
    (mul_le_mul_of_nonneg_right hb (le_max_left _ _))

/-- Any submass of size τ certifies a lower bound, with equality exactly when
it takes all losses above the threshold and none below. Ties are free. -/
theorem tail_certificate (loss : S → ℝ) (t : ℝ) (ht : 0 < τ)
    (hq : ∀ i, 0 ≤ q i) (hw : ∀ i, q i ≤ w i) (hm : ∑ i, q i = τ) :
    meanReturn q loss / τ ≤ tailRiskAtThreshold w loss τ t ∧
    (meanReturn q loss / τ = tailRiskAtThreshold w loss τ t ↔
      ∀ i, (t < loss i → q i = w i) ∧ (loss i < t → q i = 0)) := by
  let A := fun i => q i * (loss i - t)
  let B := fun i => w i * max 0 (loss i - t)
  have h : ∀ i ∈ Finset.univ, A i ≤ B i := fun i _ => charge _ _ _ (hq i) (hw i)
  have e : meanReturn q loss = (∑ i, A i) + τ * t := by
    simp only [A, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm, meanReturn]
    ring
  unfold tailRiskAtThreshold
  rw [e, div_le_iff₀ ht, div_eq_iff ht.ne', add_mul, div_mul_cancel₀ _ ht.ne',
    mul_comm t τ, add_comm (τ * t), add_le_add_iff_right, add_left_inj]
  refine ⟨Finset.sum_le_sum h, ?_⟩
  change (∑ i, A i) = ∑ i, B i ↔ _
  rw [Finset.sum_eq_sum_iff_of_le h]
  simp only [Finset.mem_univ, forall_true_left, A, B]
  apply forall_congr'
  intro i
  rcases lt_trichotomy t (loss i) with hlt | he | hgt
  · rw [max_eq_right (sub_nonneg.mpr hlt.le)]
    simp [hlt, hlt.not_gt, mul_left_inj' (sub_ne_zero.mpr hlt.ne')]
  · simp [he]
  · rw [max_eq_left (sub_nonpos.mpr hgt.le)]
    simp [hgt, hgt.not_gt, sub_ne_zero.mpr hgt.ne]

/-- A056. Choosing the same fraction of every scenario recovers the mean bound. -/
theorem mean_le_tail (loss : S → ℝ) (t : ℝ) (ht : 0 < τ) (hu : τ ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1) :
    meanReturn w loss ≤ tailRiskAtThreshold w loss τ t := by
  have h := (tail_certificate (q := fun i => τ * w i) (w := w) loss t ht
    (fun i => mul_nonneg ht.le (hw i)) (fun i => mul_le_of_le_one_left (hw i) hu)
    (by rw [← Finset.mul_sum, hm, mul_one])).1
  simpa only [meanReturn, mul_assoc, ← Finset.mul_sum, mul_div_cancel_left₀ _ ht.ne'] using h

/-- One allocation identifies the entire set of optimal thresholds. -/
theorem tail_min_iff (loss : S → ℝ) (t u : ℝ) (ht : 0 < τ)
    (hq : ∀ i, 0 ≤ q i) (hw : ∀ i, q i ≤ w i) (hm : ∑ i, q i = τ)
    (hu : ∀ i, (u < loss i → q i = w i) ∧ (loss i < u → q i = 0)) :
    (∀ v, tailRiskAtThreshold w loss τ t ≤ tailRiskAtThreshold w loss τ v) ↔
      ∀ i, (t < loss i → q i = w i) ∧ (loss i < t → q i = 0) := by
  have c := fun v => tail_certificate loss v ht hq hw hm
  rw [← (c t).2]
  exact ⟨fun h => le_antisymm (c t).1 ((h u).trans_eq ((c u).2.mpr hu).symm),
    fun e v => e.symm.trans_le (c v).1⟩

end AgriLib.Risk
