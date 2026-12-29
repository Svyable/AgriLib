-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.DownsideReport
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A053. Robust accuracy of a fixed crop report

A report chosen before both the target and the weights are known loses at most
one quarter of its largest within-label yield spread per unit mass. The converse
uses just two harvests. Independent proof extending the fibre method in DownsideReport.
-/

public section
namespace AgriLib.Risk
open Finset
variable {S B : Type*} [Fintype S] [Fintype B] [DecidableEq B]
  (x : S → ℝ) (r : S → B) (d : ℝ)

omit [Fintype S] in
private theorem cell_bound (w : S → ℝ) (hw : ∀ i, 0 ≤ w i) (t : ℝ) (s : Finset S)
    (hd : ∀ i ∈ s, ∀ j ∈ s, x j - x i ≤ d) :
    4 * min (∑ i ∈ s, w i * max 0 (t - x i)) (∑ i ∈ s, w i * max 0 (x i - t)) ≤
      d * ∑ i ∈ s, w i := by
  obtain hs | hs := s.eq_empty_or_nonempty
  · simp [hs]
  obtain ⟨l, hl, lo⟩ := s.exists_min_image x hs
  obtain ⟨u, hu, hi⟩ := s.exists_max_image x hs
  have hm := sum_nonneg (s := s) (fun i _ => hw i)
  have h0 := mul_nonneg (show 0 ≤ d by linarith only [hd l hl l hl]) hm
  by_cases h : t ≤ x l
  · have hz : (∑ i ∈ s, w i * max 0 (t - x i)) = 0 := by
      apply sum_eq_zero
      intro i hi'
      rw [max_eq_left (sub_nonpos.mpr (h.trans (lo i hi'))), mul_zero]
    rw [hz]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (min_le_left _ _)) h0
  by_cases k : x u ≤ t
  · have hz : (∑ i ∈ s, w i * max 0 (x i - t)) = 0 := by
      apply sum_eq_zero
      intro i hi'
      rw [max_eq_left (sub_nonpos.mpr ((hi i hi').trans k)), mul_zero]
    rw [hz]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (min_le_right _ _)) h0
  let a := t - x l
  let b := x u - t
  have ha : 0 < a := sub_pos.mpr (lt_of_not_ge h)
  have hb : 0 < b := sub_pos.mpr (lt_of_not_ge k)
  have hab : a + b ≤ d := by unfold a b; linarith only [hd l hl u hu]
  let D := ∑ i ∈ s, w i * max 0 (t - x i)
  let U := ∑ i ∈ s, w i * max 0 (x i - t)
  have hs' : b * D + a * U ≤ a * b * ∑ i ∈ s, w i := by
    unfold D U
    rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro i hi'
    rcases le_total t (x i) with e | e
    · rw [max_eq_left (sub_nonpos.mpr e), max_eq_right (sub_nonneg.mpr e)]
      have f : x i - t ≤ b := sub_le_sub_right (hi i hi') t
      nlinarith only [mul_le_mul_of_nonneg_left f (mul_nonneg ha.le (hw i))]
    · rw [max_eq_right (sub_nonneg.mpr e), max_eq_left (sub_nonpos.mpr e)]
      have f : t - x i ≤ a := sub_le_sub_left (lo i hi') t
      nlinarith only [mul_le_mul_of_nonneg_left f (mul_nonneg hb.le (hw i))]
  have hmin : (a + b) * min D U ≤ a * b * ∑ i ∈ s, w i := by
    rw [add_mul, add_comm (a * _)]
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (min_le_left D U) hb.le)
      (mul_le_mul_of_nonneg_left (min_le_right D U) ha.le)) hs'
  have hp := add_pos ha hb
  have hq : 4 * (a * b) ≤ (a + b) * d := by
    nlinarith only [sq_nonneg (a-b), mul_le_mul_of_nonneg_left hab hp.le]
  apply le_of_mul_le_mul_left _ hp
  change (a + b) * (4 * min D U) ≤ _
  nlinarith only [mul_le_mul_of_nonneg_right hq hm, hmin]

/-- A distribution-free accuracy specification is equivalent to a pairwise check.
No normalization, positive-mass assumption or surjectivity is required. -/
theorem report_spread_iff :
    (∀ w : S → ℝ, (∀ i, 0 ≤ w i) → ∀ t : ℝ,
      4 * (downsideExposure w x t - pooledDownside w x t r) ≤ d * ∑ i, w i) ↔
    ∀ i j, r i = r j → x j - x i ≤ d := by
  classical
  constructor
  · intro h i j hij
    let w := fun k => (if k = i then (1 : ℝ) else 0) + (if k = j then 1 else 0)
    let t := (x i + x j) / 2
    have hw : ∀ k, 0 ≤ w k := by
      intro k
      unfold w
      split_ifs <;> norm_num
    have H := h w hw t
    have mass : ∑ k, w k = 2 := by simp [w, sum_add_distrib]; norm_num
    have pool : pooledDownside w x t r = 0 := by
      unfold pooledDownside
      apply sum_eq_zero
      intro b _
      simp only [w, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, sum_ite_eq',
        mem_filter, mem_univ, true_and, hij]
      split <;> simp [max_def, t]
      intro
      linarith
    rw [pool, mass, sub_zero] at H
    simp only [downsideExposure, w, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib,
      sum_ite_eq', mem_univ, ite_true] at H
    unfold t at H
    linarith only [H, le_max_right (0 : ℝ) ((x i + x j)/2 - x i),
      le_max_left (0 : ℝ) ((x i + x j)/2 - x j)]
  · intro h w hw t
    rw [pooling_gap, ← sum_fiberwise univ r w, mul_sum, mul_sum]
    apply sum_le_sum
    intro b _
    exact cell_bound x d w hw t _ fun i hi j hj =>
      h i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

end AgriLib.Risk
