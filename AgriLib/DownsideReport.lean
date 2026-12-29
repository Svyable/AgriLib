-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.Risk
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# A053. Downside hidden by pooled crop reports

Group scenarios by a public label before taking the positive part of net deficit.
The sum of the smaller of gross deficit and surplus in each group is lost.
One extra bit per observation recovers the exact exposure at a fixed target.
No division by cell probability is needed, even for empty cells.

Independent proof using Mathlib. The fibre viewpoint was inspired by
constantterm/gln (Apache-2.0), ForMathlib/Probability/FibreResampling.lean,
9924a353b78b2920c20fdf585ae0e302d6206451. No donor code or entropy result is used.
-/
@[expose] public noncomputable section
namespace AgriLib.Risk
open Finset

variable {S B : Type*} [Fintype S] (w x : S → ℝ) (t : ℝ)

theorem downside_nonneg (hw : ∀ i, 0 ≤ w i) : 0 ≤ downsideExposure w x t :=
  sum_nonneg fun i _ => mul_nonneg (hw i) (le_max_left _ _)

theorem downside_zero_iff (hw : ∀ i, 0 ≤ w i) :
    downsideExposure w x t = 0 ↔ ∀ i, 0 < w i → t ≤ x i := by
  unfold downsideExposure
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hw i) (le_max_left _ _))]
  constructor
  · intro h i hi
    have hz := (mul_eq_zero.mp (h i (mem_univ i))).resolve_left hi.ne'
    exact sub_nonpos.mp ((le_max_right _ _).trans hz.le)
  · intro h i _
    rcases (hw i).eq_or_lt with hi | hi
    · rw [← hi, zero_mul]
    · rw [max_eq_left (sub_nonpos.mpr (h i hi)), mul_zero]

variable [Fintype B] [DecidableEq B] (r : S → B)

/-- Exposure computed from weighted net deficits per report. -/
def pooledDownside : ℝ :=
  ∑ b, max 0 (∑ i ∈ univ with r i = b, w i * (t - x i))

/-- Amount of gross deficit cancelled by gross surplus inside a single report. -/
def cancelled (b : B) : ℝ :=
  min (∑ i ∈ univ with r i = b, w i * max 0 (t - x i))
    (∑ i ∈ univ with r i = b, w i * max 0 (x i - t))

theorem pooling_gap :
    downsideExposure w x t - pooledDownside w x t r = ∑ b, cancelled w x t r b := by
  unfold downsideExposure pooledDownside cancelled
  rw [← sum_fiberwise univ r (fun i => w i * max 0 (t - x i)), ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  have h : (∑ i ∈ univ with r i = b, w i * (t - x i)) =
      (∑ i ∈ univ with r i = b, w i * max 0 (t - x i)) -
      ∑ i ∈ univ with r i = b, w i * max 0 (x i - t) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sub]
    congr 1
    rcases le_total t (x i) with hi | hi
    · rw [max_eq_left (sub_nonpos.mpr hi), max_eq_right (sub_nonneg.mpr hi)]
      linarith
    · rw [max_eq_right (sub_nonneg.mpr hi), max_eq_left (sub_nonpos.mpr hi), sub_zero]
  rw [h]
  exact (show ∀ a b : ℝ, a - max 0 (a-b) = min a b from by
    intro a c
    rcases le_total a c with h' | h'
    · rw [max_eq_left (sub_nonpos.mpr h'), min_eq_left h', sub_zero]
    · rw [max_eq_right (sub_nonneg.mpr h'), min_eq_right h', sub_sub_cancel]) _ _

theorem pooled_le_downside (hw : ∀ i, 0 ≤ w i) :
    pooledDownside w x t r ≤ downsideExposure w x t := by
  rw [← sub_nonneg, pooling_gap]
  exact sum_nonneg fun _ _ => le_min
    (sum_nonneg fun i _ => mul_nonneg (hw i) (le_max_left _ _))
    (sum_nonneg fun i _ => mul_nonneg (hw i) (le_max_left _ _))

theorem one_bit_exact (hw : ∀ i, 0 ≤ w i) :
    pooledDownside w x t (fun i => (r i, decide (x i < t))) = downsideExposure w x t := by
  symm
  rw [← sub_eq_zero, pooling_gap]
  apply sum_eq_zero
  rintro ⟨b, flag⟩ _
  unfold cancelled
  cases flag
  · rw [min_eq_left]
    · apply sum_eq_zero
      intro i hi
      have h := congrArg Prod.snd (mem_filter.mp hi).2
      simp at h
      rw [max_eq_left (sub_nonpos.mpr h), mul_zero]
    · apply sum_le_sum
      intro i hi
      have h := congrArg Prod.snd (mem_filter.mp hi).2
      simp at h
      rw [max_eq_left (sub_nonpos.mpr h), mul_zero]
      exact mul_nonneg (hw i) (le_max_left _ _)
  · rw [min_eq_right]
    · apply sum_eq_zero
      intro i hi
      have h := congrArg Prod.snd (mem_filter.mp hi).2
      simp at h
      rw [max_eq_left (sub_nonpos.mpr h.le), mul_zero]
    · apply sum_le_sum
      intro i hi
      have h := congrArg Prod.snd (mem_filter.mp hi).2
      simp at h
      rw [max_eq_left (sub_nonpos.mpr h.le), mul_zero]
      exact mul_nonneg (hw i) (le_max_left _ _)

end AgriLib.Risk
