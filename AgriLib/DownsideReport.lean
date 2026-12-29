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


/-- A report is exact precisely when no positive-weight pair in one cell
strictly straddles the target. Ties may go on either side. -/
theorem pooled_eq_iff_no_straddle (hw : ∀ i, 0 ≤ w i) :
    pooledDownside w x t r = downsideExposure w x t ↔
      ∀ i j, 0 < w i → 0 < w j → r i = r j → x i < t → x j ≤ t := by
  have hd (i : S) := mul_nonneg (hw i) (le_max_left (0 : ℝ) (t - x i))
  have hu (i : S) := mul_nonneg (hw i) (le_max_left (0 : ℝ) (x i - t))
  rw [eq_comm, ← sub_eq_zero, pooling_gap, sum_eq_zero_iff_of_nonneg
    (fun b _ => show 0 ≤ cancelled w x t r b from le_min
      (sum_nonneg fun i _ => hd i) (sum_nonneg fun i _ => hu i))]
  constructor
  · intro h i j hi hj hr hit
    by_contra! hgt
    have hp : 0 < cancelled w x t r (r j) := by
      apply lt_min
      · exact lt_of_lt_of_le (mul_pos hi (lt_of_lt_of_le (sub_pos.mpr hit) (le_max_right _ _)))
          (single_le_sum (f := fun k => w k * max 0 (t - x k)) (fun k _ => hd k)
            (mem_filter.mpr ⟨mem_univ i, hr⟩))
      · exact lt_of_lt_of_le (mul_pos hj (lt_of_lt_of_le
          (sub_pos.mpr hgt) (le_max_right _ _)))
          (single_le_sum (f := fun k => w k * max 0 (x k - t)) (fun k _ => hu k)
            (mem_filter.mpr ⟨mem_univ j, rfl⟩))
    exact hp.ne' (h _ (mem_univ _))
  · intro h b _
    unfold cancelled
    apply le_antisymm _ (le_min (sum_nonneg fun i _ => hd i) (sum_nonneg fun i _ => hu i))
    by_cases hh : ∃ i, 0 < w i ∧ r i = b ∧ x i < t
    · obtain ⟨i, hi, hb, hit⟩ := hh
      apply (min_le_right _ _).trans
      apply le_of_eq
      apply sum_eq_zero
      intro j hj
      rcases (hw j).eq_or_lt with hz | hjw
      · rw [← hz, zero_mul]
      have hle : x j ≤ t := by
        by_contra! hgt
        exact hgt.not_ge (h i j hi hjw (hb.trans (mem_filter.mp hj).2.symm) hit)
      rw [max_eq_left (sub_nonpos.mpr hle), mul_zero]
    · apply (min_le_left _ _).trans
      apply le_of_eq
      apply sum_eq_zero
      intro i hi
      rcases (hw i).eq_or_lt with hz | hiw
      · rw [← hz, zero_mul]
      have hle : t ≤ x i := le_of_not_gt fun hlt => hh ⟨i, hiw, (mem_filter.mp hi).2, hlt⟩
      rw [max_eq_left (sub_nonpos.mpr hle), mul_zero]

/-- A report chosen before the target is known works on the closed band of positive width
exactly when its label determines the yield clipped to the band on support. -/
theorem pooled_band_iff (hw : ∀ i, 0 ≤ w i) {a b : ℝ} (hab : a < b) :
    (∀ u : ℝ, a ≤ u → u ≤ b → pooledDownside w x u r = downsideExposure w x u) ↔
      ∀ i j, 0 < w i → 0 < w j → r i = r j →
        max a (min b (x i)) = max a (min b (x j)) := by
  constructor
  · intro h
    have step : ∀ i j, 0 < w i → 0 < w j → r i = r j →
        max a (min b (x j)) ≤ max a (min b (x i)) := by
      intro i j hi hj hr
      by_contra! hlt
      obtain ⟨u, hl, hu⟩ := exists_between hlt
      obtain ⟨ha, hiu⟩ := max_lt_iff.mp hl
      have hub := lt_min_iff.mp ((lt_max_iff.mp hu).resolve_left ha.not_gt)
      have hit := (min_lt_iff.mp hiu).resolve_left hub.1.not_gt
      exact hub.2.not_ge ((pooled_eq_iff_no_straddle w x u r hw).mp
        (h u ha.le hub.1.le) i j hi hj hr hit)
    exact fun i j hi hj hr => le_antisymm (step j i hj hi hr.symm) (step i j hi hj hr)
  · intro h u ha hb
    apply (pooled_eq_iff_no_straddle w x u r hw).mpr
    intro i j hi hj hr hit
    by_contra! hgt
    have eq := h i j hi hj hr
    have h1 : a < min b (x j) := lt_min hab (ha.trans_lt hgt)
    have h2 : x i < min b (x j) := lt_min (hit.trans_le hb) (hit.trans hgt)
    exact (max_lt h1 ((min_le_right _ _).trans_lt h2)).not_ge
      ((le_max_right _ _).trans eq.ge)

/-- The number of distinct clipped yields on support is a lower bound on
the number of labels actually used there, even with unused report codes. -/
theorem band_label_bound (hw : ∀ i, 0 ≤ w i) {a b : ℝ} (hab : a < b)
    (he : ∀ u : ℝ, a ≤ u → u ≤ b → pooledDownside w x u r = downsideExposure w x u) :
    let s := univ.filter fun i => 0 < w i
    (s.image fun i => max a (min b (x i))).card ≤ (s.image r).card := by
  classical
  let y := fun i => max a (min b (x i))
  let d := fun c => if h : ∃ i, 0 < w i ∧ r i = c then y h.choose else a
  apply card_le_card_of_surjOn d
  intro z hz
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
  refine ⟨r i, mem_image_of_mem _ hi, ?_⟩
  have hp := (mem_filter.mp hi).2
  have h : ∃ j, 0 < w j ∧ r j = r i := ⟨i, hp, rfl⟩
  unfold d
  rw [dite_eq_left h]
  exact (pooled_band_iff w x r hw hab).mp he _ _ h.choose_spec.1 hp h.choose_spec.2

/-- Send the clipped yield in its finite range. The label count on support
attains the lower bound, even if every weight vanishes. -/
theorem band_label_attained (hw : ∀ i, 0 ≤ w i) {a b : ℝ} (hab : a < b) :
    let y := fun i => max a (min b (x i))
    let s := univ.filter fun i => 0 < w i
    ∃ q : S → ↥(univ.image y),
      (∀ u : ℝ, a ≤ u → u ≤ b → pooledDownside w x u q = downsideExposure w x u) ∧
      (s.image q).card = (s.image y).card := by
  intro y s
  let q : S → ↥(univ.image y) := fun i => ⟨y i, mem_image_of_mem _ (mem_univ i)⟩
  refine ⟨q, (pooled_band_iff w x q hw hab).mpr ?_, ?_⟩
  · exact fun _ _ _ _ he => congrArg Subtype.val he
  · rw [← card_image_of_injective (s.image q) Subtype.val_injective, image_image]
    rfl
end AgriLib.Risk
