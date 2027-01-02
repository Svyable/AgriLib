-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.WaterIrrigation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# A027 and A030 — where did the district's water go?

With fixed total supply, the smaller of total shortage and total excess is precisely
the avoidable deficit. The same volume costs twice as much in absolute delivery
error. Any one-sided plan attains both bounds. Divisible water and unrestricted
transfers make such plans feasible, including at zero demand. No routing costs,
field capacities, or empirical measure of irrigation quality are assumed.
-/

@[expose] public section

namespace AgriLib.WaterIrrigation

open scoped BigOperators

variable {F : Type*} [Fintype F] (n x : F → ℝ)

/-- Farm deficits add up before any surplus can cancel them. -/
theorem allocationDeficit_ge_gap :
    max 0 ((∑ i, n i) - ∑ i, x i) ≤ allocationDeficit n x := by
  unfold allocationDeficit
  apply max_le
  · exact Finset.sum_nonneg fun i _ => le_max_left _ _
  · rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => le_max_right _ _

theorem allocationDeficit_eq_zero_iff :
    allocationDeficit n x = 0 ↔ ∀ i, n i ≤ x i := by
  unfold allocationDeficit
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => le_max_left 0 (n i - x i))]
  simp only [Finset.mem_univ, forall_const]
  exact forall_congr' fun i =>
    ⟨fun h => sub_nonpos.mp ((le_max_right _ _).trans h.le),
      fun h => max_eq_left (sub_nonpos.mpr h)⟩

/-- Swapping the two arguments counts overdelivery. -/
theorem allocationDeficit_balance :
    allocationDeficit n x - allocationDeficit x n = (∑ i, n i) - ∑ i, x i := by
  unfold allocationDeficit
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases le_total (n i) (x i) with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
    linarith
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h), sub_zero]

/-- The exact amount missed by looking only at district totals. -/
theorem allocationDeficit_gap :
    allocationDeficit n x =
      max 0 ((∑ i, n i) - ∑ i, x i) + min (allocationDeficit n x) (allocationDeficit x n) := by
  rw [← allocationDeficit_balance]
  rcases le_total (allocationDeficit n x) (allocationDeficit x n) with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), zero_add]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h), sub_add_cancel]

/-- Equality requires no simultaneous strictly short and strictly oversupplied farms. -/
theorem allocationDeficit_attains_iff :
    allocationDeficit n x = max 0 ((∑ i, n i) - ∑ i, x i) ↔
      (∀ i, n i ≤ x i) ∨ (∀ i, x i ≤ n i) := by
  rw [← allocationDeficit_eq_zero_iff, ← allocationDeficit_eq_zero_iff,
    ← allocationDeficit_balance]
  constructor
  · intro h
    rcases le_total (allocationDeficit n x) (allocationDeficit x n) with hle | hle
    · rw [max_eq_left (sub_nonpos.mpr hle)] at h
      exact Or.inl h
    · rw [max_eq_right (sub_nonneg.mpr hle)] at h
      exact Or.inr (by linarith)
  · intro h
    have hn : 0 ≤ allocationDeficit n x := le_trans (le_max_left _ _) (allocationDeficit_ge_gap n x)
    have hx : 0 ≤ allocationDeficit x n := le_trans (le_max_left _ _) (allocationDeficit_ge_gap x n)
    rcases h with h | h
    · rw [max_eq_left (sub_nonpos.mpr (h.le.trans hx)), h]
    · rw [h, sub_zero, max_eq_right hn]

theorem uniformityCoefficient_le_one (hn : 0 < ∑ i, n i) :
    uniformityCoefficient x n ≤ 1 :=
  sub_le_self _ (div_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (x i - n i)) hn.le)

theorem uniformityCoefficient_eq_one_iff (hn : 0 < ∑ i, n i) :
    uniformityCoefficient x n = 1 ↔ ∀ i, x i = n i := by
  unfold uniformityCoefficient
  rw [sub_eq_self, div_eq_zero_iff, or_iff_left hn.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (x i - n i))]
  simp only [Finset.mem_univ, forall_const, abs_eq_zero, sub_eq_zero]

/-- The unavoidable error is the absolute total imbalance. A misdirected unit
is counted twice, once as shortage and once as surplus. -/
theorem district_error_decomposition :
    (∑ i, |x i - n i|) =
      |(∑ i, n i) - ∑ i, x i| + 2 * min (allocationDeficit n x) (allocationDeficit x n) := by
  have hsum : (∑ i, |x i - n i|) = allocationDeficit n x + allocationDeficit x n := by
    unfold allocationDeficit
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases le_total (n i) (x i) with h | h
    · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h),
        zero_add, abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h),
        add_zero, abs_of_nonpos (sub_nonpos.mpr h)]
      linarith
  rw [hsum, ← allocationDeficit_balance]
  rcases le_total (allocationDeficit n x) (allocationDeficit x n) with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    linarith

theorem uniformityCoefficient_gap :
    uniformityCoefficient x n =
      1 - |(∑ i, n i) - ∑ i, x i| / (∑ i, n i) -
        2 * min (allocationDeficit n x) (allocationDeficit x n) / (∑ i, n i) := by
  rw [uniformityCoefficient, district_error_decomposition, add_div, sub_add_eq_sub_sub]

theorem uniformityCoefficient_ceiling (hn : 0 < ∑ i, n i) :
    uniformityCoefficient x n ≤ 1 - |(∑ i, n i) - ∑ i, x i| / (∑ i, n i) := by
  rw [uniformityCoefficient_gap]
  apply sub_le_self
  apply div_nonneg _ hn.le
  apply mul_nonneg zero_le_two
  exact le_min ((le_max_left _ _).trans (allocationDeficit_ge_gap n x))
    ((le_max_left _ _).trans (allocationDeficit_ge_gap x n))

/-- At positive total need proportional delivery is feasible and simultaneously
minimizes shortage and maximizes the coefficient, even when supply exceeds demand. -/
theorem proportional_delivery (hn : ∀ i, 0 ≤ n i) (ht : 0 < ∑ i, n i)
    (s : ℝ) (hs : 0 ≤ s) :
    let y := fun i => s / (∑ j, n j) * n i
    (∀ i, 0 ≤ y i) ∧ (∑ i, y i) = s ∧
      allocationDeficit n y = max 0 ((∑ i, n i) - s) ∧
      uniformityCoefficient y n = 1 - |(∑ i, n i) - s| / (∑ i, n i) := by
  intro y
  have hy : (∑ i, y i) = s := by
    unfold y
    rw [← Finset.mul_sum, div_mul_cancel₀ _ ht.ne']
  have hopt : allocationDeficit n y = max 0 ((∑ i, n i) - ∑ i, y i) := by
    apply (allocationDeficit_attains_iff n y).mpr
    rcases le_total 1 (s / (∑ i, n i)) with h | h
    · exact Or.inl fun i => le_mul_of_one_le_left (hn i) h
    · exact Or.inr fun i => mul_le_of_le_one_left (hn i) h
  have hz : min (allocationDeficit n y) (allocationDeficit y n) = 0 := by
    linarith only [allocationDeficit_gap n y, hopt]
  refine ⟨fun i => mul_nonneg (div_nonneg hs ht.le) (hn i), hy, ?_, ?_⟩
  · rw [hopt, hy]
  · rw [uniformityCoefficient_gap, hy, hz, mul_zero, zero_div, sub_zero]

/-- Nonempty districts can place every unit even if every target is zero.
The uniformity ratio is intentionally excluded at zero total need. -/
theorem allocationDeficit_optimum [Nonempty F] (hn : ∀ i, 0 ≤ n i) (s : ℝ) (hs : 0 ≤ s) :
    ∃ y : F → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i) = s ∧
      allocationDeficit n y = max 0 ((∑ i, n i) - s) := by
  classical
  have htotal : 0 ≤ ∑ i, n i := Finset.sum_nonneg fun i _ => hn i
  rcases lt_or_eq_of_le htotal with ht | ht
  · obtain ⟨hy, hsum, hopt, _⟩ := proportional_delivery n hn ht s hs
    exact ⟨fun i => s / (∑ j, n j) * n i, hy, hsum, hopt⟩
  · obtain ⟨i⟩ := ‹Nonempty F›
    let y := fun j => if j = i then s else 0
    have hy : ∀ j, 0 ≤ y j := by
      intro j
      unfold y
      split
      · exact hs
      · exact le_rfl
    have hz : ∀ j ∈ Finset.univ, n j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp ht.symm
    refine ⟨y, hy, by simp [y], ?_⟩
    rw [← ht, max_eq_left (sub_nonpos.mpr hs)]
    exact (allocationDeficit_eq_zero_iff n y).mpr fun j => (hz j (Finset.mem_univ j)).le.trans (hy j)

/-- With divisible deliveries and optional unused water, a shortage target
must cover both the district supply gap and the sum of local cap shortfalls.
These two obstructions suffice jointly, even when every need is zero. -/
theorem capped_delivery_iff [Nonempty F] (cap : F → ℝ)
    (hn : ∀ i, 0 ≤ n i) (hc : ∀ i, 0 ≤ cap i) (s d : ℝ) (hs : 0 ≤ s) :
    (∃ y : F → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ cap i) ∧
      (∑ i, y i) ≤ s ∧ allocationDeficit n y ≤ d) ↔
      (∑ i, n i) - s ≤ d ∧ allocationDeficit n cap ≤ d := by
  constructor
  · rintro ⟨y, hy, hsum, hd⟩
    constructor
    · exact (sub_le_sub_left hsum _).trans
        ((le_max_right _ _).trans ((allocationDeficit_ge_gap n y).trans hd))
    · apply le_trans _ hd
      unfold allocationDeficit
      exact Finset.sum_le_sum fun i _ =>
        max_le_max le_rfl (sub_le_sub_left (hy i).2 _)
  · rintro ⟨hg, hd⟩
    let m := fun i => min (n i) (cap i)
    obtain ⟨y, hy, hsum, hopt⟩ := allocationDeficit_optimum m
      (fun i => le_min (hn i) (hc i)) s hs
    refine ⟨fun i => min (y i) (cap i),
      fun i => ⟨le_min (hy i) (hc i), min_le_right _ _⟩,
      (Finset.sum_le_sum fun i _ => min_le_left (y i) (cap i)).trans hsum.le, ?_⟩
    have hsplit : allocationDeficit n (fun i => min (y i) (cap i)) =
        allocationDeficit n cap + allocationDeficit m y := by
      unfold allocationDeficit m
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [max_def, min_def]
      split_ifs <;> linarith
    have htotal : allocationDeficit n cap + (∑ i, m i) = ∑ i, n i := by
      unfold allocationDeficit m
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [max_def, min_def]
      split_ifs <;> linarith
    rw [hsplit, hopt]
    rcases le_total 0 ((∑ i, m i) - s) with h | h
    · rw [max_eq_right h]
      linarith only [htotal, hg]
    · rwa [max_eq_left h, add_zero]

end AgriLib.WaterIrrigation
