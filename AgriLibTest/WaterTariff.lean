-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.WaterTariff
import Mathlib.Tactic.NormNum

/-! # A029. Volumes in cubic metres, bills in illustrative currency units. -/

@[expose] public section
namespace AgriLibTest.WaterTariff
open AgriLib.WaterIrrigation

/-- The original seed example, including the boundary. -/
theorem breakpoint_and_overage :
    tieredWaterBill 10 10 1 2 3 = 13 ∧ tieredWaterBill 12 10 1 2 3 = 17 := by
  norm_num [tieredWaterBill, min_def, max_def]

theorem rising_tariff_cap (q : ℝ) :
    tieredWaterBill q 10 1 2 3 ≤ 17 ↔ q ≤ 12 := by
  rw [waterBill_le_iff (a := 1) (b := 2) (by norm_num) (by norm_num)]
  norm_num [waterVolumeAtBudget]

/-- An inverted price schedule still permits exact inversion. -/
theorem falling_tariff_cap (q : ℝ) :
    tieredWaterBill q 10 2 1 3 ≤ 27 ↔ q ≤ 14 := by
  rw [waterBill_le_iff (a := 2) (b := 1) (by norm_num) (by norm_num)]
  norm_num [waterVolumeAtBudget]

theorem below_fixed_charge :
    ¬ ∃ q : ℝ, 0 ≤ q ∧ tieredWaterBill q 10 1 2 3 ≤ 2 := by
  rintro ⟨q,hq,h⟩
  have cap := (waterBill_le_iff (a := 1) (b := 2) (by norm_num) (by norm_num) q 2 10 3).mp h
  have bad := hq.trans cap
  norm_num [waterVolumeAtBudget] at bad

/-- At 16 m³ the second account pays for itself exactly when its fee
is strictly below six. Equality is a tie with the best split. -/
theorem extra_account_threshold (F : ℝ) :
    (∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x + y = 16 ∧
      tieredWaterBill x 10 1 2 F + tieredWaterBill y 10 1 2 F < tieredWaterBill 16 10 1 2 F) ↔
      F < 6 := by
  rw [waterBill_exists_cheaper_split_iff (a := 1) (b := 2) (q := 16)
    (by norm_num) (by norm_num) 10 F]
  norm_num [min_def]

end AgriLibTest.WaterTariff
