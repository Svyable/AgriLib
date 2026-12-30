-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.YieldResponse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Exact examples for the ten yield targets and the shared fertilizer threshold. -/

@[expose] public section

namespace AgriLibTest.YieldResponse

open AgriLib.Yield
open scoped BigOperators

/-- A061. Water is the binding ceiling. -/
theorem binding_water : limitingFactorYield 8 5 6 = 5 := by
  norm_num [limitingFactorYield, min_def]

/-- A062. Half-saturation yields five units and zero input yields none. -/
theorem half_and_zero :
    saturatingFertilizerYield 10 3 3 = 5 ∧ saturatingFertilizerYield 10 0 3 = 0 := by
  norm_num [saturatingFertilizerYield]

/-- A061, A062. Potential ten and targets five and eight require doses three and
twelve. This holds for every real budget, including equality at fifteen. -/
theorem two_parcel_budget (b : ℝ) :
    (∃ f : Fin 2 → ℝ, (∀ i, 0 ≤ f i) ∧ (∑ i, f i) ≤ b ∧
      ∀ i, (![5, 8] : Fin 2 → ℝ) i ≤
        limitingFactorYield (saturatingFertilizerYield 10 (f i) 3) 8 9) ↔ 15 ≤ b := by
  have h := fertilizer_budget_iff (fun _ : Fin 2 => 10) (fun _ => 8) (fun _ => 9)
    (fun _ => 3) ![5, 8] b (by intro i; norm_num) (by intro i; norm_num)
    (by intro i; fin_cases i <;> norm_num)
  have caps : ∀ i : Fin 2, (![5, 8] : Fin 2 → ℝ) i ≤ 8 ∧
      (![5, 8] : Fin 2 → ℝ) i ≤ 9 ∧ (![5, 8] : Fin 2 → ℝ) i < 10 := by
    intro i
    fin_cases i <;> norm_num
  rw [h, and_iff_right caps]
  norm_num [Fin.sum_univ_two]

/-- A061, A062. Generous water and nutrient caps cannot make the asymptote feasible. -/
theorem impossible_potential (f : ℝ) (hf : 0 ≤ f) :
    ¬ 10 ≤ limitingFactorYield (saturatingFertilizerYield 10 f 3) 12 13 := by
  rw [capped_target_iff 12 13 10 (by norm_num : (0 : ℝ) < 10) hf (by norm_num : (0 : ℝ) < 3)]
  norm_num

/-- A063. One more unit per area adds five units on five areas. -/
theorem gain_five : incrementalYieldGain 2 3 5 = 5 := by
  norm_num [incrementalYieldGain]

/-- A064. The harvest index can attain the upper endpoint. -/
theorem harvest_half_and_full : harvestIndex 3 6 = 1 / 2 ∧ harvestIndex 6 6 = 1 := by
  norm_num [harvestIndex]

/-- A065. Grading and post-harvest loss leave twelve units. -/
theorem after_losses : marketableOutput 2 10 (4 / 5) (1 / 4) = 12 := by
  norm_num [marketableOutput]

/-- A066. Output beyond the target leaves a zero gap. -/
theorem short_and_above : yieldGap 7 4 = 3 ∧ yieldGap 7 8 = 0 := by
  norm_num [yieldGap, max_def]

/-- A067. Eighty surviving plants contribute 1.6 units in total. -/
theorem surviving_stand : standYield 100 (4 / 5) (1 / 50) = 8 / 5 := by
  norm_num [standYield]

/-- A068. A response of 2.5 pays at price two and loses money at price zero. -/
theorem positive_and_zero_price :
    yieldResponseRatio 5 2 = 5 / 2 ∧ (0 : ℝ) ≤ 2 * 5 - 4 * 2 ∧ (0 : ℝ) * 5 - 4 * 2 < 0 := by
  norm_num [yieldResponseRatio]

/-- A069. Doubling mass and labor leaves output per hour unchanged. -/
theorem scale_hours : laborProductivity 20 5 = laborProductivity 40 10 := by
  norm_num [laborProductivity]

/-- A070. The larger parcel accounts for three quarters of total area. -/
theorem weighted_rotation : rotationAverageYield ![1, 3] ![2, 6] = 5 := by
  norm_num [rotationAverageYield, Fin.sum_univ_two]

end AgriLibTest.YieldResponse
