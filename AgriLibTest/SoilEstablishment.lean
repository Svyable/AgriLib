-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.SoilEstablishment
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! Exact illustrative soil, stand and land-use regressions. -/

@[expose] public section

namespace AgriLibTest.SoilEstablishment

open AgriLib.SoilCrops

/-- A001. A two-unit core with dry mass six or zero. -/
theorem density_samples : bulkDensity 6 2 = 3 ∧ bulkDensity 0 2 = 0 := by
  norm_num [bulkDensity]

/-- A002. Equal and half densities give zero and half porosity. -/
theorem pore_samples : porosity 4 4 = 0 ∧ porosity 2 4 = 1 / 2 := by
  norm_num [porosity]

/-- A003. A 100 mm layer provides 20 mm or none below wilting. -/
theorem available_water :
    rootWaterCapacity 100 (3 / 10) (1 / 10) = 20 ∧
    rootWaterCapacity 100 (1 / 10) (3 / 10) = 0 := by
  norm_num [rootWaterCapacity, max_def]

/-- A004. Ten per cent of 24 mass units is 12/5. -/
theorem layer_stock : organicMatterStock 2 3 4 (1 / 10) = 12 / 5 := by
  norm_num [organicMatterStock]

/-- A005. Two concentrations remove three mass units from a harvest of ten. -/
theorem removal_pair : nutrientRemoval 10 (![1 / 10, 1 / 5] : Fin 2 → ℝ) = 3 := by
  norm_num [nutrientRemoval, Fin.sum_univ_two]

/-- A006. The sample balance is three and one more unit of leaching costs exactly one. -/
theorem loss_increment :
    nutrientBalance 5 2 1 4 1 = 3 ∧
    nutrientBalance 5 2 1 4 (1 + 1) = nutrientBalance 5 2 1 4 1 - 1 :=
  ⟨by norm_num [nutrientBalance], nutrientBalance_extra_loss 5 2 1 4 1 1⟩

/-- A007. Germination alone gives 250 seeds for 200 expected plants. -/
theorem germination_only : seedRequirement 2 100 (4 / 5) = 250 := by
  norm_num [seedRequirement]

/-- A008. Half survival gives forty plants while total loss leaves none. -/
theorem conditional_survival :
    emergedPlants 100 (4 / 5) (1 / 2) = 40 ∧ emergedPlants 100 (4 / 5) 0 = 0 := by
  norm_num [emergedPlants]

/-- A007–A008. Allowing survival as low as half doubles the minimum to 500. -/
theorem robust_threshold (n : ℝ) (hn : 0 ≤ n) :
    (∀ x y : ℝ, 4 / 5 ≤ x → x ≤ 1 → 1 / 2 ≤ y → y ≤ 1 →
      2 * 100 ≤ emergedPlants n x y) ↔ 500 ≤ n := by
  rw [robust_stand_iff 2 100 hn (g := 4 / 5) (s := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [seedRequirement]

/-- A007–A008. One seed less fails at the admissible worst pair. -/
theorem sharp_stand :
    emergedPlants 499 (4 / 5) (1 / 2) < 200 ∧ emergedPlants 500 (4 / 5) (1 / 2) = 200 := by
  norm_num [emergedPlants]

/-- A009. The cold first day contributes nothing, the other two add five and fifteen. -/
theorem heat_sample : growingDegreeDays (![10, 20, 30] : Fin 3 → ℝ) 15 = 20 := by
  norm_num [growingDegreeDays, Fin.sum_univ_succ, max_def]

/-- A010. A one-unit transfer preserves full use, while planting eleven oversubscribes. -/
theorem land_sample :
    landUseSlack 10 (![4, 6] : Fin 2 → ℝ) = 0 ∧
    landUseSlack 10 (![4, 6] : Fin 2 → ℝ) = landUseSlack 10 (![5, 5] : Fin 2 → ℝ) ∧
    landUseSlack 10 (![5, 6] : Fin 2 → ℝ) < 0 := by
  norm_num [landUseSlack, Fin.sum_univ_two]

end AgriLibTest.SoilEstablishment
