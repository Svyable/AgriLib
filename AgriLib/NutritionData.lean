/-
Copyright (c) 2026 Sven Hardy Benson.
SPDX-License-Identifier: 0BSD
See LIBLICENSE.md for the project covenant.
-/
module

public import AgriLib.Nutrition
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Nutrition and food access

Extension of the native finite minimum-nutrient stock model. Nutrient, serving and price units are stated in each primitive. These are mathematical operations, not dietary recommendations.

The definitions are deliberately explicit about quantities and supplied parameters.
A division by zero is totalized by Lean; economically meaningful ratio results need
positive denominators. No empirical calibration or clinical recommendation is asserted.
-/

@[expose] public section

namespace AgriLib.NutritionData

open scoped BigOperators
open Matrix


/-- Edible retained food mass available for purchase/preparation. -/
noncomputable def usableFoodStock (gross edibleFraction retention : ℝ) : ℝ :=
  gross * edibleFraction * retention

/-- Remaining allowable quantity of nutrient j before its upper bound; negative means excess. -/
noncomputable def nutrientUpperSlack {N F : Type*} [Fintype F] (A : Matrix N F ℝ) (upper : N → ℝ)
    (basket : F → ℝ) (j : N) : ℝ :=
  upper j - (A *ᵥ basket) j

/-- Money remaining after purchasing a divisible food basket at supplied prices. -/
noncomputable def dietBudgetSlack {F : Type*} [Fintype F] (budget : ℝ) (prices basket : F → ℝ) :
    ℝ :=
  budget - ∑ i, prices i * basket i

/-- Fraction of a positive single nutrient requirement covered, capped at one. -/
noncomputable def nutrientCoverageRatio (delivered required : ℝ) : ℝ :=
  min delivered required / required

/-- Cost of a specified quantity of servings from a batch with divisible portions. -/
noncomputable def servingCost (batchCost batchServings portions : ℝ) : ℝ :=
  batchCost * portions / batchServings

/-- Total required amount of one ingredient for common-recipe portions serving multiple
    households/people. -/
noncomputable def sharedMealDemand {H F : Type*} [Fintype H] (portions : H → ℝ) (recipe : F → ℝ)
    (food : F) : ℝ :=
  (∑ h, portions h) * recipe food

/-- Weighted aggregate physical shortages, retaining the native minimum-stock certificate. -/
noncomputable def weightedShortage {N F : Type*} [Fintype N] [Fintype F] (A : Matrix N F ℝ) (r :
    N → ℝ) (u : F → ℝ) (weights : N → ℝ) : ℝ :=
  ∑ j, weights j * AgriLib.Nutrition.shortage A r u j

/-- Piecewise-linear penalty outside a target nutrient interval. -/
noncomputable def mealRangePenalty (nutrient low high deficiencyWeight excessWeight : ℝ) : ℝ :=
  deficiencyWeight * max 0 (low - nutrient) + excessWeight * max 0 (nutrient - high)

/-- Purchase cost per unit of usable food after edible and retained fractions; denominator must
    be positive. -/
noncomputable def foodPricesAfterLoss (purchasePrice edibleFraction retention : ℝ) : ℝ :=
  purchasePrice / (edibleFraction * retention)

/-- Minimum cash addition required to cover a supplied repair expense, separate from physical
    feasibility. -/
noncomputable def restorationBudgetGap (availableBudget verifiedRepairCost : ℝ) : ℝ :=
  max 0 (verifiedRepairCost - availableBudget)

end AgriLib.NutritionData
