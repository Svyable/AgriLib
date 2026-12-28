/-
Copyright (c) 2026 Sven Hardy Benson.
SPDX-License-Identifier: 0BSD
See LIBLICENSE.md for the project covenant.
-/
module

public import AgriLib.SoilCrops.LandMatching
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! # Joint land, labor and capital matching regressions -/

@[expose] public noncomputable section

namespace AgriLibTest.SoilCrops.LandMatching

open AgriLib.SoilCrops AgriLib.Production

/-- Sole yields per unit area for two distinct crops. -/
def sole : Fin 2 → ℝ := fun c ↦ if c = 0 then 6 else 4

/-- Mixture yields per unit area. -/
def mixture : Fin 2 → ℝ := fun c ↦ if c = 0 then 4 else 3

/-- Variable cost per unit of sole area. -/
def price : Fin 2 → ℝ := fun c ↦ if c = 0 then 9 else 8

/-- Labor hours per unit of sole area. -/
def labor : Unit → Fin 2 → ℝ := fun _ c ↦ if c = 0 then 3 else 4

/-- The illustrative mixture occupies one hectare; its sole equivalent is 17/12 hectares. -/
theorem matching_land : landEquivalentRatio sole mixture = 17/12 := by
  norm_num [landEquivalentRatio, matchingArea, sole, mixture, Fin.sum_univ_two]

/-- The canonical sole system has fixed cost two and total cost fourteen. -/
theorem matching_cost :
    fixedVariableCost 2 price (matchingArea 1 sole mixture) = 14 := by
  norm_num [fixedVariableCost, price, matchingArea, sole, mixture, Fin.sum_univ_two]

/-- The canonical sole system uses exactly five labor hours. -/
theorem matching_labor : inputRequirement labor (matchingArea 1 sole mixture) () = 5 := by
  norm_num [inputRequirement, labor, matchingArea, sole, mixture, Fin.sum_univ_two]

private theorem sole_pos : ∀ c, 0 < sole c := by
  intro c
  fin_cases c <;> norm_num [sole]

private theorem mixture_nonneg : ∀ c, 0 ≤ mixture c := by
  intro c
  fin_cases c <;> norm_num [mixture]

private theorem price_nonneg : ∀ c, 0 ≤ price c := by
  intro c
  fin_cases c <;> norm_num [price]

private theorem labor_nonneg : ∀ r c, 0 ≤ labor r c := by
  intro r c
  fin_cases c <;> norm_num [labor]

/-- The land, labor, and budget boundary can be attained simultaneously. -/
theorem simultaneous_boundary :
    ∃ planted : Fin 2 → ℝ, MatchesMixture 1 sole mixture planted ∧
      productionFeasible labor planted (fun _ ↦ 5) ∧
      0 ≤ landUseSlack (17/12) planted ∧ fixedVariableCost 2 price planted ≤ 14 := by
  apply (exists_matching_budget_iff 1 (17/12) 2 14 sole mixture price labor (fun _ ↦ 5)
    (by norm_num) mixture_nonneg sole_pos price_nonneg labor_nonneg).2
  refine ⟨⟨matchingArea_nonneg 1 sole mixture (by norm_num) mixture_nonneg sole_pos, ?_⟩,
    ?_, ?_⟩
  · intro r
    cases r
    rw [remainingResource, matching_labor]
    norm_num
  · rw [landUseSlack, total_matchingArea, matching_land]
    norm_num
  · rw [matching_cost]

/-- Enough land and labor do not repair an insufficient operating budget. -/
theorem budget_bottleneck :
    ¬ ∃ planted : Fin 2 → ℝ, MatchesMixture 1 sole mixture planted ∧
      productionFeasible labor planted (fun _ ↦ 5) ∧
      0 ≤ landUseSlack 2 planted ∧ fixedVariableCost 2 price planted ≤ 13 := by
  rintro ⟨planted, hmatch, _, _, hcost⟩
  have h := matchingArea_cost_le 1 2 sole mixture planted price sole_pos price_nonneg hmatch
  rw [matching_cost] at h
  linarith

/-- A large budget cannot compensate inadequate physical land. -/
theorem land_bottleneck :
    ¬ ∃ planted : Fin 2 → ℝ, MatchesMixture 1 sole mixture planted ∧
      productionFeasible labor planted (fun _ ↦ 100) ∧
      0 ≤ landUseSlack 1 planted ∧ fixedVariableCost 2 price planted ≤ 100 := by
  rintro ⟨planted, hmatch, _, hland, _⟩
  have h := matchingArea_slack_ge 1 1 sole mixture planted sole_pos hmatch
  have hcanon := hland.trans h
  rw [landUseSlack, total_matchingArea, matching_land] at hcanon
  norm_num at hcanon

/-- Nor does ample land and cash compensate inadequate modeled labor. -/
theorem labor_bottleneck :
    ¬ ∃ planted : Fin 2 → ℝ, MatchesMixture 1 sole mixture planted ∧
      productionFeasible labor planted (fun _ ↦ 4) ∧
      0 ≤ landUseSlack 2 planted ∧ fixedVariableCost 2 price planted ≤ 100 := by
  rintro ⟨planted, hmatch, hf, _, _⟩
  have h := matchingArea_resource_le 1 sole mixture planted labor sole_pos labor_nonneg hmatch ()
  rw [matching_labor] at h
  have hcap := hf.2 ()
  unfold remainingResource at hcap
  linarith

/-- A land advantage alone does not establish a cost advantage.
A supplied mixture cost of sixteen exceeds the exact matching sole cost fourteen. -/
theorem land_advantage_cost_disadvantage :
    1 < landEquivalentRatio sole mixture ∧
      fixedVariableCost 2 price (matchingArea 1 sole mixture) < 16 := by
  rw [matching_land, matching_cost]
  norm_num

/-- Dropping nonnegative unit costs breaks the minimal-cost property. -/
theorem negative_price_falsifier :
    MatchesMixture 1 (fun _ : Unit ↦ 1) (fun _ ↦ 1) (fun _ ↦ 2) ∧
      fixedVariableCost 0 (fun _ : Unit ↦ -1) (fun _ ↦ 2) <
        fixedVariableCost 0 (fun _ : Unit ↦ -1)
          (matchingArea 1 (fun _ ↦ 1) (fun _ ↦ 1)) := by
  constructor
  · intro _
    norm_num [MatchesMixture]
  · norm_num [fixedVariableCost, matchingArea]

end AgriLibTest.SoilCrops.LandMatching
