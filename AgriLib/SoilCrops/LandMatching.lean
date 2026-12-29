/-
Copyright (c) 2026 Sven Hardy Benson.
SPDX-License-Identifier: 0BSD
See LIBLICENSE.md for the project covenant.

Mathematical inspiration: EcoLib v0.37.0, jdhart81/viridis-research,
P8 Land Equivalent Ratio (EcoLib commit fb6de7a1eb28086769efd61b5428ddbc86bcb422).
This is an independent AgriLib formulation and resource/cost extension, not a
copy of EcoLib's source. Land equivalent ratio is classical (Mead–Willey 1980).
-/
module

public import AgriLib.SoilCrops
public import AgriLib.Production
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Matching intercrop output with sole crops under scarce resources

A mixed production system occupies a supplied area and produces a vector of crops.
Given positive sole yields and constant supplied mixture yields, each crop has a
least matching sole area. Unlike a scalar comparison of land alone, the same
componentwise minimal allocation jointly minimizes every nonnegative linear
resource use and every nonnegative linear variable cost. The fixed-cost comparison
is conditional on operating the specified sole-crop system.

These are exact accounting statements. Areas and yield densities must use coherent
units and costs the same currency and period. No biological yield response,
farm-level empirical advantage, or profitability claim is built into the model.
-/

@[expose] public noncomputable section

namespace AgriLib.SoilCrops

open scoped BigOperators
open AgriLib.Production

variable {C R : Type*}

/-- Least matching area per crop for a mixture plot of the supplied area. -/
def matchingArea (mixtureArea : ℝ) (soleYield mixtureYield : C → ℝ) (c : C) : ℝ :=
  mixtureArea * mixtureYield c / soleYield c

/-- Sole-crop allocation matches every component of a mixture plot's production. -/
def MatchesMixture (mixtureArea : ℝ) (soleYield mixtureYield planted : C → ℝ) : Prop :=
  ∀ c, mixtureArea * mixtureYield c ≤ planted c * soleYield c

/-- Each coordinate of a matching allocation is bounded below by the canonical one. -/
theorem matchingArea_le (mixtureArea : ℝ) (soleYield mixtureYield planted : C → ℝ)
    (hsole : ∀ c, 0 < soleYield c)
    (hmatch : MatchesMixture mixtureArea soleYield mixtureYield planted) :
    ∀ c, matchingArea mixtureArea soleYield mixtureYield c ≤ planted c := by
  intro c
  exact (div_le_iff₀ (hsole c)).2 (hmatch c)

/-- Exact component output at the canonical allocation; no slack is required. -/
theorem matchingArea_output (mixtureArea : ℝ) (soleYield mixtureYield : C → ℝ)
    (hsole : ∀ c, 0 < soleYield c) (c : C) :
    matchingArea mixtureArea soleYield mixtureYield c * soleYield c =
      mixtureArea * mixtureYield c := by
  unfold matchingArea
  exact div_mul_cancel₀ _ (hsole c).ne'

/-- The canonical allocation is nonnegative for nonnegative physical targets. -/
theorem matchingArea_nonneg (mixtureArea : ℝ) (soleYield mixtureYield : C → ℝ)
    (ha : 0 ≤ mixtureArea) (hy : ∀ c, 0 ≤ mixtureYield c)
    (hsole : ∀ c, 0 < soleYield c) :
    ∀ c, 0 ≤ matchingArea mixtureArea soleYield mixtureYield c := by
  intro c
  exact div_nonneg (mul_nonneg ha (hy c)) (hsole c).le

variable [Fintype C]

/-- Land equivalent ratio, namely total sole area matching one unit of mixture land. -/
def landEquivalentRatio (soleYield mixtureYield : C → ℝ) : ℝ :=
  ∑ c, matchingArea 1 soleYield mixtureYield c

/-- All units of mixture area scale the same land-equivalent requirement. -/
theorem total_matchingArea (mixtureArea : ℝ) (soleYield mixtureYield : C → ℝ) :
    (∑ c, matchingArea mixtureArea soleYield mixtureYield c) =
      mixtureArea * landEquivalentRatio soleYield mixtureYield := by
  unfold landEquivalentRatio matchingArea
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [mul_div_assoc, one_mul]

/-- Native land slack is maximal at the canonical matching allocation. -/
theorem matchingArea_slack_ge (mixtureArea available : ℝ)
    (soleYield mixtureYield planted : C → ℝ) (hsole : ∀ c, 0 < soleYield c)
    (hmatch : MatchesMixture mixtureArea soleYield mixtureYield planted) :
    landUseSlack available planted ≤
      landUseSlack available (matchingArea mixtureArea soleYield mixtureYield) := by
  unfold landUseSlack
  exact sub_le_sub_left (Finset.sum_le_sum (fun c _ ↦
    matchingArea_le mixtureArea soleYield mixtureYield planted hsole hmatch c)) available

/-- Native resource use is minimized simultaneously for every nonnegative intensity row. -/
theorem matchingArea_resource_le (mixtureArea : ℝ) (soleYield mixtureYield planted : C → ℝ)
    (intensity : R → C → ℝ) (hsole : ∀ c, 0 < soleYield c)
    (hi : ∀ r c, 0 ≤ intensity r c)
    (hmatch : MatchesMixture mixtureArea soleYield mixtureYield planted) (r : R) :
    inputRequirement intensity (matchingArea mixtureArea soleYield mixtureYield) r ≤
      inputRequirement intensity planted r := by
  unfold inputRequirement
  exact Finset.sum_le_sum (fun c _ ↦ mul_le_mul_of_nonneg_left
    (matchingArea_le mixtureArea soleYield mixtureYield planted hsole hmatch c) (hi r c))

/-- The entire cost excess of another allocation is priced excess area. -/
theorem matchingArea_cost_gap (mixtureArea fixed : ℝ)
    (soleYield mixtureYield planted unitCost : C → ℝ) :
    fixedVariableCost fixed unitCost planted -
      fixedVariableCost fixed unitCost (matchingArea mixtureArea soleYield mixtureYield) =
        ∑ c, unitCost c * (planted c - matchingArea mixtureArea soleYield mixtureYield c) := by
  unfold fixedVariableCost
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- The canonical allocation minimizes native production cost at nonnegative unit costs. -/
theorem matchingArea_cost_le (mixtureArea fixed : ℝ)
    (soleYield mixtureYield planted unitCost : C → ℝ) (hsole : ∀ c, 0 < soleYield c)
    (hc : ∀ c, 0 ≤ unitCost c)
    (hmatch : MatchesMixture mixtureArea soleYield mixtureYield planted) :
    fixedVariableCost fixed unitCost (matchingArea mixtureArea soleYield mixtureYield) ≤
      fixedVariableCost fixed unitCost planted := by
  apply sub_nonneg.mp
  rw [matchingArea_cost_gap]
  exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (hc c)
    (sub_nonneg.mpr (matchingArea_le mixtureArea soleYield mixtureYield planted hsole hmatch c))

/-- Exact simultaneous land, resource and operating-budget feasibility.
No search over alternate sole-crop allocations is needed: the canonical plan
satisfies all caps iff any matching plan does. Zero resources/crops are allowed.
-/
theorem exists_matching_budget_iff (mixtureArea available fixed budget : ℝ)
    (soleYield mixtureYield unitCost : C → ℝ) (intensity : R → C → ℝ) (capacity : R → ℝ)
    (ha : 0 ≤ mixtureArea) (hy : ∀ c, 0 ≤ mixtureYield c)
    (hsole : ∀ c, 0 < soleYield c) (hc : ∀ c, 0 ≤ unitCost c)
    (hi : ∀ r c, 0 ≤ intensity r c) :
    (∃ planted : C → ℝ, MatchesMixture mixtureArea soleYield mixtureYield planted ∧
      productionFeasible intensity planted capacity ∧ 0 ≤ landUseSlack available planted ∧
      fixedVariableCost fixed unitCost planted ≤ budget) ↔
    (productionFeasible intensity (matchingArea mixtureArea soleYield mixtureYield) capacity ∧
      0 ≤ landUseSlack available (matchingArea mixtureArea soleYield mixtureYield) ∧
      fixedVariableCost fixed unitCost (matchingArea mixtureArea soleYield mixtureYield) ≤ budget) := by
  constructor
  · rintro ⟨planted, hm, hf, hl, hb⟩
    refine ⟨⟨matchingArea_nonneg mixtureArea soleYield mixtureYield ha hy hsole, ?_⟩,
      hl.trans (matchingArea_slack_ge mixtureArea available soleYield mixtureYield planted hsole hm),
      (matchingArea_cost_le mixtureArea fixed soleYield mixtureYield planted unitCost
        hsole hc hm).trans hb⟩
    intro r
    have h := hf.2 r
    unfold remainingResource at h ⊢
    linarith [matchingArea_resource_le mixtureArea soleYield mixtureYield planted intensity
      hsole hi hm r]
  · rintro ⟨hf, hl, hb⟩
    refine ⟨matchingArea mixtureArea soleYield mixtureYield, ?_, hf, hl, hb⟩
    intro c
    exact (matchingArea_output mixtureArea soleYield mixtureYield hsole c).ge

end AgriLib.SoilCrops
