-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.WaterQuota
public import AgriLibTest.WaterPlan
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
The two existing test farms need three and five units. The existing pump can
deliver eight. Give the first farm a protected fourth unit, and vary the
capacity of the second farm's delivery pipe.
-/

@[expose] public noncomputable section
namespace AgriLibTest.WaterQuota

open AgriLib.WaterIrrigation
open AgriLib.WaterIrrigation.Station
open AgriLib.WaterIrrigation.Drought
open AgriLibTest.Reservoir AgriLibTest.WaterPlan

/-- A three-unit pipe forces two units of shortage, even though the same
pump meets every need in the unconstrained test. -/
theorem pipe_binds :
    0 ∈ Shortfalls (pump 12 21) calendar 1 farms (4/5) ∧
    IsLeast {B | ∃ q, MeetsQuota (pump 12 21) calendar 1 farms ![4, 0] ![6, 3] (4/5) q B} 2 := by
  refine ⟨both_farms, ?_⟩
  have opt := least_quota_shortfall (pump 12 21) calendar 1 farms ![4, 0] ![6, 3] (4/5)
    (positive_pump _ _) (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num) (by norm_num)
    (by norm_num [pump, calendar, tank, need, max_def])
    (by norm_num [limit, calendar, need, max_def, min_def, Fin.sum_univ_two,
      diversionLimit, energyFor, pumpEnergy, pump, waterVolumeAtBudget])
  have value : max (allocationDeficit farms ![6, 3])
      ((∑ i, max (farms i) (![4, 0] i)) - limit (pump 12 21) calendar 1 * (4/5)) = 2 := by
    norm_num [allocationDeficit, farms, limit, calendar, need, max_def, min_def,
      Fin.sum_univ_two, diversionLimit, energyFor, pumpEnergy, pump, waterVolumeAtBudget]
  rwa [value] at opt

/-- Even after widening the pipe, the protected fourth unit leaves a
one-unit deficit. Achieving that guarantee requires the full diversion of ten. -/
theorem floor_binds (q : ℝ) :
    MeetsQuota (pump 12 21) calendar 1 farms ![4, 0] ![6, 5] (4/5) q 1 ↔ q = 10 := by
  rw [quota_diversion_iff (pump 12 21) calendar 1 farms ![4, 0] ![6, 5] (4/5) (positive_pump _ _)
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
    (by norm_num)]
  norm_num [allocationDeficit, farms, limit, calendar, tank, need, max_def, min_def,
    Fin.sum_univ_two, diversionLimit, energyFor, pumpEnergy, pump, waterVolumeAtBudget]
  constructor
  · rintro ⟨hl, hu⟩
    exact le_antisymm hu hl
  · rintro rfl
    exact ⟨le_rfl, le_rfl⟩

/-- A promise of nine delivered units cannot be honored even if arbitrary
shortage is allowed. This is a consistency test for the floor itself. -/
theorem unfunded_floor (B : ℝ) :
    ¬ ∃ q, MeetsQuota (pump 12 21) calendar 1 farms ![4, 5] ![6, 5] (4/5) q B := by
  rw [quota_feasible_iff (pump 12 21) calendar 1 farms ![4, 5] ![6, 5] (4/5) (positive_pump _ _)
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
    (by norm_num)]
  norm_num [limit, calendar, need, max_def, min_def, Fin.sum_univ_two,
    diversionLimit, energyFor, pumpEnergy, pump, waterVolumeAtBudget]

end AgriLibTest.WaterQuota
