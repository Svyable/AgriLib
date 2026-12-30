-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.WaterPlan
public import AgriLibTest.Reservoir
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! One pump, two farms and a season after today's diversion. -/
@[expose] public noncomputable section
namespace AgriLibTest.WaterPlan
open AgriLib.WaterIrrigation
open AgriLib.WaterIrrigation.Station
open AgriLib.WaterIrrigation.Drought
open AgriLibTest.Reservoir

/-- New water has just arrived. Today's flows precede the carry limit. -/
def pump (C B : ℝ) : Data where
  available := 15
  capacity := C
  allotment := 12
  density := 1
  gravity := 10
  head := 3
  efficiency := 1/2
  energy := 660
  conversion := 60
  powerRate := 2
  powerFee := 1
  powerBudget := B
  blockSize := 8
  firstRate := 1
  nextRate := 2
  waterFee := 3
  waterBudget := 15

theorem positive_pump (C B : ℝ) : Positive (pump C B) := by
  norm_num [Positive, energyFor, pump, pumpEnergy]

def farms : Fin 2 → ℝ := ![3, 5]

theorem nonnegative_needs : ∀ i, 0 ≤ farms i := by
  intro i
  fin_cases i <;> norm_num [farms]

/-- Ten units can be diverted and eight delivered exactly, with five
units left to start tomorrow. The tank threshold is independent. -/
theorem both_farms :
    0 ∈ Shortfalls (pump 12 21) calendar 1 farms (4/5) := by
  rw [full_service_iff _ _ _ _ _ (positive_pump _ _) nonnegative_needs (by norm_num)]
  norm_num [limit, calendar, tank, need, max_def, min_def, grossIrrigationDemand,
    farms, Fin.sum_univ_two, diversionLimit, energyFor, pumpEnergy, pump, waterVolumeAtBudget]

/-- Reducing only the electricity budget by two forces a shortfall of 4/5. -/
theorem cut_power :
    IsLeast (Shortfalls (pump 12 19) calendar 1 farms (4/5)) (4/5) := by
  have h : ∃ q, CanRun (pump 12 19) calendar 1 q := by
    rw [feasible_iff _ _ _ (positive_pump _ _)]
    norm_num [limit, calendar, tank, need, max_def, min_def, diversionLimit,
      energyFor, pumpEnergy, pump, waterVolumeAtBudget]
  have opt := least_shortfall _ _ _ farms (4/5) (positive_pump _ _) nonnegative_needs
    (by norm_num) h
  have value : max 0 ((∑ i, farms i) - limit (pump 12 19) calendar 1 * (4/5)) = 4/5 := by
    norm_num [limit, calendar, need, max_def, min_def, farms, Fin.sum_univ_two,
      diversionLimit, energyFor, pumpEnergy, pump, waterVolumeAtBudget]
  rwa [value] at opt

/-- No choice of today's power budget can cure a tank that is too small. -/
theorem capacity_veto (B : ℝ) : ¬ ∃ q, CanRun (pump 11 B) calendar 1 q := by
  rintro ⟨q, hq⟩
  have h := ((canRun_iff _ _ _ (positive_pump 11 B) q).mp hq).2.2
  norm_num [pump, calendar, tank, need, max_def] at h

end AgriLibTest.WaterPlan
