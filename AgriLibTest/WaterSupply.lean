-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.WaterSupply
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Exact illustrative data for A021–A026 and a binding electricity budget. -/

@[expose] public section

namespace AgriLibTest.WaterSupply

open AgriLib.WaterIrrigation

theorem rain_threshold :
    netIrrigationDemand 12 5 = 7 ∧ netIrrigationDemand 12 15 = 0 := by
  norm_num [netIrrigationDemand, max_def]

theorem gross_volume : grossIrrigationDemand 8 (4 / 5) = 10 := by
  norm_num [grossIrrigationDemand]

theorem closing_volume : waterBalance 10 3 1 5 2 1 = 6 := by
  norm_num [waterBalance]

theorem energy_input : pumpEnergy 1 10 2 3 (1 / 2) = 120 := by
  norm_num [pumpEnergy]

theorem converted_bill : pumpingCost 7200000 3600000 3 1 = 7 := by
  norm_num [pumpingCost]

theorem comparison_and_tie :
    waterUseProductivity 12 4 < waterUseProductivity 8 2 ∧
    waterUseProductivity 16 4 = waterUseProductivity 8 2 := by
  norm_num [waterUseProductivity]

/-- Water permits 12 units and the energy quota permits 11. Exactly 10 are
required to deliver 8. At two per diverted unit plus one fixed, the sharp
budget is 21. The comparison holds for every real budget, including below fee. -/
theorem budget_threshold (b : ℝ) :
    (∃ v, 0 ≤ v ∧ netIrrigationDemand 12 4 ≤ v * (4 / 5) ∧ v ≤ 12 ∧
      pumpEnergy 1 10 v 3 (1 / 2) ≤ 660 ∧
      pumpingCost (pumpEnergy 1 10 v 3 (1 / 2)) 60 2 1 ≤ b) ↔ 21 ≤ b := by
  rw [irrigation_feasible_iff (ρ := 1) (g := 10) (h := 3) (e := 1 / 2) (c := 60) (t := 2)
    12 660 b 1 12 4 (4 / 5) (by norm_num [pumpEnergy]) (by norm_num)
    (by norm_num) (by norm_num)]
  norm_num [grossIrrigationDemand, netIrrigationDemand, max_def, diversionLimit,
    le_min_iff, pumpEnergy]
  constructor <;> intro h <;> linarith

end AgriLibTest.WaterSupply
