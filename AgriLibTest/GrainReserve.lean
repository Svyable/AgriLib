-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.GrainReserve
import Mathlib.Tactic.NormNum

public section
namespace AgriLibTest.GrainReserve
open AgriLib.SeasonsStorage

theorem catalog : stockAfterFlow 10 (4/5) 3 5 = 6 := by
  norm_num [stockAfterFlow, retainedStock]

theorem delivery (s : ℝ) :
    coversSchedule [(4/5,3,5),(1/2,0,3)] s ↔ 10 ≤ s := by
  rw [coversSchedule_iff _ (by simp)]
  norm_num [openingReserve, stockShortfall, max_def]

theorem lateHarvest :
    0 < stockAfterFlow (stockAfterFlow 0 1 0 2) 1 5 0 ∧
    ¬ coversSchedule [(1,0,2),(1,5,0)] 0 := by
  norm_num [coversSchedule, stockAfterFlow, retainedStock]

theorem totalLoss :
    openingReserve [(0,0,1)] = 0 ∧ ∀ s, ¬ coversSchedule [(0,0,1)] s := by
  simp [openingReserve, coversSchedule, stockAfterFlow, retainedStock]

end AgriLibTest.GrainReserve
