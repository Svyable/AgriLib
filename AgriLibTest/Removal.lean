-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.SurplusSales
public import AgriLib.GrainCapacity
import Mathlib.Tactic.NormNum

public section
namespace AgriLibTest.Removal
open AgriLib.SeasonsStorage

/-- Ten tonnes arrive before a half-retention season with a three-tonne order. -/
theorem sizing :
    removalCapacity [(1,10,0),(1/2,0,3)] = 6 ∧
    peakStock [(1,10,0),(1/2,0,3)] 0 = 10 ∧
    openingReserve [(1,10,0),(1/2,0,3)] = 0 := by
  norm_num [removalCapacity, openingReserve, stockShortfall, peakStock, stockAfterFlow,
    retainedStock, max_def]

theorem unavoidable :
    IsLeast {d | ∃ z, routedPlan 6 1 [(1,10,0),(1/2,0,3)] 0 z d} 3 := by
  have h := least_discard (K := 1) (by norm_num)
    (least_removal [(1,10,0),(1/2,0,3)] (by simp) (by simp; norm_num)
      (s := 0) (C := 6) sizing.2.2.le (by norm_num) sizing.1.le)
  norm_num [stockShortfall, overflowTotal, stockAfterFlow, retainedStock, storageCapacityExcess,
    min_def, max_def] at h
  exact h

theorem fee :
    IsGreatest {f | ∃ z d, routedPlan 8 1 [(1,10,0),(1/2,0,3)] 0 z d ∧
      f + (5*z+25*d) ≤ 95} 60 := by
  have h := expansion_fee (xs := [(1,10,0),(1/2,0,3)]) (s := 0) (C := 6) (by simp) (by simp; norm_num)
    (K := 1) (c := 5) (p := 25) (D := 8) (by norm_num) (by norm_num) (by norm_num)
    sizing.2.2.le (by norm_num) sizing.1.le (by norm_num)
  norm_num [removalBill, stockShortfall, overflowTotal, stockAfterFlow, retainedStock,
    storageCapacityExcess, min_def, max_def] at h
  exact h

/-- Doubling stock makes removing half a tonne early preferable to removing one later. -/
theorem growth :
    removalPlan 1 [(1,0,0),(2,0,0)] 1 (1/2) ∧
    overflowTotal 1 [(1,0,0),(2,0,0)] 1 = 1 := by
  constructor
  · rw [removalPlan]
    refine ⟨by norm_num, le_rfl, 1/2, 0, ?_, ?_, ?_⟩
    · norm_num [stockAfterFlow, retainedStock]
    · rw [removalPlan]
      refine ⟨by norm_num, by norm_num, 1, 0, ?_, ?_, ?_⟩ <;>
        norm_num [removalPlan, stockAfterFlow, retainedStock]
    · norm_num [stockAfterFlow, retainedStock]
  · norm_num [overflowTotal, stockAfterFlow, retainedStock, storageCapacityExcess, max_def, min_def]

/-- A net payment for removal can make voluntary sales preferable to zero overflow. -/
theorem sale :
    routedPlan 1 1 [(1,0,0)] 1 1 0 ∧
      (-1 : ℝ)*1 + 2*0 < removalBill (-1) 2 1 (overflowTotal 1 [(1,0,0)] 1) := by
  constructor
  · refine ⟨?_,le_rfl,by norm_num,by norm_num⟩
    rw [removalPlan]
    refine ⟨by norm_num,le_rfl,0,0,?_,?_,?_⟩ <;> norm_num [removalPlan, stockAfterFlow, retainedStock]
  · norm_num [removalBill, stockShortfall, overflowTotal, stockAfterFlow, retainedStock,
      storageCapacityExcess, min_def, max_def]

/-- At capacity eight the buyer takes three, between minimum removal two
and maximum sale four. Neither extreme alone realizes this profit. -/
theorem interior_sale :
    IsGreatest {v | ∃ q d, routedPlan 8 3 [(1,10,0),(1/2,0,3)] 0 q d ∧ v = 12*(q-d)-25*d} 36 := by
  have h := sale_value
    (least_removal [(1,10,0),(1/2,0,3)] (by simp) (by simp; norm_num)
      (s := 0) (C := 8) sizing.2.2.le (by norm_num) (by rw [sizing.1]; norm_num))
    (greatest_removal _ (by simp) (by simp; norm_num) sizing.2.2.le
      (by norm_num) (by rw [sizing.1]; norm_num))
    (K := 3) (price := 12) (fee := 25) (by norm_num) (by norm_num) (by norm_num)
  norm_num [salePotential,openingReserve,stockShortfall,overflowTotal,stockAfterFlow,
    retainedStock,storageCapacityExcess,min_def,max_def] at h
  exact h

end AgriLibTest.Removal
