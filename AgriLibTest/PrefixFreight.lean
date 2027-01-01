-- SPDX-License-Identifier: 0BSD
module

import AgriLib.Logistics.PrefixFreight
import Mathlib.Tactic

open AgriLib.Logistics AgriLib.FarmFinance AgriLib.SeasonsStorage

private noncomputable def ledger (t : ℕ) : ℝ :=
  if t = 1 then 5 else if t = 2 then -8 else 0

-- The physical minimum shipment is 4 tonnes, and the departure debit is 4.
-- Opening cash 2; other cashflows 0, +5, -8. Prefixes are 2,-2,3,-5.
-- The last obligation, omitted by the old two-date check, binds the bridge.
example : peakBridgeNeed 2 (freightNet ledger 0 4 1 1 0) 3 = 5 := by
  apply le_antisymm
  · apply (prefix_cash_iff 2 _ 3 5).mp
    refine ⟨by norm_num, ?_⟩
    intro t ht
    interval_cases t <;>
      norm_num [cashBalancePrefix, freightNet, ledger, routeCost, Finset.sum_range_succ]
  · obtain ⟨_, hc⟩ := (prefix_cash_iff 2 _ 3 _).mpr (le_refl
      (peakBridgeNeed 2 (freightNet ledger 0 4 1 1 0) 3))
    have hfinal := hc 3 le_rfl
    norm_num [cashBalancePrefix, freightNet, ledger, routeCost, Finset.sum_range_succ] at hfinal
    linarith

example : ¬ PrefixCashCover 2 (freightNet ledger 0 4 1 1 0) 3 2 := by
  intro h
  have hd := h.2 3 le_rfl
  norm_num [cashBalancePrefix, freightNet, ledger, routeCost, Finset.sum_range_succ] at hd

-- A late receipt doesn't fund an earlier expense even when terminal cash is positive.
private noncomputable def late (t : ℕ) : ℝ := if t = 1 then 10 else 0

example : 0 ≤ cashBalancePrefix 2 (freightNet late 0 4 1 1 0) 2 := by
  norm_num [cashBalancePrefix, freightNet, late, routeCost, Finset.sum_range_succ]

example : ¬ PrefixCashCover 2 (freightNet late 0 4 1 1 0) 2 0 := by
  intro h
  have hfirst := h.2 1 (by decide)
  norm_num [cashBalancePrefix, freightNet, late, routeCost, Finset.sum_range_succ] at hfirst

-- Actual physical shipment: source10, loading cap6, recipient needs2,
-- transit keeps 1/2, so the least loading is 4 and source still holds6.
example : DispatchFeasible [] [] [(1,0,2)] 10 0 6 (1/2) 4 := by
  norm_num [DispatchFeasible, coversSchedule, finalStock, routeDelivered, stockAfterFlow, retainedStock]

example : ¬ DispatchFeasible [] [] [(1,0,2)] 10 0 6 (1/2) 3 := by
  norm_num [DispatchFeasible, coversSchedule, finalStock, routeDelivered, stockAfterFlow, retainedStock]

#print axioms AgriLib.Logistics.PrefixCashCover
#print axioms AgriLib.Logistics.prefix_cash_iff
#print axioms AgriLib.Logistics.least_prefix_cash
#print axioms AgriLib.Logistics.prefix_cash_antitone
#print axioms AgriLib.Logistics.freightNet
#print axioms AgriLib.Logistics.freight_bridge_mono
#print axioms AgriLib.Logistics.PrefixFundedDispatch
#print axioms AgriLib.Logistics.prefix_funded_dispatch_iff
#print axioms AgriLib.Logistics.least_prefix_funded_dispatch
