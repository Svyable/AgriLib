-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.Logistics.LossyRouteInventory
import Mathlib.Tactic.NormNum

/-! Exact source and destination reserve, zero retention and dated cash examples. -/

@[expose] public noncomputable section

namespace AgriLibTest.LossyRouteInventory

open AgriLib.Logistics AgriLib.SeasonsStorage AgriLib.FarmFinance

/-- Half of the source stock survives to cover a two-tonne local delivery. -/
def source : List (ℝ × ℝ × ℝ) := [(1 / 2,0,2)]

/-- The recipient must consume one tonne before dispatch arrives. -/
def beforeArrival : List (ℝ × ℝ × ℝ) := [(1,0,1)]

/-- The recipient owes three more tonnes after arrival. -/
def afterArrival : List (ℝ × ℝ × ℝ) := [(1,0,3)]

theorem source_rates : ∀ row ∈ source, 0 < row.1 := by
  simp [source]

theorem destination_rates : ∀ row ∈ afterArrival, 0 < row.1 := by
  simp [afterArrival]

theorem precovered : coversSchedule beforeArrival 1 := by
  norm_num [beforeArrival, coversSchedule, stockAfterFlow, retainedStock]

theorem required_load :
    minimumDispatch afterArrival (finalStock beforeArrival 1) (1 / 2) = 6 := by
  norm_num [minimumDispatch, afterArrival, beforeArrival, finalStock, openingReserve,
    stockShortfall, stockAfterFlow, retainedStock]

theorem source_room : maximumDispatch source 10 7 = 6 := by
  norm_num [maximumDispatch, source, openingReserve, stockShortfall]

/-- Exactly six tonnes must leave the source, including the three tonnes
lost on the route: fewer miss the destination's deadline, more miss the
source's independent local promise. -/
theorem unique_load (x : ℝ) :
    DispatchFeasible source beforeArrival afterArrival 10 1 7 (1 / 2) x ↔ x = 6 := by
  rw [dispatch_iff source beforeArrival afterArrival 10 1 7 (1 / 2) x
    source_rates destination_rates (by norm_num), required_load, source_room]
  exact ⟨fun h ↦ le_antisymm h.2.2 h.2.1,
    by rintro rfl; exact ⟨precovered,le_rfl,le_rfl⟩⟩

/-- Five tonnes of road capacity do not suffice. -/
theorem capacity_failure :
    ¬ ∃ x, DispatchFeasible source beforeArrival afterArrival 10 1 5 (1 / 2) x := by
  rw [exists_dispatch_iff source beforeArrival afterArrival 10 1 5 (1 / 2)
    source_rates destination_rates (by norm_num), required_load]
  norm_num [maximumDispatch, source, openingReserve, stockShortfall]

/-- Even abundant later deliveries cannot satisfy an earlier withdrawal. -/
theorem missed_deadline (x : ℝ) :
    ¬ DispatchFeasible [] beforeArrival [] 100 0 100 1 x := by
  intro h
  have hpre := h.2.2.2.1
  norm_num [beforeArrival, coversSchedule, stockAfterFlow, retainedStock] at hpre

/-- Arbitrarily large loading cannot restore positive delivered stock when
retention is zero. -/
theorem full_transit_loss :
    ¬ ∃ x, DispatchFeasible source beforeArrival afterArrival 100 1 100 0 x := by
  rw [zero_retention_iff source beforeArrival afterArrival 100 1 100
    source_rates destination_rates]
  norm_num [afterArrival, beforeArrival, finalStock, openingReserve, stockShortfall,
    stockAfterFlow, retainedStock]

/-- With a fixed fee of one, rate two per mass-distance unit, distance one,
and opening cash five, this precise six-tonne shipment requires eight
currency units of bridge finance even though a later receipt is twenty. -/
theorem funded_boundary (bridge : ℝ) :
    (∃ x, DispatchFeasible source beforeArrival afterArrival 10 1 7 (1 / 2) x ∧
      DatedCashCover 5 (routeCost x 1 2 1) 20 bridge) ↔ 8 ≤ bridge := by
  rw [funded_dispatch_iff source beforeArrival afterArrival 10 1 7 (1 / 2)
    5 1 2 1 20 bridge source_rates destination_rates (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num), required_load, source_room]
  norm_num [routeCost, precovered]

/-- A later sale of ten tonnes retained at half and priced two per tonne
provides ten currency units. Terminal wealth six is positive, yet paying
a six-unit bill beforehand out of opening cash two needs a bridge of four. -/
theorem retained_stock_illiquidity :
    let receipt := carryOverValue 10 (1 / 2) 2 0
    periodCashAfter 2 receipt 6 0 0 = 6 ∧
      ¬ DatedCashCover 2 6 receipt 0 ∧
      ∀ bridge, DatedCashCover 2 6 receipt bridge ↔ 4 ≤ bridge := by
  dsimp only
  have hreceipt : carryOverValue 10 (1 / 2) 2 0 = 10 := by
    norm_num [carryOverValue, retainedStock]
  rw [hreceipt]
  refine ⟨by norm_num [periodCashAfter],?_,?_⟩
  · rw [dated_cash_iff 2 6 10 0 (by norm_num) (by norm_num)]
    norm_num
  · intro bridge
    rw [dated_cash_iff 2 6 10 bridge (by norm_num) (by norm_num)]
    norm_num

end AgriLibTest.LossyRouteInventory
end
