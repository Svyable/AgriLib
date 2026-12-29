/-
Copyright (c) 2026 Sven Hardy Benson.
SPDX-License-Identifier: 0BSD
See LIBLICENSE.md for the project covenant.
-/
module

public import AgriLib.Logistics
public import AgriLib.GrainReserve
public import AgriLib.FarmFinance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Lossy-route inventory and dated liquidity

One divisible shipment leaves a source before its local continuation and
reaches a recipient after the recipient's pre-arrival schedule. The transit
retention, source and destination obligations, and loading cap are supplied.
Physical quantities use coherent mass units. The schedule API retains its
native order: loss, fresh harvest, then withdrawal. Arrival cannot satisfy
a previously missed deadline. There is no intermediate capacity or
disposal constraint in this model.

The cash extension is a two-date accounting certificate: the freight bill
is paid at departure and a specified nonnegative receipt arrives later.
The receipt is an external payment, not an extra withdrawal from
inventory already committed to delivery. Amounts use one currency; there
is no lending, default, interest or stochastic transport guarantee.
-/

@[expose] public noncomputable section

namespace AgriLib.Logistics

open AgriLib.SeasonsStorage AgriLib.FarmFinance

/-- Boundary stock after all rows, with the same order as coversSchedule. -/
def finalStock : List (ℝ × ℝ × ℝ) → ℝ → ℝ
  | [], s => s
  | (r,h,w) :: rows, s => finalStock rows (stockAfterFlow s r h w)

/-- The two schedules can be checked across their shared boundary. -/
theorem covers_append (pre post : List (ℝ × ℝ × ℝ)) (s : ℝ) :
    coversSchedule (pre ++ post) s ↔
      coversSchedule pre s ∧ coversSchedule post (finalStock pre s) := by
  induction pre generalizing s with
  | nil =>
    simp only [List.nil_append, coversSchedule, finalStock]
    cases post with
    | nil => simp [coversSchedule]
    | cons row rows =>
      obtain ⟨r,h,w⟩ := row
      simp only [coversSchedule]
      tauto
  | cons row rows ih =>
    obtain ⟨r,h,w⟩ := row
    simp only [List.cons_append, coversSchedule, finalStock, ih]
    tauto

/-- Native route delivery never exceeds loading for physical retention. -/
theorem delivered_bounds (x r : ℝ) (hx : 0 ≤ x) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    0 ≤ routeDelivered x r ∧ routeDelivered x r ≤ x := by
  exact ⟨mul_nonneg hx hr, by simpa [routeDelivered] using mul_le_mul_of_nonneg_left hr' hx⟩

/-- Consecutive route-retention factors compose without double-counting mass. -/
theorem delivered_compose (x r s : ℝ) :
    routeDelivered (routeDelivered x r) s = routeDelivered x (r * s) := by
  simp [routeDelivered, mul_assoc]

/-- Least shipment required at arrival; the denominator must be positive. -/
def minimumDispatch (after : List (ℝ × ℝ × ℝ)) (stockAtArrival retention : ℝ) : ℝ :=
  stockShortfall stockAtArrival (openingReserve after) / retention

/-- Maximum dispatch that leaves the source its local reserve and fits loading capacity. -/
def maximumDispatch (source : List (ℝ × ℝ × ℝ)) (sourceStock capacity : ℝ) : ℝ :=
  min capacity (sourceStock - openingReserve source)

/-- One shipment must protect the source's obligations, arrive in time for
remaining recipient obligations, and never exceed the loading cap. -/
def DispatchFeasible (source beforeArrival afterArrival : List (ℝ × ℝ × ℝ))
    (sourceStock recipientStock capacity retention x : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ capacity ∧ coversSchedule source (sourceStock - x) ∧
    coversSchedule beforeArrival recipientStock ∧
    coversSchedule afterArrival (finalStock beforeArrival recipientStock + routeDelivered x retention)

/-- At positive retention the entire feasible dispatch interval is exact. -/
theorem dispatch_iff (source beforeArrival afterArrival : List (ℝ × ℝ × ℝ))
    (sourceStock recipientStock capacity retention x : ℝ)
    (hs : ∀ row ∈ source, 0 < row.1)
    (hd : ∀ row ∈ afterArrival, 0 < row.1) (hr : 0 < retention) :
    DispatchFeasible source beforeArrival afterArrival sourceStock recipientStock capacity retention x ↔
      coversSchedule beforeArrival recipientStock ∧
      minimumDispatch afterArrival (finalStock beforeArrival recipientStock) retention ≤ x ∧
      x ≤ maximumDispatch source sourceStock capacity := by
  unfold DispatchFeasible minimumDispatch maximumDispatch stockShortfall routeDelivered
  rw [coversSchedule_iff source hs, coversSchedule_iff afterArrival hd,
    div_le_iff₀ hr, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨hx,hcap,hs',hpre,hd'⟩
    exact ⟨hpre, ⟨mul_nonneg hx hr.le, by linarith⟩, hcap, by linarith⟩
  · rintro ⟨hpre,⟨hx,hd'⟩,hcap,hs'⟩
    exact ⟨(mul_nonneg_iff_of_pos_right hr).mp hx,hcap,by linarith,hpre,by linarith⟩

/-- Some dispatch is feasible exactly when the pre-arrival deadline is
already covered and the required shipment fits both independent upper caps. -/
theorem exists_dispatch_iff (source beforeArrival afterArrival : List (ℝ × ℝ × ℝ))
    (sourceStock recipientStock capacity retention : ℝ)
    (hs : ∀ row ∈ source, 0 < row.1)
    (hd : ∀ row ∈ afterArrival, 0 < row.1) (hr : 0 < retention) :
    (∃ x, DispatchFeasible source beforeArrival afterArrival sourceStock recipientStock capacity retention x) ↔
      coversSchedule beforeArrival recipientStock ∧
      minimumDispatch afterArrival (finalStock beforeArrival recipientStock) retention ≤
        maximumDispatch source sourceStock capacity := by
  simp only [dispatch_iff source beforeArrival afterArrival sourceStock recipientStock capacity retention _ hs hd hr]
  exact ⟨fun ⟨_, hpre,hl,hu⟩ ↦ ⟨hpre,hl.trans hu⟩,
    fun ⟨hpre,h⟩ ↦ ⟨_,hpre,le_rfl,h⟩⟩

/-- The lower endpoint is attainable and is the least feasible loading. -/
theorem least_dispatch (source beforeArrival afterArrival : List (ℝ × ℝ × ℝ))
    (sourceStock recipientStock capacity retention : ℝ)
    (hs : ∀ row ∈ source, 0 < row.1)
    (hd : ∀ row ∈ afterArrival, 0 < row.1) (hr : 0 < retention)
    (h : ∃ x, DispatchFeasible source beforeArrival afterArrival sourceStock recipientStock capacity retention x) :
    IsLeast {x | DispatchFeasible source beforeArrival afterArrival sourceStock recipientStock capacity retention x}
      (minimumDispatch afterArrival (finalStock beforeArrival recipientStock) retention) := by
  obtain ⟨hpre,hh⟩ := (exists_dispatch_iff source beforeArrival afterArrival
    sourceStock recipientStock capacity retention hs hd hr).mp h
  exact ⟨(dispatch_iff source beforeArrival afterArrival sourceStock recipientStock capacity retention
    _ hs hd hr).mpr ⟨hpre,le_rfl,hh⟩, fun x hx ↦
    ((dispatch_iff source beforeArrival afterArrival sourceStock recipientStock capacity retention
      x hs hd hr).mp hx).2.1⟩

/-- At complete transit loss, zero loading suffices if and only if both
local continuations can already be covered and the route cap is nonnegative. -/
theorem zero_retention_iff (source beforeArrival afterArrival : List (ℝ × ℝ × ℝ))
    (sourceStock recipientStock capacity : ℝ)
    (hs : ∀ row ∈ source, 0 < row.1) (hd : ∀ row ∈ afterArrival, 0 < row.1) :
    (∃ x, DispatchFeasible source beforeArrival afterArrival sourceStock recipientStock capacity 0 x) ↔
      coversSchedule beforeArrival recipientStock ∧
      openingReserve source ≤ sourceStock ∧ 0 ≤ capacity ∧
      openingReserve afterArrival ≤ finalStock beforeArrival recipientStock := by
  unfold DispatchFeasible routeDelivered
  simp only [mul_zero, add_zero, coversSchedule_iff source hs, coversSchedule_iff afterArrival hd]
  constructor
  · rintro ⟨x,hx,hcap,hsource,hpre,hd'⟩
    exact ⟨hpre,by linarith,hx.trans hcap,hd'⟩
  · rintro ⟨hpre,hsource,hcap,hd'⟩
    exact ⟨0,le_rfl,hcap,by simpa using hsource,hpre,hd'⟩

/-- A departure bill is paid before the late receipt. Each cash boundary
must be nonnegative, including cash available immediately before payment. -/
def DatedCashCover (opening bill lateReceipt bridge : ℝ) : Prop :=
  0 ≤ bridge ∧ 0 ≤ opening + bridge ∧
    0 ≤ periodCashAfter (opening + bridge) 0 bill 0 0 ∧
    0 ≤ periodCashAfter (periodCashAfter (opening + bridge) 0 bill 0 0) lateReceipt 0 0 0

/-- Least bridge finance for a nonnegative bill and a nonnegative later receipt. -/
theorem dated_cash_iff (opening bill lateReceipt bridge : ℝ)
    (hb : 0 ≤ bill) (hr : 0 ≤ lateReceipt) :
    DatedCashCover opening bill lateReceipt bridge ↔ max 0 (bill - opening) ≤ bridge := by
  unfold DatedCashCover periodCashAfter
  rw [max_le_iff]
  constructor
  · rintro ⟨hg,_,hpay,_⟩
    exact ⟨hg,by linarith⟩
  · rintro ⟨hg,hpay⟩
    exact ⟨hg,by linarith,by linarith,by linarith⟩

/-- The minimum feasible shipment also minimizes liquidity needed for
nonnegative affine freight paid before a later nonnegative receipt.
The route fee is charged for the specified dispatch contract even at zero
loading; this is not a fixed-charge route-opening optimization. -/
theorem funded_dispatch_iff (source beforeArrival afterArrival : List (ℝ × ℝ × ℝ))
    (sourceStock recipientStock capacity retention opening distance rate fixed lateReceipt bridge : ℝ)
    (hs : ∀ row ∈ source, 0 < row.1)
    (hd : ∀ row ∈ afterArrival, 0 < row.1) (hr : 0 < retention)
    (hkm : 0 ≤ distance) (hcost : 0 ≤ rate) (hf : 0 ≤ fixed) (hreceipt : 0 ≤ lateReceipt) :
    (∃ x, DispatchFeasible source beforeArrival afterArrival sourceStock recipientStock capacity retention x ∧
      DatedCashCover opening (routeCost x distance rate fixed) lateReceipt bridge) ↔
      coversSchedule beforeArrival recipientStock ∧
      minimumDispatch afterArrival (finalStock beforeArrival recipientStock) retention ≤
        maximumDispatch source sourceStock capacity ∧
      max 0 (routeCost (minimumDispatch afterArrival (finalStock beforeArrival recipientStock) retention)
        distance rate fixed - opening) ≤ bridge := by
  let L := minimumDispatch afterArrival (finalStock beforeArrival recipientStock) retention
  have hL : 0 ≤ L := div_nonneg (le_max_left 0 _) hr.le
  have hbill (x : ℝ) (hx : 0 ≤ x) : 0 ≤ routeCost x distance rate fixed :=
    add_nonneg hf (mul_nonneg (mul_nonneg hx hkm) hcost)
  have hmono (x : ℝ) (hx : L ≤ x) :
      routeCost L distance rate fixed ≤ routeCost x distance rate fixed :=
    by simpa [routeCost, add_comm] using
      add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx hkm) hcost) fixed
  constructor
  · rintro ⟨x,hx,hcash⟩
    have hx0 := hx.1
    obtain ⟨hpre,hl,hu⟩ := (dispatch_iff source beforeArrival afterArrival sourceStock recipientStock
      capacity retention x hs hd hr).mp hx
    have hh := (dated_cash_iff opening (routeCost x distance rate fixed) lateReceipt bridge
      (hbill x hx0) hreceipt).mp hcash
    exact ⟨hpre,hl.trans hu,(max_le_max le_rfl (sub_le_sub_right (hmono x hl) opening)).trans hh⟩
  · rintro ⟨hpre,hcap,hcash⟩
    refine ⟨L,(dispatch_iff source beforeArrival afterArrival sourceStock recipientStock
      capacity retention L hs hd hr).mpr ⟨hpre,le_rfl,hcap⟩,?_⟩
    exact (dated_cash_iff opening (routeCost L distance rate fixed) lateReceipt bridge
      (hbill L hL) hreceipt).mpr hcash

end AgriLib.Logistics
end
