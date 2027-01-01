-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.Logistics.LossyRouteInventory
import Mathlib.Tactic.Linarith

/-!
# MOL-A004: dated freight, inventory obligations, and full-horizon liquidity

Extends the existing two-date `funded_dispatch_iff`, not a second proof of it.
A fixed departure contract introduces one freight debit into an arbitrary
finite calendar of *other*, already specified net cash receipts and costs.
The physical shipment, pre-arrival deadline, local reserves and loading
capacity remain the native dispatch model. Sales and other receipts in the
baseline must not depend on which feasible shipment is selected. No borrowing
interest, uncertainty about future sales, or real-world lending claim.
-/

@[expose] public noncomputable section
namespace AgriLib.Logistics

open AgriLib.FarmFinance AgriLib.SeasonsStorage
open scoped BigOperators

/-- A single nonnegative opening injection preserves every dated cash
boundary, including the initial boundary and the full horizon. -/
def PrefixCashCover (opening : ℝ) (net : ℕ → ℝ) (horizon : ℕ) (bridge : ℝ) : Prop :=
  0 ≤ bridge ∧ ∀ t ≤ horizon, 0 ≤ cashBalancePrefix (opening + bridge) net t

/-- Native peak bridge is exactly the full prefix feasibility certificate. -/
theorem prefix_cash_iff (opening : ℝ) (net : ℕ → ℝ) (horizon : ℕ) (bridge : ℝ) :
    PrefixCashCover opening net horizon bridge ↔
      peakBridgeNeed opening net horizon ≤ bridge := by
  unfold PrefixCashCover peakBridgeNeed
  rw [Finset.sup'_le_iff]
  constructor
  · rintro ⟨hb, hc⟩ t ht
    have h := hc t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
    unfold cashBalancePrefix at h ⊢
    exact max_le hb (by linarith only [h])
  · intro h
    have hb : 0 ≤ bridge :=
      (le_max_left 0 (-(cashBalancePrefix opening net 0))).trans
        (h 0 (Finset.mem_range.mpr (Nat.zero_lt_succ horizon)))
    refine ⟨hb, fun t ht => ?_⟩
    have hh := (le_max_right 0 (-(cashBalancePrefix opening net t))).trans
      (h t (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ht)))
    unfold cashBalancePrefix at hh ⊢
    linarith only [hh]

theorem least_prefix_cash (opening : ℝ) (net : ℕ → ℝ) (horizon : ℕ) :
    IsLeast {bridge | PrefixCashCover opening net horizon bridge}
      (peakBridgeNeed opening net horizon) := by
  refine ⟨(prefix_cash_iff opening net horizon _).mpr le_rfl, ?_⟩
  intro b hb
  exact (prefix_cash_iff opening net horizon b).mp hb

/-- Increasing supplied net receipts at each date cannot make the opening
liquidity requirement larger. Only dates within the horizon matter. -/
theorem prefix_cash_antitone (opening : ℝ) (net better : ℕ → ℝ) (horizon : ℕ)
    (h : ∀ t < horizon, net t ≤ better t) :
    peakBridgeNeed opening better horizon ≤ peakBridgeNeed opening net horizon := by
  apply (prefix_cash_iff opening better horizon _).mp
  obtain ⟨hb, hc⟩ := (prefix_cash_iff opening net horizon _).mpr le_rfl
  refine ⟨hb, fun t ht => ?_⟩
  have hs : (∑ i ∈ Finset.range t, net i) ≤ ∑ i ∈ Finset.range t, better i :=
    Finset.sum_le_sum fun i hi => h i ((Finset.mem_range.mp hi).trans_le ht)
  have hh := hc t ht
  unfold cashBalancePrefix at hh ⊢
  linarith only [hh, hs]

/-- The selected dispatch contract is charged at the supplied date, even
when its loading is zero and the contract has a fixed fee. -/
def freightNet (net : ℕ → ℝ) (departure : ℕ) (x distance rate fixed : ℝ) (t : ℕ) : ℝ :=
  net t - if t = departure then routeCost x distance rate fixed else 0

/-- For nonnegative distance and rate, a larger load can only increase
the required opening bridge, irrespective of the other cash receipts. -/
theorem freight_bridge_mono (opening : ℝ) (net : ℕ → ℝ) (horizon departure : ℕ)
    (distance rate fixed x y : ℝ) (hd : 0 ≤ distance) (hr : 0 ≤ rate) (hxy : x ≤ y) :
    peakBridgeNeed opening (freightNet net departure x distance rate fixed) horizon ≤
      peakBridgeNeed opening (freightNet net departure y distance rate fixed) horizon := by
  apply prefix_cash_antitone
  intro t _
  have hb : routeCost x distance rate fixed ≤ routeCost y distance rate fixed := by
    unfold routeCost
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxy hd) hr]
  by_cases ht : t = departure
  · simp only [freightNet, ht, ite_true]
    exact sub_le_sub_left hb _
  · simp only [freightNet, ht, ite_false, sub_zero, le_refl]

/-- A finite funded-route calendar retains all three physical bounds.
A budget does not erase a missed pre-arrival deadline. -/
def PrefixFundedDispatch (source beforeArrival afterArrival : List (ℝ × ℝ × ℝ))
    (sourceStock recipientStock capacity retention opening : ℝ)
    (net : ℕ → ℝ) (horizon departure : ℕ)
    (distance rate fixed bridge : ℝ) : Prop :=
  ∃ x, DispatchFeasible source beforeArrival afterArrival
      sourceStock recipientStock capacity retention x ∧
    PrefixCashCover opening (freightNet net departure x distance rate fixed) horizon bridge

/-- Exact feasibility of a physical dispatch plus all dated cash obligations.
The least physical loading minimizes the full-horizon cash bridge. -/
theorem prefix_funded_dispatch_iff
    (source beforeArrival afterArrival : List (ℝ × ℝ × ℝ))
    (sourceStock recipientStock capacity retention opening : ℝ)
    (net : ℕ → ℝ) (horizon departure : ℕ)
    (distance rate fixed bridge : ℝ)
    (hs : ∀ row ∈ source, 0 < row.1) (hd : ∀ row ∈ afterArrival, 0 < row.1)
    (hr : 0 < retention) (hkm : 0 ≤ distance) (hcost : 0 ≤ rate) :
    PrefixFundedDispatch source beforeArrival afterArrival sourceStock recipientStock
      capacity retention opening net horizon departure distance rate fixed bridge ↔
      let L := minimumDispatch afterArrival (finalStock beforeArrival recipientStock) retention
      coversSchedule beforeArrival recipientStock ∧
      L ≤ maximumDispatch source sourceStock capacity ∧
      peakBridgeNeed opening (freightNet net departure L distance rate fixed) horizon ≤ bridge := by
  let L := minimumDispatch afterArrival (finalStock beforeArrival recipientStock) retention
  change PrefixFundedDispatch source beforeArrival afterArrival sourceStock recipientStock
      capacity retention opening net horizon departure distance rate fixed bridge ↔
    coversSchedule beforeArrival recipientStock ∧
      L ≤ maximumDispatch source sourceStock capacity ∧
      peakBridgeNeed opening (freightNet net departure L distance rate fixed) horizon ≤ bridge
  constructor
  · rintro ⟨x, hx, hc⟩
    obtain ⟨hpre, hl, hu⟩ := (dispatch_iff source beforeArrival afterArrival sourceStock
      recipientStock capacity retention x hs hd hr).mp hx
    exact ⟨hpre, hl.trans hu,
      (freight_bridge_mono opening net horizon departure distance rate fixed L x hkm hcost hl).trans
        ((prefix_cash_iff opening _ horizon bridge).mp hc)⟩
  · rintro ⟨hpre, hl, hc⟩
    exact ⟨L, (dispatch_iff source beforeArrival afterArrival sourceStock recipientStock
        capacity retention L hs hd hr).mpr ⟨hpre, le_rfl, hl⟩,
      (prefix_cash_iff opening _ horizon bridge).mpr hc⟩

/-- When physical dispatch is possible, the exact bridge is attained by a
least feasible shipment, not just a lower bound. -/
theorem least_prefix_funded_dispatch
    (source beforeArrival afterArrival : List (ℝ × ℝ × ℝ))
    (sourceStock recipientStock capacity retention opening : ℝ)
    (net : ℕ → ℝ) (horizon departure : ℕ) (distance rate fixed : ℝ)
    (hs : ∀ row ∈ source, 0 < row.1) (hd : ∀ row ∈ afterArrival, 0 < row.1)
    (hr : 0 < retention) (hkm : 0 ≤ distance) (hcost : 0 ≤ rate)
    (hphys : ∃ x, DispatchFeasible source beforeArrival afterArrival
      sourceStock recipientStock capacity retention x) :
    let L := minimumDispatch afterArrival (finalStock beforeArrival recipientStock) retention
    IsLeast {bridge | PrefixFundedDispatch source beforeArrival afterArrival sourceStock
      recipientStock capacity retention opening net horizon departure distance rate fixed bridge}
        (peakBridgeNeed opening (freightNet net departure L distance rate fixed) horizon) := by
  intro L
  obtain ⟨hpre, hl⟩ := (exists_dispatch_iff source beforeArrival afterArrival sourceStock
    recipientStock capacity retention hs hd hr).mp hphys
  refine ⟨?_, ?_⟩
  · exact (prefix_funded_dispatch_iff source beforeArrival afterArrival sourceStock recipientStock
      capacity retention opening net horizon departure distance rate fixed _
      hs hd hr hkm hcost).mpr ⟨hpre, hl, le_rfl⟩
  · intro bridge hb
    exact ((prefix_funded_dispatch_iff source beforeArrival afterArrival sourceStock recipientStock
      capacity retention opening net horizon departure distance rate fixed _
      hs hd hr hkm hcost).mp hb).2.2

end AgriLib.Logistics
