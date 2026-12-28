/-
Copyright (c) 2026 Sven Hardy Benson.
SPDX-License-Identifier: 0BSD
See LIBLICENSE.md for the project covenant.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic

/-!
# Cooperatives and affordability

Shared service capacity, household liquidity and contributions. Primitives concern financial feasibility and accounting, not fairness, legal obligations or incentive compatibility.

The definitions are deliberately explicit about quantities and supplied parameters.
A division by zero is totalized by Lean; economically meaningful ratio results need
positive denominators. No empirical calibration or clinical recommendation is asserted.
-/

@[expose] public section

namespace AgriLib.Cooperative

open scoped BigOperators


/-- Nonnegative cash shortfall relative to a supplied adequate basket cost, without asserting
    physical feasibility. -/
noncomputable def householdGap (basketCost spendableCash : ℝ) : ℝ :=
  max 0 (basketCost - spendableCash)

/-- Grant amount applied to a supplied household affordability deficit, excluding excess funding.
    -/
noncomputable def effectiveGrant (grant householdGapAmount : ℝ) : ℝ :=
  min (max 0 grant) (max 0 householdGapAmount)

/-- Maximum nonnegative cooperative contribution from cash after retaining essential reserves. -/
noncomputable def contributionCapacity (liquidCash essentialReserve : ℝ) : ℝ :=
  max 0 (liquidCash - essentialReserve)

/-- Total maximum internal cooperative pool consistent with each member's reserve convention. -/
noncomputable def cooperativePool {H : Type*} [Fintype H] (memberCash memberReserve : H → ℝ) : ℝ
    :=
  ∑ h, contributionCapacity (memberCash h) (memberReserve h)

/-- Net cost of shared equipment over one accounting horizon, including an estimated salvage
    credit. -/
noncomputable def sharedEquipmentBill (purchase maint insurance salvageExpected : ℝ) : ℝ :=
  purchase + maint + insurance - salvageExpected

/-- Cost share proportional to a nonnegative allocation weight vector with positive total weight.
    -/
noncomputable def proportionalCostShare {H : Type*} [Fintype H] (bill : ℝ) (weight : H → ℝ)
    (member : H) : ℝ :=
  bill * weight member / (∑ h, weight h)

/-- Unpaid part of a scheduled contribution, ignoring overpayment. -/
noncomputable def memberArrears (scheduledContribution actualPaid : ℝ) : ℝ :=
  max 0 (scheduledContribution - actualPaid)

/-- Minimum outside funding required to meet the specified bill given independent internal
    contribution caps. -/
noncomputable def externalFundingGap {H : Type*} [Fintype H] (bill : ℝ) (memberCash memberReserve
    : H → ℝ) : ℝ :=
  max 0 (bill - cooperativePool memberCash memberReserve)

/-- Requested-service-weighted delivered fraction, capped per member to avoid hiding unmet needs.
    -/
noncomputable def cooperativeServiceCoverage {H : Type*} [Fintype H] (requested delivered : H →
    ℝ) : ℝ :=
  (∑ h, min (requested h) (delivered h)) / (∑ h, requested h)

/-- Cash margin for buying a supplied adequate basket after cooperative contribution and grant.
    -/
noncomputable def postContributionAffordability (cash contribution grant adequateBasketCost : ℝ)
    : ℝ :=
  cash - contribution + grant - adequateBasketCost

end AgriLib.Cooperative
