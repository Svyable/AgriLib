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
# Food logistics and market delivery

Volumes, distances, times and costs share consistent units. Route/treatment choices and multi-commodity network feasibility are future mathematical developments.

The definitions are deliberately explicit about quantities and supplied parameters.
A division by zero is totalized by Lean; economically meaningful ratio results need
positive denominators. No empirical calibration or clinical recommendation is asserted.
-/

@[expose] public section

namespace AgriLib.Logistics

open scoped BigOperators


/-- Usable delivery from dispatched quantity and route retention fraction. -/
noncomputable def routeDelivered (shipped retention : ℝ) : ℝ :=
  shipped * retention

/-- Transport charge with a fixed fee and mass-distance variable rate. -/
noncomputable def routeCost (shipped distance costPerMassDistance fixedFee : ℝ) : ℝ :=
  fixedFee + shipped * distance * costPerMassDistance

/-- Unused route capacity; negative signals overload. -/
noncomputable def routeCapacitySlack (capacity shipped : ℝ) : ℝ :=
  capacity - shipped

/-- Net stock at a logistics hub after route arrivals, departures and losses. -/
noncomputable def hubBalance {R : Type*} [Fintype R] (opening : ℝ) (inbound outbound : R → ℝ)
    (loss : ℝ) : ℝ :=
  opening + ∑ r, inbound r - ∑ r, outbound r - loss

/-- Total freight mass-distance work from route quantities and lengths. -/
noncomputable def shipmentMassDistance {R : Type*} [Fintype R] (shipped distance : R → ℝ) : ℝ :=
  ∑ r, shipped r * distance r

/-- A supplied linear time cost for delaying usable deliveries. -/
noncomputable def deliveryTimeCost (quantity travelHours valuePerUnitHour : ℝ) : ℝ :=
  quantity * travelHours * valuePerUnitHour

/-- Delivered stock after repeated route-period retention. -/
noncomputable def delayAdjustedDelivery (shipped survivalPerPeriod : ℝ) (periods : ℕ) : ℝ :=
  shipped * survivalPerPeriod ^ periods

/-- Divisible supplier procurement bill including per-unit freight only (fixed fees are
    separate). -/
noncomputable def procurementBill {S : Type*} [Fintype S] (amount unitPrice shippingFee : S → ℝ)
    : ℝ :=
  ∑ s, (unitPrice s + shippingFee s) * amount s

/-- Value at risk of physical transit loss under supplied scenario loss fractions (not
    statistical VaR). -/
noncomputable def inventoryTransitExposure {R : Type*} [Fintype R] (inTransit valuePerUnit
    lossFraction : R → ℝ) : ℝ :=
  ∑ r, inTransit r * valuePerUnit r * lossFraction r

/-- Integer vehicle count using ceiling division, with positive truck capacity. -/
noncomputable def minimumTruckCount (required capacity : ℕ) : ℕ :=
  (required + capacity - 1) / capacity

end AgriLib.Logistics
