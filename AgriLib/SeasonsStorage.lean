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
# Seasons and storage

Stock accounting over harvest, loss, withdrawals and time. Stock amounts and costs use common units; retention and usable fractions are assumed in [0,1] where needed.

The definitions are deliberately explicit about quantities and supplied parameters.
A division by zero is totalized by Lean; economically meaningful ratio results need
positive denominators. No empirical calibration or clinical recommendation is asserted.
-/

@[expose] public section

namespace AgriLib.SeasonsStorage

open scoped BigOperators


/-- Usable quantity retained after a storage period. -/
noncomputable def retainedStock (stock retention : ℝ) : ℝ :=
  stock * retention

/-- Physical stock lost under fractional retention. -/
noncomputable def storageLoss (stock retention : ℝ) : ℝ :=
  stock * (1 - retention)

/-- End-of-period usable stock after retention, fresh harvest and withdrawal. -/
noncomputable def stockAfterFlow (stock retention harvest withdrawals : ℝ) : ℝ :=
  retainedStock stock retention + harvest - withdrawals

/-- Unserved physical stock demand after consuming available supply. -/
noncomputable def stockShortfall (available demand : ℝ) : ℝ :=
  max 0 (demand - available)

/-- Usable quantity in excess of finite storage capacity. -/
noncomputable def storageCapacityExcess (stock capacity : ℝ) : ℝ :=
  max 0 (stock - capacity)

/-- Market-usable harvest after physical losses and a quality acceptance fraction. -/
noncomputable def usableHarvest (grossHarvest lossRate qualityPassRate : ℝ) : ℝ :=
  grossHarvest * (1 - lossRate) * qualityPassRate

/-- A linear inventory service bill containing fixed and volume-duration charges. -/
noncomputable def storageCost (quantity hours fixedFee hourlyUnitFee : ℝ) : ℝ :=
  fixedFee + quantity * hours * hourlyUnitFee

/-- Future sale value of retained inventory net of storage expense (before time discount). -/
noncomputable def carryOverValue (stock retention futurePrice storageBill : ℝ) : ℝ :=
  futurePrice * retainedStock stock retention - storageBill

/-- Demand-weighted fraction of seasonal requirements served, capped at each season's
    requirement. -/
noncomputable def seasonalCoverageRatio {T : Type*} [Fintype T] (served required : T → ℝ) : ℝ :=
  (∑ t, min (served t) (required t)) / (∑ t, required t)

/-- Present value of a finite sequence of period storage bills. -/
noncomputable def discountedStorageCost (bill : ℕ → ℝ) (discount : ℝ) (horizon : ℕ) : ℝ :=
  ∑ t ∈ Finset.range horizon, discount ^ t * bill t

end AgriLib.SeasonsStorage
