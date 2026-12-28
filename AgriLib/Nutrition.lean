/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Released under the Zero-Clause BSD license as described in LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-!
# Finite nutrition and usable food supplies

Under nonnegative nutrient yields, divisible foods, independent upper stock bounds, and
minimum-only nutrient requirements, an adequate basket exists exactly when the entire usable
stock is adequate. A positive shortage is a physical certificate, not a price estimate.
An upper bound on nutrient yield per unit of procurement expense gives a lower bound on the
expense required to repair that shortage. These are illustrative model results, not dietary
advice. Shared meals, nutrient maxima, and storage losses need additional constraints.
-/

@[expose] public section

namespace AgriLib.Nutrition

open Matrix
open scoped BigOperators

variable {N F : Type*} [Fintype F]

/-- A nonnegative basket fits local stocks and supplies all minimum nutrient requirements. -/
def Adequate (A : Matrix N F ℝ) (r : N → ℝ) (u x : F → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ u i) ∧ ∀ j, r j ≤ (A *ᵥ x) j

/-- Remaining physical deficit in one nutrient if all usable stock is consumed. -/
noncomputable def shortage (A : Matrix N F ℝ) (r : N → ℝ) (u : F → ℝ) (j : N) : ℝ :=
  max 0 (r j - (A *ᵥ u) j)

/-- With nonnegative nutrient yields, more of any food cannot lower nutrient availability. -/
theorem supply_mono (A : Matrix N F ℝ) (ha : ∀ j i, 0 ≤ A j i)
    {x y : F → ℝ} (h : ∀ i, x i ≤ y i) (j : N) :
    (A *ᵥ x) j ≤ (A *ᵥ y) j := by
  change ∑ i, A j i * x i ≤ ∑ i, A j i * y i
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (ha j i))

/-- An adequate basket exists iff consuming all usable stocks covers each minimum. -/
theorem feasible_iff_fullStock (A : Matrix N F ℝ) (r : N → ℝ) (u : F → ℝ)
    (ha : ∀ j i, 0 ≤ A j i) (hu : ∀ i, 0 ≤ u i) :
    (∃ x, Adequate A r u x) ↔ ∀ j, r j ≤ (A *ᵥ u) j := by
  constructor
  · rintro ⟨x, hx, hn⟩ j
    exact (hn j).trans (supply_mono A ha (fun i => (hx i).2) j)
  · intro hn
    exact ⟨u, fun i => ⟨hu i, le_rfl⟩, hn⟩

/-- A strictly positive shortage certifies that no adequate basket exists. -/
theorem infeasible_iff_shortage (A : Matrix N F ℝ) (r : N → ℝ) (u : F → ℝ)
    (ha : ∀ j i, 0 ≤ A j i) (hu : ∀ i, 0 ≤ u i) :
    (¬ ∃ x, Adequate A r u x) ↔ ∃ j, 0 < shortage A r u j := by
  classical
  rw [feasible_iff_fullStock A r u ha hu, not_forall]
  simp only [not_le, shortage, lt_max_iff, lt_self_iff_false, false_or, sub_pos]

/-- Every feasible supply repair must cover each original nutrient shortage. -/
theorem shortage_le_added (A : Matrix N F ℝ) (r : N → ℝ) (u z x : F → ℝ)
    (ha : ∀ j i, 0 ≤ A j i) (hz : ∀ i, 0 ≤ z i)
    (hr : Adequate A r (u + z) x) (j : N) :
    shortage A r u j ≤ (A *ᵥ z) j := by
  have h := (hr.2 j).trans (supply_mono A ha (fun i => (hr.1 i).2) j)
  have hadd : (A *ᵥ (u + z)) j = (A *ᵥ u) j + (A *ᵥ z) j := by
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [hadd] at h
  unfold shortage
  apply max_le
  · change 0 ≤ ∑ i, A j i * z i
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (ha j i) (hz i))
  · linarith

/-- A nutrient yield-per-cost ceiling supplies a lower bound on any repair budget.
The bound works for arbitrary nonnegative added stocks; it does not assert a cheapest plan. -/
theorem repair_cost_certificate (A : Matrix N F ℝ) (r : N → ℝ) (u z x c : F → ℝ)
    (ha : ∀ j i, 0 ≤ A j i) (hz : ∀ i, 0 ≤ z i)
    (hr : Adequate A r (u + z) x) (j : N) (rho : ℝ)
    (hYield : ∀ i, A j i ≤ rho * c i) :
    shortage A r u j ≤ rho * ∑ i, c i * z i := by
  refine (shortage_le_added A r u z x ha hz hr j).trans ?_
  change ∑ i, A j i * z i ≤ rho * ∑ i, c i * z i
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    A j i * z i ≤ (rho * c i) * z i := mul_le_mul_of_nonneg_right (hYield i) (hz i)
    _ = rho * (c i * z i) := mul_assoc _ _ _

end AgriLib.Nutrition
