/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
SPDX-License-Identifier: 0BSD
Released under the Zero-Clause BSD license as described in LICENSE.
Authors: Sven Hardy Benson
-/
module

public import AgriLib.Nutrition
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-! Exact two-food illustration: a one-unit shortfall costs at least four to repair. -/

@[expose] public section

namespace AgriLibTest.Nutrition

open Matrix AgriLib.Nutrition
open scoped BigOperators

noncomputable def A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
noncomputable def r : Fin 2 → ℝ := ![3, 2]
noncomputable def u : Fin 2 → ℝ := ![3, 1]
noncomputable def z : Fin 2 → ℝ := ![0, 1]
noncomputable def c : Fin 2 → ℝ := ![2, 4]

theorem nonneg_yield (j i : Fin 2) : 0 ≤ A j i := by
  fin_cases j <;> fin_cases i <;> norm_num [A]

theorem nonneg_stock (i : Fin 2) : 0 ≤ u i := by
  fin_cases i <;> norm_num [u]

theorem exact_shortage : shortage A r u 1 = 1 := by
  norm_num [shortage, A, r, u, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem impossible : ¬ ∃ x, Adequate A r u x :=
  (infeasible_iff_shortage A r u nonneg_yield nonneg_stock).mpr
    ⟨1, by rw [exact_shortage]; norm_num⟩

theorem repair (i : Fin 2) : 0 ≤ z i := by
  fin_cases i <;> norm_num [z]

theorem repaired : Adequate A r (u + z) (u + z) := by
  constructor
  · intro i
    exact ⟨add_nonneg (nonneg_stock i) (repair i), le_rfl⟩
  · intro j
    fin_cases j <;> norm_num [A, r, u, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply]

theorem yield_per_cost (i : Fin 2) : A 1 i ≤ (1/4 : ℝ) * c i := by
  fin_cases i <;> norm_num [A, c]

/-- Any nonnegative stock addition making the original requirements feasible costs at least 4. -/
theorem every_repair_cost (q x : Fin 2 → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hx : Adequate A r (u + q) x) : 4 ≤ ∑ i, c i * q i := by
  have h := repair_cost_certificate A r u q x c nonneg_yield hq hx 1 (1/4) yield_per_cost
  rw [exact_shortage] at h
  linarith

/-- The one-unit addition is adequate and reaches the lower bound exactly. -/
theorem sharp : Adequate A r (u + z) (u + z) ∧ (∑ i, c i * z i) = 4 := by
  refine ⟨repaired, ?_⟩
  norm_num [c, z, Fin.sum_univ_two]

end AgriLibTest.Nutrition
