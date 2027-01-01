-- SPDX-License-Identifier: 0BSD
module
public import AgriLib.ReportDual
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Reallocating expected reporting budgets across districts -/
public section
namespace AgriLib.Risk
open Finset

variable {D B : Type*} [Fintype D] [Fintype B]
  (v c : D → B → ℝ) (K L p q : D → ℝ)

/-- For any alternative allocation L, the gain is bounded by the old
shadow prices times transfers. Allows distinct prices and slack budgets. -/
theorem transfer_bound
    (hp : ∀ i, supportsBudget (v i) (c i) (K i) (p i))
    (hq : ∀ i, supportsBudget (v i) (c i) (L i) (q i)) :
    ∑ i, priceBound (v i) (c i) univ (L i) (q i) ≤
      (∑ i, priceBound (v i) (c i) univ (K i) (p i)) + ∑ i, p i * (L i - K i) := by
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ =>
    shadow_support (v i) (c i) (K i) (p i) (L i) (q i) (hp i) (hq i)

/-- A common supporting price certifies global optimality without solving a
joint allocation problem. The comparison includes plans that leave funds unused. -/
theorem common_price_optimal (r : ℝ) (hr : 0 ≤ r)
    (hp : ∀ i, supportsBudget (v i) (c i) (K i) r)
    (hq : ∀ i, supportsBudget (v i) (c i) (L i) (q i))
    (budget : ∑ i, L i ≤ ∑ i, K i) :
    ∑ i, priceBound (v i) (c i) univ (L i) (q i) ≤
      ∑ i, priceBound (v i) (c i) univ (K i) r := by
  have h := transfer_bound v c K L (fun _ => r) q hp hq
  simp only [← mul_sum, sum_sub_distrib] at h
  exact h.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hr
    (sub_nonpos.mpr budget)))

end AgriLib.Risk
