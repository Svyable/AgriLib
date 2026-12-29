-- SPDX-License-Identifier: 0BSD
module
public import AgriLib.ReportDual
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Sharp examples for both budget comparisons -/
public section
namespace AgriLibTest
open AgriLib.Risk Finset

/-- With two identical reports and budget 1+q, every ratio in [1,2)
occurs. The largest single gain is one, and the additive gap is q. -/
theorem gap_family (q : ℝ) (h : 0 ≤ q) (lt : q < 1) :
    let f := fun _ : Bool => (1 : ℝ)
    let K := 1 + q
    budgetValue f f [true,false] K = 1 ∧ supportsBudget f f K 1 ∧
    priceBound f f univ K 1 = 1 + q := by
  intro f K
  have ge : 1 ≤ K := by unfold K; linarith
  have small : ¬ 1 ≤ K - 1 := by unfold K; linarith
  have eq : priceBound f f univ K 1 = 1 + q := by simp [priceBound, f, K]
  refine ⟨by norm_num [budgetValue, f, ge, small], ⟨zero_le_one, ?_⟩, eq⟩
  intro r hr
  rw [eq]
  let z := fun b : Bool => if b then (1 : ℝ) else q
  have total : ∑ i, z i * f i = 1 + q := by simp [Fintype.sum_bool,z,f]
  exact total.ge.trans (fractional_upper f f K z
    (fun i => by cases i <;> simp [z,h,lt.le]) total.le r hr)

/-- With unaffordable labels, any prescribed nonnegative gap is possible
at zero hard value. -/
theorem no_factor (M : ℝ) (hm : 0 ≤ M) :
    let v := fun _ : Bool => 2*M
    let c := fun _ : Bool => (2 : ℝ)
    budgetValue v c [true,false] 1 = 0 ∧ supportsBudget v c 1 M ∧
    priceBound v c univ 1 M = M := by
  intro v c
  have eq : priceBound v c univ 1 M = M := by simp [priceBound,v,c,mul_comm M 2]
  refine ⟨by norm_num [budgetValue,c], ⟨hm, ?_⟩, eq⟩
  intro r hr
  rw [eq]
  let z := fun _ : Bool => (1/4 : ℝ)
  have total : ∑ i, z i * v i = M := by rw [Fintype.sum_bool]; unfold z v; ring
  exact total.ge.trans (fractional_upper v c 1 z (by intro i; norm_num [z])
    (by norm_num [Fintype.sum_bool,z,c]) r hr)

end AgriLibTest
