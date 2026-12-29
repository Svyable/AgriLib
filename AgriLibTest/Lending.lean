-- SPDX-License-Identifier: 0BSD
module
public import AgriLib.Lending
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # A positive-surplus customer cannot buy priority by raising the fee -/
@[expose] public noncomputable section
namespace AgriLibTest
open AgriLib.Lending Finset

def applicants (_ : Bool) : ℝ := 1/2
def willingness (a : Bool) : ℝ := if a then 1/2 else 3/10
def bankCost (a : Bool) : ℝ := if a then 11/20 else 1/20

theorem pooled_fee : clearingFee applicants willingness bankCost (3/10) := by
  refine ⟨by norm_num,?_,?_,?_⟩
  · norm_num [demand,pool,sum_filter,applicants,willingness]
  · norm_num [profit,pool,sum_filter,applicants,willingness,bankCost]
  intro u _ hu
  have lt : u ≤ 1/2 := by linarith
  norm_num [profit,pool,sum_filter,applicants,willingness,bankCost,lt,hu.le]
  linarith

/-- The high type strictly wants the loan. Every higher price with
positive participation loses money, even though the two types break even
together. A half-capacity lender serves just half of each type. -/
theorem adverse_rationing :
    3/10 < willingness true ∧
    (∀ p : ℝ, 0 ≤ p → 0 < demand applicants willingness p →
      demand applicants willingness p ≤ 1/2 → profit applicants willingness bankCost p < 0) ∧
    profit (fun a => (1/2) * applicants a) willingness bankCost (3/10) = 0 := by
  have mass : demand applicants willingness (3/10) = 1 := by
    norm_num [demand,pool,sum_filter,applicants,willingness]
  have half := random_priority applicants willingness bankCost pooled_fee
    (Q := 1/2) (by norm_num) (by rw [mass]; norm_num)
  refine ⟨by norm_num [willingness],?_,?_⟩
  · apply (rationing_iff applicants willingness bankCost
      (by intro a; norm_num [applicants]) (1/2)).mpr
    intro a
    cases a <;> norm_num [demand,profit,pool,sum_filter,applicants,willingness,bankCost]
  · simpa only [mass,div_one] using half.2.2.2.1

end AgriLibTest
