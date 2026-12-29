-- SPDX-License-Identifier: 0BSD
module
public import AgriLib.CreditLine
public import AgriLibTest.ReportCredit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # The optimal line can lie strictly between zero and the full line -/
@[expose] public noncomputable section
namespace AgriLibTest
open AgriLib.Risk

/-- Two equally likely cash balances, zero and two. -/
def netAB (a : Bool × Bool) : ℝ :=
  gainAB a - (drawCharge 5 (1/5) (2/5) 0 (feeAB a) +
    drawCharge 5 (1/5) (2/5) 2 (feeAB a)) / 2

theorem financed_steps :
    clears feeAB netAB 5 0 3 ∧ clears feeAB netAB 5 1 (33/10) ∧
    clears feeAB netAB 5 5 (103/30) := by
  refine ⟨⟨⟨(true,false),(true,false),?_,?_,0,?_,?_,?_,?_⟩,0,?_,?_⟩,
    ⟨⟨(true,false),(false,true),?_,?_,1/2,?_,?_,?_,?_⟩,3/10,?_,?_⟩,
    ⟨⟨(true,false),(true,true),?_,?_,1/6,?_,?_,?_,?_⟩,13/30,?_,?_⟩⟩
  all_goals try rintro ⟨_|_,_|_⟩
  all_goals norm_num [netAB,feeAB,gainAB,blend,drawCharge,max_def]

/-- Both endpoints are included. The ceiling is five and the search
quantifies over all real lines, including fractional lines. -/
theorem interior_rate (r : ℝ) (hr : 0 ≤ r) :
    bestLine feeAB netAB 5 5 (fun u => r*u) 1 (33/10) ↔
      1/30 ≤ r ∧ r ≤ 3/10 := by
  obtain ⟨zero,one,five⟩ := financed_steps
  constructor
  · intro h
    have a := h.2.2.2 0 3 le_rfl (by norm_num) zero
    have b := h.2.2.2 5 (103/30) (by norm_num) le_rfl five
    constructor <;> linarith
  · rintro ⟨lo,hi⟩
    have seed : ∃ a, feeAB a ≤ 5 := ⟨(false,false),by norm_num [feeAB]⟩
    apply (bestLine_iff feeAB netAB 5 5 seed
      (tariff := fun u => r*u) (fun _ _ h => mul_le_mul_of_nonneg_left h hr)
      (by norm_num) (by norm_num) one).mpr
    intro M W hm _ point cw
    have casesM : M = 0 ∨ M = 1 ∨ M = 5 := by
      rcases point with e | ⟨⟨_|_,_|_⟩,e⟩ <;> norm_num [feeAB] at e <;> grind
    rcases casesM with rfl | rfl | rfl
    · have := (clears_iff feeAB netAB 5 0 zero).mpr cw.1
      linarith
    · have := (clears_iff feeAB netAB 5 1 one).mpr cw.1
      linarith
    · have := (clears_iff feeAB netAB 5 5 five).mpr cw.1
      linarith

end AgriLibTest
