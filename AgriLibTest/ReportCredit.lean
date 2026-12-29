-- SPDX-License-Identifier: 0BSD
module
public import AgriLib.ReportCredit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # A credit line can require switching between incomparable purchases -/
@[expose] public noncomputable section
namespace AgriLibTest
open AgriLib.Risk

def feeAB (x : Bool × Bool) : ℝ :=
  (if x.1 then 4 else 0) + (if x.2 then 6 else 0)

def gainAB (x : Bool × Bool) : ℝ :=
  (if x.1 then 3 else 0) + (if x.2 then 4 else 0)

/-- No credit, one extra unit and enough to buy both. -/
theorem credit_steps :
    clears feeAB gainAB 5 0 3 ∧ clears feeAB gainAB 5 1 (7/2) ∧
    clears feeAB gainAB 5 5 (11/3) := by
  refine ⟨⟨⟨(true,false),(true,false),?_,?_,0,?_,?_,?_,?_⟩,0,?_,?_⟩,
    ⟨⟨(true,false),(false,true),?_,?_,1/2,?_,?_,?_,?_⟩,1/2,?_,?_⟩,
    ⟨⟨(true,false),(true,true),?_,?_,1/6,?_,?_,?_,?_⟩,2/3,?_,?_⟩⟩
  all_goals first | rintro ⟨_|_,_|_⟩ | skip
  all_goals norm_num [feeAB,gainAB,blend]

/-- Orientation aside, the two plans must swap A for B. -/
theorem must_switch (a b : Bool × Bool) (h : finances feeAB gainAB 5 1 (7/2) a b) :
    (a = (true,false) ∧ b = (false,true)) ∨ (a = (false,true) ∧ b = (true,false)) := by
  obtain ⟨ca,cb,q,hq,h1,cost,val⟩ := h
  rcases a with ⟨_|_,_|_⟩ <;> rcases b with ⟨_|_,_|_⟩ <;>
    norm_num [feeAB,gainAB,blend] at * <;> linarith

end AgriLibTest
