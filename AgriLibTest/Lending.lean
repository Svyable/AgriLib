-- SPDX-License-Identifier: 0BSD
module
public import AgriLib.Lending
public import AgriLibTest.ReportCredit
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A positive-surplus customer cannot buy priority by raising the fee -/
@[expose] public noncomputable section
namespace AgriLibTest
open AgriLib.Lending AgriLib.Risk Finset

def applicants (_ : Bool) : ℝ := 1/2
def willingness (a : Bool) : ℝ := if a then 1/2 else 3/10
def bankCost (a : Bool) : ℝ := if a then 11/20 else 1/20

/-- A and B cost 4 and 6. Only B needs the one-unit facility.
High-risk applicants have zero repayment cash and value B more. -/
def afterDraw (a : Bool) (z : Bool × Bool) : ℝ :=
  (if z.1 then 3 else 0) + (if z.2 then (if a then 23/5 else 19/5) else 0) -
    drawCharge 5 (1/5) (2/5) (if a then 0 else 2) (feeAB z)

/-- The participation and bank inputs follow from a half-and-half
optimum. Origination costs 0.05, funding offsets interest, servicing
costs one per default. Without the facility A attains three. -/
theorem applicant_inputs (a : Bool) :
    clears feeAB (afterDraw a) 5 0 3 ∧
    clears feeAB (afterDraw a) 5 1 (3 + willingness a) ∧
    bankCost a = 1/20 + (1/2) * (if (if a then (0 : ℝ) else 2) < (1+1/5)*1 then 1 else 0) := by
  refine ⟨⟨⟨(true,false),(true,false),?_,?_,0,?_,?_,?_,?_⟩,0,?_,?_⟩,
    ⟨⟨(true,false),(false,true),?_,?_,1/2,?_,?_,?_,?_⟩,willingness a,?_,?_⟩,?_⟩
  all_goals try rintro ⟨_|_,_|_⟩
  all_goals cases a <;> norm_num [afterDraw,drawCharge,willingness,bankCost,feeAB,blend,max_def]

theorem pooled_fee : clearingFee applicants willingness bankCost (3/10) := by
  refine ⟨by norm_num,?_,?_,?_⟩
  · simp only [demand,pool,sum_filter]; norm_num [applicants,willingness]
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
    simp only [demand,pool,sum_filter]; norm_num [applicants,willingness]
  have half := random_priority applicants willingness bankCost pooled_fee
    (Q := 1/2) (by norm_num) (by rw [mass]; norm_num)
  refine ⟨by norm_num [willingness],?_,?_⟩
  · apply (rationing_iff applicants willingness bankCost
      (by intro a; norm_num [applicants]) (1/2)).mpr
    intro a
    simp only [demand,profit,pool,sum_filter]
    cases a <;> norm_num [applicants,willingness,bankCost]
  · simpa only [mass,div_one] using half.2.2.2.1

/-- Reversing risk order breaks existence. At zero both enter and
lose money together. At every positive fee up to one only the free
type remains, producing strict profit but no least viable fee. -/
theorem reversed_selection :
    let v := fun a : Bool => if a then (1 : ℝ) else 0
    let c := fun a : Bool => if a then (0 : ℝ) else 1
    0 < profit applicants v c 1 ∧ ¬ ∃ p, clearingFee applicants v c p := by
  intro v c
  constructor
  · norm_num [profit,pool,sum_filter,applicants,v,c]
  rintro ⟨p,hp,hd,hz,_⟩
  by_cases z : p = 0
  · subst p
    norm_num [profit,pool,sum_filter,applicants,v,c] at hz
  have pos := lt_of_le_of_ne hp (Ne.symm z)
  by_cases one : p ≤ 1
  · have pay : profit applicants v c p = (1/2)*p := by
      norm_num [profit,pool,sum_filter,applicants,v,c,one,not_le.mpr pos]
    linarith
  · simp only [demand,pool,sum_filter] at hd
    norm_num [applicants,v,one,not_le.mpr pos] at hd

/-- With lower servicing losses, monopoly pricing switches at capacity
7/8. The fee 0.30 pools, while 0.50 attracts the high type alone. -/
theorem capacity_switch (Q : ℝ) (lo : 1/2 ≤ Q) (hi : Q ≤ 1) :
    let c := fun a : Bool => if a then (3 : ℝ)/20 else 1/20
    let earns := fun p => service Q (demand applicants willingness p) *
      profit applicants willingness c p
    earns (3/10) = Q/5 ∧ earns (1/2) = 7/40 ∧
    (earns (1/2) ≤ earns (3/10) ↔ 7/8 ≤ Q) ∧
    ∀ p z : ℝ, 0 ≤ p → 0 ≤ z → z ≤ 1 → z * demand applicants willingness p ≤ Q →
      z * profit applicants willingness c p ≤ max (Q/5) (7/40) := by
  intro c earns
  have low : earns (3/10) = Q/5 := by
    have s : service Q 1 = Q := by
      unfold service
      split
      · exact le_antisymm (by assumption) hi
      · exact div_one _
    have d : demand applicants willingness (3/10) = 1 := by
      simp only [demand,pool,sum_filter]
      norm_num [applicants,willingness]
    unfold earns
    rw [d,s]
    norm_num [profit,pool,sum_filter,applicants,willingness,c]
    ring
  have high : earns (1/2) = 7/40 := by
    have d : demand applicants willingness (1/2) = 1/2 := by
      simp only [demand,pool,sum_filter]
      norm_num [applicants,willingness]
    unfold earns
    rw [d]
    norm_num [service,lo,profit,pool,sum_filter,applicants,willingness,c]
  refine ⟨low,high,by rw [low,high]; constructor <;> intro <;> linarith,?_⟩
  obtain ⟨U,_,pick,top⟩ := optimal_offer applicants (fun _ : Unit => willingness)
    (fun _ => c) Q (by intro a; norm_num [applicants]) (by linarith)
  intro p z hp hz one cap
  apply (top () p z hp hz one cap).trans
  rcases pick with e | ⟨_,a,_,e⟩
  · rw [e]
    exact le_trans (by norm_num : (0 : ℝ) ≤ 7/40) (le_max_right _ _)
  · change U = earns (willingness a) at e
    rw [e]
    cases a
    · exact low.le.trans (le_max_left _ _)
    · exact high.le.trans (le_max_right _ _)

end AgriLibTest
