-- SPDX-License-Identifier: 0BSD
module
public import AgriLib.Lending
public import FinancedReports
import Mathlib.Tactic.Linarith

/-! # Participation and risk pooling for a fixed reporting facility -/
@[expose] public noncomputable section
namespace AgriLib.Lending
open AgriLib.Risk MathEconLib.Probability Finset

variable {S B P : Type*} [Fintype S] [Fintype B] [DecidableEq B] [Fintype P]
  (prior : FinDist S) (x : S → ℝ) (t : ℝ) (r : S → B) (c : B → ℝ)
  (K i D : ℝ) (cash : S → ℝ) (L : ℝ)

/-- A fixed line at a flat fee. Free disposal allows using every smaller line. -/
theorem facility_value (hk : 0 ≤ K) (hl : 0 ≤ L) :
    ∃ V, bestLine (fun A : Finset B => A.sum c) (netReport prior x t r c K i D cash)
      K L (fun _ => 0) L V := by
  obtain ⟨V,h⟩ := clears_exists (fun A : Finset B => A.sum c)
    (netReport prior x t r c K i D cash) K L hl ⟨∅,by simpa using hk⟩
  refine ⟨V,hl,le_rfl,h,?_⟩
  intro M W _ le cw
  exact sub_le_sub (liquidity_value _ _ K M le cw h).1 le_rfl

/-- The willingness cutoff is necessary for every finite scheme and
sufficient with two threshold plans. Outside is the no-facility payoff. -/
theorem participation {Y : Type*} [Fintype Y] [DecidableEq Y] {V : ℝ}
    (h : bestLine (fun A : Finset B => A.sum c) (netReport prior x t r c K i D cash)
      K L (fun _ => 0) L V) (outside fee : ℝ) :
    (fee ≤ V - outside ↔ ∃ (d : FinDist Bool) (menu : Bool → Finset B),
      (∀ a, (menu a).sum c ≤ K + L) ∧ d.expect (fun a => (menu a).sum c) ≤ K ∧
      outside ≤ d.expect (fun a => financedGain prior x t r c K i D cash (menu a)
        (flag x t r (menu a))) - fee) ∧
    ∀ (d : FinDist P) (menu : P → Finset B) (msg : P → S → Y),
      (∀ a ∈ d.support, Admissible r (menu a) (msg a)) →
      (∀ a ∈ d.support, (menu a).sum c ≤ K + L) →
      d.expect (fun a => (menu a).sum c) ≤ K →
      outside ≤ d.expect (fun a => financedGain prior x t r c K i D cash (menu a) (msg a)) -
        fee → fee ≤ V - outside := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro ok
    obtain ⟨d,m,cap,cost,eq⟩ := financed_attained prior x t r c K i D cash L _ h
    exact ⟨d,m,cap,cost,by linarith⟩
  · rintro ⟨d,m,cap,cost,ok⟩
    have hi := financed_upper prior x t r c K i D cash L _ h h.1 le_rfl d m
      (fun a => flag x t r (m a)) (fun a _ => flag_admissible x t r (m a))
      (fun a _ => cap a) cost
    linarith
  · intro d m msg legal cap cost ok
    have hi := financed_upper prior x t r c K i D cash L _ h h.1 le_rfl d m msg legal cap cost
    linarith

/-- Fixed origination cost, funding spread, and a servicing loss on
strict shortfall. Interest remains due as in FinancedReports. -/
def bankBill (K i : ℝ) (cash : S → ℝ) (fixed funding loss : ℝ)
    (d : FinDist P) (spend : P → ℝ) :=
  fixed + d.expect fun a =>
    let b := max 0 (spend a - K)
    (funding - i) * b + prior.expect fun s => if cash s < (1+i)*b then loss else 0

theorem bankBill_eq (fixed funding loss : ℝ) (d : FinDist P) (spend : P → ℝ) :
    bankBill prior K i cash fixed funding loss d spend =
      fixed + ((funding - i) * d.expect (fun a => max 0 (spend a - K)) +
        loss * d.expect (fun a => prior.expect fun s =>
          if cash s < (1+i)*max 0 (spend a - K) then (1 : ℝ) else 0)) := by
  let b := fun a => max 0 (spend a - K)
  let risk := fun a => prior.expect fun s => if cash s < (1+i)*b a then (1 : ℝ) else 0
  have eq (a : P) :
      prior.expect (fun s => if cash s < (1+i)*b a then loss else 0) = loss * risk a := by
    unfold risk
    refine Eq.trans ?_ (prior.expect_smul loss
      (fun s => if cash s < (1+i)*b a then (1 : ℝ) else 0))
    apply congrArg prior.expect
    funext s
    simp only [Pi.smul_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
  have e : bankBill prior K i cash fixed funding loss d spend =
      fixed + d.expect (((funding-i) • b) + (loss • risk)) := by
    unfold bankBill
    apply congrArg (fun u : P → ℝ => fixed + d.expect u)
    funext a
    exact congrArg ((funding-i)*b a + ·) (eq a)
  simp only [e,FinDist.expect_add,FinDist.expect_smul,smul_eq_mul,b,risk]

/-- The finite pool profit is the bank's expected receipt over the
whole applicant prior, with zero receipts from nonparticipants. -/
theorem expected_pool_profit (μ : FinDist P) (v cost : P → ℝ) (p : ℝ) :
    μ.expect (fun a => if p ≤ v a then p - cost a else 0) = profit μ.pmf v cost p := by
  simp only [FinDist.expect_eq_sum,smul_eq_mul,profit,pool,sum_filter,mul_ite,mul_zero]

end AgriLib.Lending
