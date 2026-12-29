-- SPDX-License-Identifier: 0BSD
module
public import AgriLib.ExpectedBudget
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Report marginals, duality and the integrality gap -/
@[expose] public noncomputable section
namespace AgriLib.Risk
open Finset
variable {B : Type*} [Fintype B] [DecidableEq B] (v c : B → ℝ) (K : ℝ)

def supportsBudget (p : ℝ) : Prop :=
  0 ≤ p ∧ ∀ r : ℝ, 0 ≤ r → priceBound v c univ K p ≤ priceBound v c univ K r

omit [DecidableEq B] in
theorem fractional_upper (z : B → ℝ) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (cost : ∑ i, z i * c i ≤ K) (p : ℝ) (hp : 0 ≤ p) :
    ∑ i, z i * v i ≤ priceBound v c univ K p := by
  unfold priceBound
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left cost hp) le_rfl)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (le_max_right 0 (v i - p * c i)) (hz i).1
  have g := mul_le_mul_of_nonneg_right (hz i).2 (le_max_left 0 (v i - p * c i))
  linarith

theorem plan_upper (A : Finset B) (p : ℝ) (hp : 0 ≤ p) :
    A.sum v ≤ priceBound v c univ (A.sum c) p := by
  have aux (f : B → ℝ) : (∑ i, (if i ∈ A then (1:ℝ) else 0) * f i) = A.sum f := by
    simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
  simpa only [aux] using fractional_upper v c (A.sum c)
    (fun i => if i ∈ A then 1 else 0) (fun i => by split <;> simp) (aux c).le p hp

def marginal (A D : Finset B) (q : ℝ) (i : B) :=
  (if i ∈ A then 1-q else 0) + (if i ∈ D then q else 0)

theorem marginal_sum (A D : Finset B) (q : ℝ) :
    (∑ i, marginal A D q i * v i) = (1-q) * A.sum v + q * D.sum v := by
  simp only [marginal, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_mem,
    univ_inter, mul_sum]

/-- One witness attains both the fractional maximum and the minimum price bound. -/
theorem dual_attained (hv : ∀ i, 0 ≤ v i) (hc : ∀ i, 0 ≤ c i) (hk : 0 ≤ K) :
    ∃ (A D : Finset B) (q p : ℝ), supportsBudget v c K p ∧
      (D = A ∨ ∃ b ∉ A, D = insert b A) ∧ 0 ≤ q ∧ q < 1 ∧ A.sum c ≤ K ∧
      (1-q) * A.sum c + q * D.sum c ≤ K ∧
      (1-q) * A.sum v + q * D.sum v = priceBound v c univ K p ∧
      (∀ i, 0 ≤ marginal A D q i ∧ marginal A D q i ≤ 1) ∧
      (∑ i, marginal A D q i * c i) ≤ K ∧
      (∑ i, marginal A D q i * v i) = priceBound v c univ K p := by
  obtain ⟨A,D,q,p,_,_,nest,hq,hq',hp,fit,cost,val⟩ :=
    crossing v c hc K hk univ 0 le_rfl (by simpa using hv) (Or.inl rfl)
  have box : ∀ i, 0 ≤ marginal A D q i ∧ marginal A D q i ≤ 1 := by
    intro i
    unfold marginal
    split <;> split <;> constructor <;> linarith
  have feas := (marginal_sum c A D q).le.trans cost
  have eq := (marginal_sum v A D q).trans val
  exact ⟨A,D,q,p,⟨hp,fun r hr => eq.ge.trans (fractional_upper v c K _ box feas r hr)⟩,
    nest,hq,hq',fit,cost,val,box,feas,eq⟩

/-- M bounds one report's value. If M is positive the upper gap is strict. -/
theorem report_gap (hv : ∀ i, 0 ≤ v i) (hc : ∀ i, 0 ≤ c i) (hk : 0 ≤ K)
    (p : ℝ) (hp : supportsBudget v c K p) (M : ℝ) (hm : 0 ≤ M) (cap : ∀ i, v i ≤ M) :
    let H := budgetValue v c univ.toList K
    H ≤ priceBound v c univ K p ∧
      ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ priceBound v c univ K p ≤ H + q * M := by
  intro H
  obtain ⟨⟨S,_,cs,vs⟩,upper⟩ := budget_optimal v c hc univ.toList (nodup_toList _) K hk
  constructor
  · exact vs.ge.trans ((plan_upper v c S p hp.1).trans
      (add_le_add (mul_le_mul_of_nonneg_left cs hp.1) le_rfl))
  obtain ⟨A,D,q,r,hr,nest,hq,hq',fit,_,val,_⟩ := dual_attained v c K hv hc hk
  have low : A.sum v ≤ H := upper A (by simp) fit
  have step : D.sum v ≤ A.sum v + M := by
    rcases nest with e|⟨b,hb,e⟩
    · rw [e]; exact le_add_of_nonneg_right hm
    · rw [e, sum_insert hb, add_comm]; exact add_le_add le_rfl (cap b)
  refine ⟨q,hq,hq',(hp.2 r hr.1).trans ?_⟩
  linarith only [val,low,mul_le_mul_of_nonneg_left step hq]

theorem factor_two (hv : ∀ i, 0 ≤ v i) (hc : ∀ i, 0 ≤ c i) (hk : 0 ≤ K)
    (fit : ∀ i, c i ≤ K) (p : ℝ) (hp : supportsBudget v c K p) :
    priceBound v c univ K p ≤ 2 * budgetValue v c univ.toList K := by
  let H := budgetValue v c univ.toList K
  have upper := (budget_optimal v c hc univ.toList (nodup_toList _) K hk).2
  have h : 0 ≤ H := by simpa [H] using upper ∅ (empty_subset _) (by simpa)
  have cap : ∀ i, v i ≤ H := fun i => by
    simpa [H] using upper {i} (by simp) (by simpa using fit i)
  obtain ⟨q,_,lt,bound⟩ := (report_gap v c K hv hc hk p hp H h cap).2
  change _ ≤ 2 * H
  linarith only [bound,mul_le_mul_of_nonneg_right lt.le h]

omit [DecidableEq B] in
/-- Each minimizing price supports the entire budget curve, including kinks. -/
theorem shadow_support (p K' p' : ℝ) (hp : supportsBudget v c K p)
    (hp' : supportsBudget v c K' p') :
    priceBound v c univ K' p' ≤ priceBound v c univ K p + p * (K' - K) := by
  refine (hp'.2 p hp.1).trans_eq ?_
  unfold priceBound
  ring

end AgriLib.Risk
