-- SPDX-License-Identifier: 0BSD
module
public import AgriLib.ReportDual
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith

/-! # Expected fees paid by a lottery independent of the harvest -/
@[expose] public noncomputable section
namespace AgriLib.Risk
open Finset MathEconLib.Probability
variable {B S P : Type*} [Fintype B] [DecidableEq B] [Fintype S] [Fintype P]
  (prior : FinDist S) (x : S → ℝ) (t : ℝ) (r : S → B) (c : B → ℝ) (K : ℝ)

/-- Every affordable lottery of finite refinements lies below every nonnegative
shadow-price bound. Individual purchases may cost more than K. -/
theorem expected_upper (d : FinDist P) (menu : P → Finset B)
    {Y : Type*} [Fintype Y] [DecidableEq Y] (msg : P → S → Y)
    (legal : ∀ a ∈ d.support, Admissible r (menu a) (msg a))
    (cost : d.expect (fun a => (menu a).sum c) ≤ K) (p : ℝ) (hp : 0 ≤ p) :
    d.expect (fun a => pooledDownside prior.pmf x t (fun i => (r i,msg a i)) -
      pooledDownside prior.pmf x t r) ≤ priceBound (cancelled prior.pmf x t r) c univ K p := by
  let v := cancelled prior.pmf x t r
  let f := fun a => (menu a).sum c
  let R := ∑ i, max 0 (v i - p * c i)
  refine le_trans (d.expect_mono_of_support _ ((p • f) + (fun _ : P => R)) ?_) ?_
  · intro a ha
    exact (gain_le prior.pmf x t r (menu a) prior.nonneg (msg a) (legal a ha)).trans
      (plan_upper v c (menu a) p hp)
  · rw [d.expect_add (p • f) (fun _ => R), d.expect_const, d.expect_smul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left cost hp) le_rfl

/-- At most two plans suffice. They differ by at most one label and use
only threshold flags. The certificate includes a minimizing price. -/
theorem expected_attained (hc : ∀ b, 0 ≤ c b) (hk : 0 ≤ K) :
    let v := cancelled prior.pmf x t r
    ∃ (p : ℝ) (d : FinDist Bool) (menu : Bool → Finset B), supportsBudget v c K p ∧
      (menu true = menu false ∨ ∃ b ∉ menu false, menu true = insert b (menu false)) ∧
      d.expect (fun a => (menu a).sum c) ≤ K ∧
      d.expect (fun a => pooledDownside prior.pmf x t
        (fun i => (r i,flag x t r (menu a) i)) - pooledDownside prior.pmf x t r) =
        priceBound v c univ K p := by
  intro v
  obtain ⟨A,D,q,p,hp,nest,hq,lt,_,cost,val,_⟩ :=
    dual_attained v c K (cancelled_nonneg prior.pmf x t r prior.nonneg) hc hk
  let menu := fun a : Bool => if a then D else A
  let d := FinDist.mixture ⟨q,hq,lt.le⟩ (FinDist.pure true) (FinDist.pure false)
  have e (f : Bool → ℝ) : d.expect f = q * f true + (1-q) * f false := by
    simp only [d, FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul]
  refine ⟨p,d,menu,hp,nest,?_,?_⟩
  · rw [e, add_comm]
    exact cost
  · rw [e, flag_gain _ _ _ _ _ prior.nonneg, flag_gain _ _ _ _ _ prior.nonneg, add_comm]
    exact val


/-- A positive gain from relaxing the cap forces at least two support
points, even if each plan has an unrestricted finite message alphabet. -/
theorem two_needed (hc : ∀ b, 0 ≤ c b) (hk : 0 ≤ K)
    (d : FinDist P) (menu : P → Finset B)
    {Y : Type*} [Fintype Y] [DecidableEq Y] (msg : P → S → Y)
    (legal : ∀ a ∈ d.support, Admissible r (menu a) (msg a))
    (cost : d.expect (fun a => (menu a).sum c) ≤ K)
    (better : recovery prior.pmf x t r c K <
      d.expect (fun a => pooledDownside prior.pmf x t (fun i => (r i,msg a i)) -
        pooledDownside prior.pmf x t r)) : 2 ≤ d.support.card := by
  classical
  have mass := d.sum_support_pmf
  by_contra h
  have pos : 0 < d.support.card := by
    by_contra! e
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero e), sum_empty] at mass
    exact zero_ne_one mass
  obtain ⟨a,ha⟩ := card_eq_one.mp (show d.support.card = 1 by omega)
  rw [ha, sum_singleton] at mass
  rw [FinDist.expect_of_pmf_eq_one mass] at cost better
  exact (not_lt_of_ge (recovery_bound prior.pmf x t r c K prior.nonneg hc hk
    (menu a) cost (msg a) (legal a (by rw [ha]; simp)))) better

/-- A single flag plan attains the average frontier iff there is no gap. -/
theorem single_iff (hc : ∀ b, 0 ≤ c b) (hk : 0 ≤ K) (p : ℝ)
    (hp : supportsBudget (cancelled prior.pmf x t r) c K p) :
    let V := priceBound (cancelled prior.pmf x t r) c univ K p
    (∃ A : Finset B, A.sum c ≤ K ∧
      pooledDownside prior.pmf x t (fun i => (r i,flag x t r A i)) -
        pooledDownside prior.pmf x t r = V) ↔ recovery prior.pmf x t r c K = V := by
  intro V
  obtain ⟨A,fit,_,eq⟩ := recovery_attained prior.pmf x t r c K prior.nonneg hc hk
  constructor
  · rintro ⟨D,cost,val⟩
    apply le_antisymm
    · rw [← eq]
      have u := expected_upper prior x t r c K (FinDist.pure false)
        (fun _ => A) (fun _ => flag x t r A) (fun _ _ => flag_admissible x t r A)
        (by rw [FinDist.expect_pure]; exact fit) p hp.1
      rw [FinDist.expect_pure] at u
      exact u
    · exact val.ge.trans (recovery_bound prior.pmf x t r c K prior.nonneg hc hk D cost
        _ (flag_admissible x t r D))
  · exact fun h => ⟨A,fit,eq.trans h⟩

end AgriLib.Risk
