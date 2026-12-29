-- SPDX-License-Identifier: 0BSD
module
public import AgriLib.CreditLine
public import CreditLottery
import Mathlib.Tactic.Linarith

/-! # Optimal reporting with an ex ante commitment and state-dependent default -/
@[expose] public noncomputable section
namespace AgriLib.Risk
open Finset MathEconLib.Probability
variable {S B P : Type*} [Fintype S] [Fintype B] [DecidableEq B] [Fintype P]
  (prior : FinDist S) (x : S → ℝ) (t : ℝ) (r : S → B) (c : B → ℝ)
  (K i D : ℝ) (cash : S → ℝ)

/-- Cash can be correlated with harvest. The plan draw precedes both. -/
def netReport (A : Finset B) :=
  A.sum (cancelled prior.pmf x t r) -
    prior.expect (fun s => drawCharge K i D (cash s) (A.sum c))

def financedGain (A : Finset B) {Y : Type*} [Fintype Y] [DecidableEq Y] (msg : S → Y) :=
  pooledDownside prior.pmf x t (fun s => (r s,msg s)) - pooledDownside prior.pmf x t r -
    prior.expect (fun s => drawCharge K i D (cash s) (A.sum c))

variable (J : ℝ) (tariff : ℝ → ℝ)

/-- No prior guess of the line, the support or the shadow price. -/
theorem financed_exists (hk : 0 ≤ K) (hj : 0 ≤ J) (mono : Monotone tariff) :
    ∃ L V, (L = 0 ∨ ∃ A : Finset B, L = A.sum c - K) ∧
      bestLine (fun A : Finset B => A.sum c) (netReport prior x t r c K i D cash)
        K J tariff L V :=
  bestLine_exists _ _ K J ⟨∅,by simpa using hk⟩ hj tariff mono

/-- Compare with any other line and any finite admissible reporting lottery.
The budget is on purchases, with finance charges in payoff units. -/
theorem financed_upper {L V : ℝ}
    (h : bestLine (fun A : Finset B => A.sum c) (netReport prior x t r c K i D cash)
      K J tariff L V) {M : ℝ} (hm : 0 ≤ M) (hj : M ≤ J)
    (d : FinDist P) (menu : P → Finset B)
    {Y : Type*} [Fintype Y] [DecidableEq Y] (msg : P → S → Y)
    (legal : ∀ a ∈ d.support, Admissible r (menu a) (msg a))
    (cap : ∀ a ∈ d.support, (menu a).sum c ≤ K + M)
    (cost : d.expect (fun a => (menu a).sum c) ≤ K) :
    d.expect (fun a => financedGain prior x t r c K i D cash (menu a) (msg a)) -
      tariff M ≤ V - tariff L := by
  obtain ⟨A,B',_,_,q,hq,h1,fit,_⟩ := h.2.2.1.1
  have seed : ∃ U : Finset B, U.sum c ≤ K := by
    by_cases ha : A.sum c ≤ K
    · exact ⟨A,ha⟩
    refine ⟨B',?_⟩
    unfold blend at fit
    by_contra! hb
    have pos := lt_min (lt_of_not_ge ha) hb
    have a := mul_le_mul_of_nonneg_left (min_le_left (A.sum c) (B'.sum c)) (sub_nonneg.mpr h1)
    have b := mul_le_mul_of_nonneg_left (min_le_right (A.sum c) (B'.sum c)) hq
    linarith only [a,b,pos,fit]
  obtain ⟨W,cw⟩ := clears_exists (fun A : Finset B => A.sum c)
    (netReport prior x t r c K i D cash) K M hm seed
  refine le_trans (sub_le_sub ?_ (le_refl (tariff M))) (h.2.2.2 M W hm hj cw)
  obtain ⟨p,hp,bound⟩ := cw.2
  refine (price_support d (fun a => (menu a).sum c) _ K W p hp cost ?_).1
  intro a ha
  apply le_trans _ (bound (menu a) (cap a ha))
  exact sub_le_sub (gain_le prior.pmf x t r (menu a) prior.nonneg (msg a) (legal a ha)) le_rfl

/-- The globally optimal contract can be implemented with two flag plans. -/
theorem financed_attained {L V : ℝ}
    (h : bestLine (fun A : Finset B => A.sum c) (netReport prior x t r c K i D cash)
      K J tariff L V) :
    ∃ (d : FinDist Bool) (menu : Bool → Finset B),
      (∀ a, (menu a).sum c ≤ K + L) ∧ d.expect (fun a => (menu a).sum c) ≤ K ∧
      d.expect (fun a => financedGain prior x t r c K i D cash (menu a)
        (flag x t r (menu a))) - tariff L = V - tariff L := by
  obtain ⟨A,F,ca,cf,q,hq,h1,cost,val⟩ := h.2.2.1.1
  let menu := fun a : Bool => if a then F else A
  let d := FinDist.mixture ⟨q,hq,h1⟩ (FinDist.pure true) (FinDist.pure false)
  have e (f : Bool → ℝ) : d.expect f = q * f true + (1-q) * f false := by
    simp only [d, FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul]
  have cap : ∀ a, (menu a).sum c ≤ K + L := by
    intro a
    cases a
    · exact ca
    · exact cf
  have mean : d.expect (fun a => (menu a).sum c) ≤ K := by
    rw [e, add_comm]
    exact cost
  refine ⟨d,menu,cap,mean,le_antisymm
    (financed_upper prior x t r c K i D cash J tariff h h.1 h.2.1 d menu
      (fun a => flag x t r (menu a)) (fun a _ => flag_admissible x t r (menu a))
      (fun a _ => cap a) mean) (sub_le_sub ?_ le_rfl)⟩
  rw [e, add_comm]
  simp only [financedGain, flag_gain _ _ _ _ _ prior.nonneg]
  exact val

end AgriLib.Risk
