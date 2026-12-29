-- SPDX-License-Identifier: 0BSD
module
public import AgriLib.ReportCredit
public import ExpectedLottery
import Mathlib.Tactic.Linarith

/-! # Credit-constrained reporting with native MEL lotteries -/
@[expose] public noncomputable section
namespace AgriLib.Risk
open Finset MathEconLib.Probability
variable {P : Type*} [Fintype P]

/-- Complementary slackness for any supporting price. Every positive-mass
outcome must touch the line, even with ties or zero fees. -/
theorem price_support (d : FinDist P) (f g : P → ℝ) (K V p : ℝ) (hp : 0 ≤ p)
    (cost : d.expect f ≤ K)
    (bound : ∀ a ∈ d.support, g a ≤ p * f a + (V - p * K)) :
    d.expect g ≤ V ∧ (d.expect g = V ↔
      p * (K - d.expect f) = 0 ∧ ∀ a ∈ d.support, g a = p * f a + (V - p * K)) := by
  let line := (p • f) + (fun _ : P => V - p * K)
  have eq : d.expect line = p * d.expect f + (V - p * K) := by
    unfold line
    rw [d.expect_add, d.expect_smul, d.expect_const, smul_eq_mul]
  have lo := d.expect_mono_of_support g line bound
  have hi : d.expect line ≤ V := by linarith [mul_le_mul_of_nonneg_left cost hp]
  refine ⟨lo.trans hi,?_,?_⟩
  · intro h
    refine ⟨by linarith,?_⟩
    have z : d.expect (fun a => line a - g a) = 0 := by rw [d.expect_sub line g]; linarith
    rw [FinDist.expect_eq_sum_support] at z
    simp only [smul_eq_mul] at z
    have nn : ∀ a ∈ d.support, 0 ≤ d.pmf a * (line a - g a) :=
      fun a ha => mul_nonneg (d.nonneg a) (sub_nonneg.mpr (bound a ha))
    intro a ha
    have pos : 0 < d.pmf a := (mem_filter.mp ha).2
    exact (sub_eq_zero.mp ((mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg nn).mp z a ha)).resolve_left
      pos.ne')).symm
  · rintro ⟨slack,touch⟩
    have ge := d.expect_mono_of_support line g fun a ha => (touch a ha).ge
    linarith

variable {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S]
  (prior : FinDist S) (x : S → ℝ) (t : ℝ) (r : S → B) (c : B → ℝ) (K L : ℝ)

def reportClears (V : ℝ) :=
  clears (fun A : Finset B => A.sum c)
    (fun A => A.sum (cancelled prior.pmf x t r)) K L V

theorem report_clears_exists (hk : 0 ≤ K) (hl : 0 ≤ L) :
    ∃ V, reportClears prior x t r c K L V :=
  clears_exists _ _ K L hl ⟨∅,by simpa using hk⟩

/-- Bound every finite message scheme on the positive-probability draws. -/
theorem credit_upper {V : ℝ} (h : reportClears prior x t r c K L V)
    (d : FinDist P) (menu : P → Finset B)
    {Y : Type*} [Fintype Y] [DecidableEq Y] (msg : P → S → Y)
    (legal : ∀ a ∈ d.support, Admissible r (menu a) (msg a))
    (cap : ∀ a ∈ d.support, (menu a).sum c ≤ K + L)
    (cost : d.expect (fun a => (menu a).sum c) ≤ K) :
    d.expect (fun a => pooledDownside prior.pmf x t (fun i => (r i,msg a i)) -
      pooledDownside prior.pmf x t r) ≤ V := by
  obtain ⟨p,hp,bound⟩ := h.2
  refine (price_support d (fun a => (menu a).sum c) _ K V p hp cost ?_).1
  intro a ha
  exact (gain_le prior.pmf x t r (menu a) prior.nonneg (msg a) (legal a ha)).trans
    (bound (menu a) (cap a ha))

/-- Two draws suffice, with admissible threshold messages on each. -/
theorem credit_attained {V : ℝ} (h : reportClears prior x t r c K L V) :
    ∃ (d : FinDist Bool) (menu : Bool → Finset B),
      (∀ a, (menu a).sum c ≤ K + L) ∧ d.expect (fun a => (menu a).sum c) ≤ K ∧
      d.expect (fun a => pooledDownside prior.pmf x t
        (fun i => (r i,flag x t r (menu a) i)) - pooledDownside prior.pmf x t r) = V := by
  obtain ⟨A,D,ca,cd,q,hq,h1,cost,val⟩ := h.1
  let menu := fun a : Bool => if a then D else A
  let d := FinDist.mixture ⟨q,hq,h1⟩ (FinDist.pure true) (FinDist.pure false)
  have e (f : Bool → ℝ) : d.expect f = q * f true + (1-q) * f false := by
    simp only [d, FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul]
  have cap : ∀ a, (menu a).sum c ≤ K + L := by
    intro a
    cases a
    · exact ca
    · exact cd
  have mean : d.expect (fun a => (menu a).sum c) ≤ K := by
    rw [e, add_comm]
    exact cost
  refine ⟨d,menu,cap,mean,le_antisymm (credit_upper prior x t r c K L h d menu
    (fun a => flag x t r (menu a)) (fun a _ => flag_admissible x t r (menu a))
    (fun a _ => cap a) mean) ?_⟩
  rw [e, flag_gain _ _ _ _ _ prior.nonneg, flag_gain _ _ _ _ _ prior.nonneg, add_comm]
  exact val

/-- Together with two_needed, this decides minimum support exactly. -/
theorem credit_single_iff {V : ℝ} (h : reportClears prior x t r c K L V)
    (hc : ∀ b, 0 ≤ c b) (hk : 0 ≤ K) (hl : 0 ≤ L) :
    (∃ A : Finset B, A.sum c ≤ K ∧
      pooledDownside prior.pmf x t (fun i => (r i,flag x t r A i)) -
        pooledDownside prior.pmf x t r = V) ↔ recovery prior.pmf x t r c K = V := by
  obtain ⟨A,fit,_,eq⟩ := recovery_attained prior.pmf x t r c K prior.nonneg hc hk
  have u := credit_upper prior x t r c K L h (FinDist.pure false)
    (fun _ => A) (fun _ => flag x t r A) (fun _ _ => flag_admissible x t r A)
    (fun _ _ => fit.trans (le_add_of_nonneg_right hl)) (by rw [FinDist.expect_pure]; exact fit)
  rw [FinDist.expect_pure,eq] at u
  constructor
  · rintro ⟨D,cost,val⟩
    exact le_antisymm u (val.ge.trans (recovery_bound prior.pmf x t r c K prior.nonneg hc hk D
      cost _ (flag_admissible x t r D)))
  · exact fun e => ⟨A,fit,eq.trans e⟩

end AgriLib.Risk
