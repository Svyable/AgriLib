-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.ReportDual
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# One reporting lottery for all farming districts

A plan buys pairs of districts and original report labels. Funding is pooled
in expectation. Each district has a separate harvest prior and target. All
menus are chosen with a common random seed independent of harvests.
-/

@[expose] public noncomputable section
namespace AgriLib.Risk.Pooled
open Finset MathEconLib.Probability

variable {D B P : Type*} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
  [Fintype P]

/-- Labels purchased for district i. -/
def localMenu (A : Finset (D × B)) (i : D) : Finset B :=
  univ.filter fun b => (i,b) ∈ A

theorem split_total (f : D × B → ℝ) (A : Finset (D × B)) :
    (∑ i, ∑ b ∈ localMenu A i, f (i,b)) = A.sum f := by
  have h : (∑ j, if j ∈ A then f j else 0) = A.sum f := by
    simp only [sum_ite_mem, univ_inter]
  rw [Fintype.sum_prod_type] at h
  simpa only [localMenu, sum_filter] using h

/-- District totals add even for perfectly correlated assignments. -/
theorem split_expected (d : FinDist P) (menu : P → Finset (D × B)) (f : D × B → ℝ) :
    (∑ i, d.expect (fun a => ∑ b ∈ localMenu (menu a) i, f (i,b))) =
      d.expect (fun a => (menu a).sum f) := by
  simp only [FinDist.expect_eq_sum, smul_eq_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => by rw [← mul_sum, split_total]

/-- A one-price upper bound on the expected value of a random subset. -/
theorem menu_bound (d : FinDist P) (menu : P → Finset B) (v c : B → ℝ)
    (p : ℝ) (hp : 0 ≤ p) :
    d.expect (fun a => (menu a).sum v) ≤
      priceBound v c univ (d.expect (fun a => (menu a).sum c)) p := by
  let f := fun a => (menu a).sum c
  let bonus := ∑ b, max 0 (v b - p * c b)
  refine (d.expect_mono _ ((p • f) + (fun _ : P => bonus))
    (fun a => plan_upper v c (menu a) p hp)).trans_eq ?_
  change d.expect ((p • f) + (fun _ : P => bonus)) = p * d.expect f + bonus
  rw [d.expect_add (p • f) (fun _ => bonus), d.expect_const, d.expect_smul, smul_eq_mul]

/-- Every lottery attaining the pooled price bound induces district budgets
at which that same price is locally optimal. A positive price exhausts funding. -/
theorem common_price (d : FinDist P) (menu : P → Finset (D × B))
    (v c : D × B → ℝ) (K p : ℝ) (hp : 0 ≤ p)
    (fit : d.expect (fun a => (menu a).sum c) ≤ K)
    (attain : d.expect (fun a => (menu a).sum v) = priceBound v c univ K p) :
    (∀ i, supportsBudget (fun b => v (i,b)) (fun b => c (i,b))
      (d.expect (fun a => (localMenu (menu a) i).sum (fun b => c (i,b)))) p) ∧
    (0 < p → d.expect (fun a => (menu a).sum c) = K) := by
  let val (i : D) := d.expect (fun a => ∑ b ∈ localMenu (menu a) i, v (i,b))
  let spend (i : D) := d.expect (fun a => ∑ b ∈ localMenu (menu a) i, c (i,b))
  let bound (q : ℝ) (i : D) :=
    priceBound (fun b => v (i,b)) (fun b => c (i,b)) univ (spend i) q
  have local_bound (q : ℝ) (hq : 0 ≤ q) (i : D) : val i ≤ bound q i :=
    menu_bound d (fun a => localMenu (menu a) i) (fun b => v (i,b))
      (fun b => c (i,b)) q hq
  have sum_val : ∑ i, val i = priceBound v c univ K p :=
    (split_expected d menu v).trans attain
  have sum_bound : ∑ i, bound p i =
      priceBound v c univ (d.expect (fun a => (menu a).sum c)) p := by
    unfold bound priceBound
    rw [sum_add_distrib, ← mul_sum, show ∑ i, spend i =
      d.expect (fun a => (menu a).sum c) from split_expected d menu c,
      Fintype.sum_prod_type]
  have total : ∑ i, val i = ∑ i, bound p i := by
    apply le_antisymm (sum_le_sum fun i _ => local_bound p hp i)
    rw [sum_val, sum_bound]
    exact add_le_add (mul_le_mul_of_nonneg_left fit hp) le_rfl
  constructor
  · intro i
    refine ⟨hp, fun q hq => ?_⟩
    have eq : val i = bound p i :=
      (sum_eq_sum_iff_of_le (fun j (_ : j ∈ (univ : Finset D)) => local_bound p hp j)).mp
        total i (mem_univ i)
    exact eq.ge.trans (local_bound q hq i)
  · intro hpos
    rw [sum_val, sum_bound] at total
    unfold priceBound at total
    exact mul_left_cancel₀ hpos.ne' (add_right_cancel total.symm)

variable {S : Type*} [Fintype S]
  (prior : D → FinDist S) (x : D → S → ℝ) (t : D → ℝ) (r : D → S → B)

/-- Value of paying to refine one report label in one district. -/
def item (j : D × B) : ℝ :=
  cancelled (prior j.1).pmf (x j.1) (t j.1) (r j.1) j.2

/-- Sum of the reductions in pooling loss, evaluated under local priors. -/
def gain {Y : Type*} [Fintype Y] [DecidableEq Y] (msg : D → S → Y) : ℝ :=
  ∑ i, (pooledDownside (prior i).pmf (x i) (t i) (fun s => (r i s,msg i s)) -
    pooledDownside (prior i).pmf (x i) (t i) (r i))

/-- Pay once for each label refined in a district. -/
theorem draw_bound (A : Finset (D × B)) {Y : Type*} [Fintype Y] [DecidableEq Y]
    (msg : D → S → Y) (legal : ∀ i, Admissible (r i) (localMenu A i) (msg i)) :
    gain prior x t r msg ≤ A.sum (item prior x t r) := by
  unfold gain
  rw [← split_total (item prior x t r) A]
  exact sum_le_sum fun i _ =>
    gain_le (prior i).pmf (x i) (t i) (r i) _ (prior i).nonneg (msg i) (legal i)

/-- Strict improvement over the pooled hard cap forces positive mass both
above and below it. This includes nonoptimal, correlated lotteries. -/
theorem crosses_cap (c : D × B → ℝ) (K : ℝ) (hc : ∀ j, 0 ≤ c j) (hk : 0 ≤ K)
    (d : FinDist P) (menu : P → Finset (D × B))
    {Y : Type*} [Fintype Y] [DecidableEq Y] (msg : P → D → S → Y)
    (legal : ∀ a ∈ d.support, ∀ i, Admissible (r i) (localMenu (menu a) i) (msg a i))
    (fit : d.expect (fun a => (menu a).sum c) ≤ K)
    (strict : budgetValue (item prior x t r) c univ.toList K <
      d.expect (fun a => gain prior x t r (msg a))) :
    (∃ a ∈ d.support, (menu a).sum c < K) ∧ (∃ b ∈ d.support, K < (menu b).sum c) := by
  let v := item prior x t r
  let H := budgetValue v c univ.toList K
  have high : ∃ b ∈ d.support, K < (menu b).sum c := by
    by_contra! bounded
    apply not_le_of_gt strict
    refine (d.expect_mono_of_support _ (fun _ => H) ?_).trans_eq (d.expect_const H)
    intro a ha
    exact (draw_bound prior x t r (menu a) (msg a) (legal a ha)).trans
      ((budget_optimal v c hc univ.toList (nodup_toList _) K hk).2
        (menu a) (by simp) (bounded a ha))
  refine ⟨?_,high⟩
  obtain ⟨b,hb,ht⟩ := high
  by_contra! floor
  have pos : 0 < d.pmf b := (mem_filter.mp hb).2
  have bill : d.expect (fun _ => K) < d.expect (fun a => (menu a).sum c) := by
    simp only [FinDist.expect_eq_sum_support, smul_eq_mul]
    exact sum_lt_sum (fun a ha => mul_le_mul_of_nonneg_left (floor a ha) (d.nonneg a))
      ⟨b,hb,mul_lt_mul_of_pos_left ht pos⟩
  rw [d.expect_const] at bill
  exact not_lt_of_ge fit bill

/-- Competing messages may use any finite alphabet in each purchased label. -/
theorem gain_upper (c : D × B → ℝ) (K p : ℝ) (hp : 0 ≤ p)
    (d : FinDist P) (menu : P → Finset (D × B))
    {Y : Type*} [Fintype Y] [DecidableEq Y] (msg : P → D → S → Y)
    (legal : ∀ a ∈ d.support, ∀ i, Admissible (r i) (localMenu (menu a) i) (msg a i))
    (fit : d.expect (fun a => (menu a).sum c) ≤ K) :
    d.expect (fun a => gain prior x t r (msg a)) ≤
      priceBound (item prior x t r) c univ K p := by
  let v := item prior x t r
  refine (d.expect_mono_of_support _ (fun a => (menu a).sum v) ?_).trans
    ((menu_bound d menu v c p hp).trans (add_le_add (mul_le_mul_of_nonneg_left fit hp) le_rfl))
  exact fun a ha => draw_bound prior x t r (menu a) (msg a) (legal a ha)

/-- A single public coin suffices for an optimal joint purchase. The menus
differ by at most one district-label pair. The common price supports every
district at its induced expected spending, including zero-spend districts. -/
theorem flags_attain (c : D × B → ℝ) (K : ℝ)
    (hc : ∀ j, 0 ≤ c j) (hk : 0 ≤ K) :
    let v := item prior x t r
    ∃ (p : ℝ) (d : FinDist Bool) (menu : Bool → Finset (D × B)),
      supportsBudget v c K p ∧
      (menu true = menu false ∨ ∃ j ∉ menu false, menu true = insert j (menu false)) ∧
      (∀ a i, Admissible (r i) (localMenu (menu a) i)
        (flag (x i) (t i) (r i) (localMenu (menu a) i))) ∧
      d.expect (fun a => (menu a).sum c) ≤ K ∧
      (0 < p → d.expect (fun a => (menu a).sum c) = K) ∧
      (∀ i, supportsBudget (fun b => v (i,b)) (fun b => c (i,b))
        (d.expect (fun a => ∑ b ∈ localMenu (menu a) i, c (i,b))) p) ∧
      d.expect (fun a => gain prior x t r
        (fun i => flag (x i) (t i) (r i) (localMenu (menu a) i))) =
        priceBound v c univ K p := by
  intro v
  have hv (j : D × B) : 0 ≤ v j :=
    cancelled_nonneg (prior j.1).pmf (x j.1) (t j.1) (r j.1) (prior j.1).nonneg j.2
  obtain ⟨A, T, q, p, hp, nest, hq, lt, _, cost, val, _⟩ := dual_attained v c K hv hc hk
  let menu := fun a : Bool => if a then T else A
  let d := FinDist.mixture ⟨q,hq,lt.le⟩ (FinDist.pure true) (FinDist.pure false)
  have mix (f : Bool → ℝ) : d.expect f = q * f true + (1-q) * f false := by
    simp only [d, FinDist.expect_mixture, FinDist.expect_pure, smul_eq_mul]
  have fit : d.expect (fun a => (menu a).sum c) ≤ K := by
    rw [mix, add_comm]
    exact cost
  have eq : d.expect (fun a => (menu a).sum v) = priceBound v c univ K p := by
    rw [mix, add_comm]
    exact val
  obtain ⟨localOpt, spend⟩ := common_price d menu v c K p hp.1 fit eq
  refine ⟨p,d,menu,hp,nest,fun _ i => flag_admissible (x i) (t i) (r i) _,fit,spend,localOpt,?_⟩
  have value (a : Bool) : gain prior x t r
      (fun i => flag (x i) (t i) (r i) (localMenu (menu a) i)) = (menu a).sum v := by
    unfold gain
    rw [← split_total v (menu a)]
    exact sum_congr rfl fun i _ =>
      flag_gain (prior i).pmf (x i) (t i) (r i) _ (prior i).nonneg
  exact (congrArg d.expect (funext value)).trans eq

end AgriLib.Risk.Pooled

