-- SPDX-License-Identifier: 0BSD
import SpaceTime
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-! Each arc has a history label available at dispatch. Later observations can
distinguish more scenarios. Local service is recourse after outcomes resolve. -/
noncomputable section
namespace AgriLib.Advance
open SpaceTime MathEconLib.Optimization.FiniteLP

variable {W V A R : Type} [Fintype W] [Fintype V] [Fintype A] [Fintype R]
  [DecidableEq W] [DecidableEq V] [DecidableEq A]
variable (m : W → Market V A R) (K : W → R → ℝ) (μ : W → ℝ) (h : W → A → ℕ)

def Policy (x : W × (V ⊕ A) → ℝ) : Prop :=
  (∀ w, Plan (m w) (K w) (fun i => x (w,i))) ∧
  ∀ w z a, h w a = h z a → x (w,.inr a) = x (z,.inr a)

def benefit (x : W × (V ⊕ A) → ℝ) : ℝ :=
  ∑ w, μ w * gain (m w) (fun i => x (w,i))

def blocks : Matrix (W × (V ⊕ V ⊕ R)) (W × (V ⊕ A)) ℝ :=
  Matrix.of fun r i => if i.1 = r.1 then rows (m r.1) r.2 i.2 else 0

def ties : Matrix (W × W × A) (W × (V ⊕ A)) ℝ :=
  Matrix.of fun j i => if h j.1 j.2.2 = h j.2.1 j.2.2 then
    (if i = (j.1,.inr j.2.2) then 1 else 0) -
    (if i = (j.2.1,.inr j.2.2) then 1 else 0) else 0

def limits (r : W × (V ⊕ V ⊕ R)) := rhs (m r.1) (K r.1) r.2
def returns (i : W × (V ⊕ A)) := μ i.1 * reward (m i.1) i.2

omit [Fintype R] in
theorem encode (x : W × (V ⊕ A) → ℝ) :
    Balanced (blocks m) (limits m K) (ties h) 0 x ↔ Policy m K h x := by
  have tie (w z : W) (a : A) :
      ((ties h).mulVec x) (w,z,a) = 0 ↔
      (h w a = h z a → x (w,.inr a) = x (z,.inr a)) := by
    by_cases e : h w a = h z a <;>
      simp [ties, Matrix.mulVec, dotProduct, e, sub_mul, ite_mul,
        Finset.sum_sub_distrib, sub_eq_zero]
  have row (w : W) (r : V ⊕ V ⊕ R) :
      ((blocks m).mulVec x) (w,r) = ((rows (m w)).mulVec (fun i => x (w,i))) r := by
    simp [blocks, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]
  simp only [Balanced, Feasible, Prod.forall, Pi.zero_apply, tie, row, Policy,
    ← primal, limits]
  grind [Feasible]

omit [Fintype R] [DecidableEq W] [DecidableEq V] [DecidableEq A] in
theorem total_return (x : W × (V ⊕ A) → ℝ) :
    dotProduct (returns m μ) x = benefit m μ x := by
  simp only [benefit, ← income, dotProduct, Fintype.sum_prod_type, returns,
    Finset.mul_sum, mul_assoc]

def Best (x : W × (V ⊕ A) → ℝ) : Prop :=
  Policy m K h x ∧ ∀ y, Policy m K h y → benefit m μ y ≤ benefit m μ x

/-- The zero-RHS dispatch equalities carry unrestricted shadow prices.
Only physical resource and service rows contribute to the price bill. -/
theorem attain (k : ∀ w r, 0 ≤ K w r) (u : ∀ w, 0 ≤ μ w) :
    ∃ x p q, Best m K μ h x ∧ Supports (blocks m) (ties h) (returns m μ) p q ∧
      benefit m μ x = dotProduct (limits m K) p := by
  have base : Policy m K h (fun i => localOnly (m i.1) i.2) :=
    ⟨fun w => (isolated (m w) (K w) (k w)).1, fun _ _ _ _ => rfl⟩
  let opt := fun w => Classical.choose (exact_value (m w) (K w) (k w))
  have cap : ∃ M, ∀ y, Balanced (blocks m) (limits m K) (ties h) 0 y →
      dotProduct (returns m μ) y ≤ M := by
    refine ⟨∑ w, μ w * gain (m w) (opt w), ?_⟩
    intro y hy
    rw [total_return]
    apply Finset.sum_le_sum
    intro w _
    obtain ⟨_,_,_,_,_,best,_⟩ := Classical.choose_spec (exact_value (m w) (K w) (k w))
    have b := best _ (((encode m K h y).mp hy).1 w)
    unfold savings at b
    exact mul_le_mul_of_nonneg_left (by rw [sub_le_sub_iff_right] at b; exact b) (u w)
  obtain ⟨x,p,q,hx,hp,e⟩ := strong_mixed ((encode m K h _).mpr base) cap
  simp only [total_return, zero_dotProduct, add_zero] at e
  refine ⟨x,p,q,⟨(encode m K h x).mp hx, ?_⟩, hp, e⟩
  intro y hy
  have b := weak_mixed ((encode m K h y).mpr hy) hp
  simpa only [total_return, zero_dotProduct, add_zero, e] using b

omit [DecidableEq A] [DecidableEq W] [Fintype R] in
theorem premium (g : W → A → ℕ) (refines : ∀ w z a, g w a = g z a → h w a = h z a)
    {x y : W × (V ⊕ A) → ℝ} (old : Best m K μ h x) (new : Best m K μ g y) :
    0 ≤ benefit m μ y - benefit m μ x ∧
    (benefit m μ y - benefit m μ x = 0 ↔
      ∃ z, Policy m K h z ∧ Best m K μ g z) := by
  have feasible : Policy m K g x :=
    ⟨old.1.1, fun w z a e => old.1.2 w z a (refines w z a e)⟩
  have b := new.2 x feasible
  refine ⟨sub_nonneg.mpr b, ?_⟩
  constructor
  · intro e
    exact ⟨x,old.1,feasible,fun z hz => (new.2 z hz).trans_eq (sub_eq_zero.mp e)⟩
  · rintro ⟨z,hz,bz⟩
    exact sub_eq_zero.mpr (le_antisymm ((bz.2 y new.1).trans (old.2 z hz)) b)

/-- Additional attainable expected surplus equals the difference of two
minimum certificate bills. Weights can be unnormalized. -/
theorem exact_warning (k : ∀ w r, 0 ≤ K w r) (u : ∀ w, 0 ≤ μ w)
    (g : W → A → ℕ) (refines : ∀ w z a, g w a = g z a → h w a = h z a) :
    ∃ x y p q s t, Best m K μ h x ∧ Best m K μ g y ∧
      Supports (blocks m) (ties h) (returns m μ) p q ∧
      Supports (blocks m) (ties g) (returns m μ) s t ∧
      benefit m μ y - benefit m μ x =
        dotProduct (limits m K) s - dotProduct (limits m K) p ∧
      0 ≤ benefit m μ y - benefit m μ x := by
  obtain ⟨x,p,q,bx,hp,ex⟩ := attain m K μ h k u
  obtain ⟨y,s,t,by',hs,ey⟩ := attain m K μ g k u
  exact ⟨x,y,p,q,s,t,bx,by',hp,hs,by rw [ex,ey],(premium m K μ h g refines bx by').1⟩

end AgriLib.Advance
