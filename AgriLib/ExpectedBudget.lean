-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.OptimalReporting
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A hard cap versus a cap in expectation
A cheapest marginal unit of value is removed until the remaining plan fits.
The last removal supplies the two plans and the supporting price.
-/
@[expose] public noncomputable section
namespace AgriLib.Risk
open Finset
variable {B : Type*} [DecidableEq B] (v c : B → ℝ)

def priceBound (U : Finset B) (K p : ℝ) :=
  p * K + ∑ i ∈ U, max 0 (v i - p * c i)

/-- A constructive crossing of the budget by two nested plans.
The lower density bound L passes through the recursion, including ties. -/
theorem crossing (hc : ∀ i, 0 ≤ c i) (K : ℝ) (hk : 0 ≤ K) (U : Finset B)
    (L : ℝ) (hl : 0 ≤ L) (floorV : ∀ i ∈ U, L * c i ≤ v i) (active : L = 0 ∨ K < U.sum c) :
    ∃ (A D : Finset B) (q p : ℝ), A ⊆ U ∧ D ⊆ U ∧
      (D = A ∨ ∃ b ∉ A, D = insert b A) ∧
      0 ≤ q ∧ q < 1 ∧ L ≤ p ∧ A.sum c ≤ K ∧
      (1-q) * A.sum c + q * D.sum c ≤ K ∧
      (1-q) * A.sum v + q * D.sum v = priceBound v c U K p := by
  induction U using Finset.strongInductionOn generalizing L with
  | _ U ih =>
    by_cases fit : U.sum c ≤ K
    · refine ⟨U,U,0,L,Subset.rfl,Subset.rfl,Or.inl rfl,le_rfl,zero_lt_one,le_rfl,fit,
        by simpa, ?_⟩
      have z : L * K = L * U.sum c := by
        rw [active.resolve_right (not_lt.mpr fit), zero_mul, zero_mul]
      unfold priceBound
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      rw [z, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i hi => by rw [max_eq_right (sub_nonneg.mpr (floorV i hi))]; ring
    have ne : (U.filter fun i => 0 < c i).Nonempty := by
      by_contra h
      exact fit ((sum_nonpos fun i hi => le_of_not_gt fun hp =>
        h ⟨i,mem_filter.mpr ⟨hi,hp⟩⟩).trans hk)
    obtain ⟨b,hb,low⟩ := exists_min_image _ (fun i => v i / c i) ne
    obtain ⟨mem,pos⟩ := mem_filter.mp hb
    let p := v b / c b
    have lp : L ≤ p := (le_div_iff₀ pos).mpr (floorV b mem)
    have fe : ∀ i ∈ U, p * c i ≤ v i := by
      intro i hi
      rcases (hc i).eq_or_lt with e|e
      · simpa [← e] using floorV i hi
      · exact (le_div_iff₀ e).mp (low i (mem_filter.mpr ⟨hi,e⟩))
    let A := U.erase b
    have sub : A ⊆ U := erase_subset _ _
    have no : b ∉ A := notMem_erase _ _
    have ce : A.sum c + c b = U.sum c := sum_erase_add _ _ mem
    have ve : A.sum v + v b = U.sum v := sum_erase_add _ _ mem
    have pe : p * c b = v b := div_mul_cancel₀ _ pos.ne'
    by_cases ok : A.sum c ≤ K
    · let q := (K - A.sum c) / c b
      have eq : q * c b = K - A.sum c := div_mul_cancel₀ _ pos.ne'
      refine ⟨A,U,q,p,sub,Subset.rfl,Or.inr ⟨b,no,(insert_erase mem).symm⟩,
        div_nonneg (sub_nonneg.mpr ok) pos.le, (div_lt_iff₀ pos).mpr (by linarith),
        lp,ok,by rw [← ce]; linarith, ?_⟩
      have sum : (∑ i ∈ U, max 0 (v i - p * c i)) = U.sum v - p * U.sum c := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun i hi => max_eq_right (sub_nonneg.mpr (fe i hi))
      unfold priceBound
      rw [sum, ← ce, ← ve, ← pe]
      linarith only [congrArg (fun z => p * z) eq]
    · obtain ⟨S,D,q,r,s,d,e,q0,q1,pr,h1,h2,h3⟩ :=
        ih A (erase_ssubset mem) p (hl.trans lp) (fun i hi => fe i (sub hi)) (Or.inr (lt_of_not_ge ok))
      refine ⟨S,D,q,r,s.trans sub,d.trans sub,e,q0,q1,lp.trans pr,h1,h2,?_⟩
      have le : v b ≤ r * c b := pe.ge.trans (mul_le_mul_of_nonneg_right pr pos.le)
      rw [h3, priceBound, priceBound]
      have aux := sum_erase_add U (fun i => max 0 (v i - r * c i)) mem
      rw [max_eq_left (sub_nonpos.mpr le), add_zero] at aux
      exact congrArg (fun z => r * K + z) aux
end AgriLib.Risk
