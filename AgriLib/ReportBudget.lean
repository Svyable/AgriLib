-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.DownsideReport
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Purchasing refinements of a crop report

At a fixed target, pay once per original label before the scenario is known.
An unpaid label must send a constant extra message. A paid label may use any
finite alphabet. One bit attains the maximum, even against these richer messages.
-/
@[expose] public noncomputable section
namespace AgriLib.Risk
open Finset
variable {S B Y : Type*} [Fintype S] [Fintype B] [DecidableEq B]
  (w x : S → ℝ) (t : ℝ) (r : S → B) (A : Finset B)

/-- No extra information may be sent on labels outside the purchased set. -/
def Admissible (msg : S → Y) : Prop :=
  ∀ b ∉ A, ∃ y, ∀ i, r i = b → msg i = y

def flag (i : S) : Bool := decide (r i ∈ A ∧ x i < t)

omit [Fintype S] [Fintype B] in
theorem flag_admissible : Admissible r A (flag x t r A) := by
  intro b hb
  exact ⟨false, fun i hi => by simp [flag, hi, hb]⟩

omit [Fintype B] in
theorem cancelled_nonneg (hw : ∀ i, 0 ≤ w i) (b : B) :
    0 ≤ cancelled w x t r b :=
  le_min (sum_nonneg fun i _ => mul_nonneg (hw i) (le_max_left _ _))
    (sum_nonneg fun i _ => mul_nonneg (hw i) (le_max_left _ _))

variable [Fintype Y] [DecidableEq Y]

omit [Fintype B] in
private theorem unchanged (msg : S → Y) (b : B) (y : Y)
    (h : ∀ i, r i = b → msg i = y) :
    ∑ z, cancelled w x t (fun i => (r i, msg i)) (b,z) = cancelled w x t r b := by
  rw [sum_eq_single y]
  · have e : (univ.filter fun i => (r i, msg i) = (b,y)) =
        univ.filter (fun i => r i = b) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
      exact ⟨And.left, fun hi => ⟨hi, h i hi⟩⟩
    unfold cancelled
    rw [e]
  · intro z _ hz
    have e : (univ.filter fun i => (r i, msg i) = (b,z)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hr, hm⟩ := Prod.mk.inj (mem_filter.mp hi).2
      exact hz (hm.symm.trans (h i hr))
    unfold cancelled
    rw [e, sum_empty, sum_empty, min_self]
  · simp

/-- Even an arbitrary finite message cannot recover more than the losses on A. -/
theorem gain_le (hw : ∀ i, 0 ≤ w i) (msg : S → Y) (ha : Admissible r A msg) :
    pooledDownside w x t (fun i => (r i, msg i)) - pooledDownside w x t r ≤
      ∑ b ∈ A, cancelled w x t r b := by
  have h := pooling_gap w x t (fun i => (r i, msg i))
  rw [Fintype.sum_prod_type] at h
  have u := pooling_gap w x t r
  rw [← sum_sdiff (subset_univ A)] at u
  have v : (∑ b ∈ univ \ A, cancelled w x t r b) ≤
      ∑ b, ∑ z, cancelled w x t (fun i => (r i, msg i)) (b,z) := by
    refine le_trans (le_of_eq (sum_congr rfl ?_))
      (sum_le_sum_of_subset_of_nonneg (subset_univ (univ \ A))
        (fun b _ _ => sum_nonneg fun z _ => cancelled_nonneg _ _ _ _ hw _))
    intro b hb
    obtain ⟨y, hy⟩ := ha b (mem_sdiff.mp hb).2
    exact (unchanged w x t r msg b y hy).symm
  linarith

theorem flag_gain (hw : ∀ i, 0 ≤ w i) :
    pooledDownside w x t (fun i => (r i, flag x t r A i)) - pooledDownside w x t r =
      ∑ b ∈ A, cancelled w x t r b := by
  have h := pooling_gap w x t (fun i => (r i, flag x t r A i))
  rw [Fintype.sum_prod_type] at h
  have e : (∑ b, ∑ z, cancelled w x t (fun i => (r i, flag x t r A i)) (b,z)) =
      ∑ b ∈ univ \ A, cancelled w x t r b := by
    rw [show univ \ A = univ.filter (fun b => b ∉ A) by ext; simp, sum_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : b ∈ A
    · rw [ite_eq_right (not_not.mpr hb)]
      apply sum_eq_zero
      intro z _
      apply le_antisymm _ (cancelled_nonneg _ _ _ _ hw _)
      cases z
      · refine le_trans (min_le_left _ _) (le_of_eq (sum_eq_zero ?_))
        intro i hi
        obtain ⟨hr, hf⟩ := Prod.mk.inj (mem_filter.mp hi).2
        simp [flag, hr, hb] at hf
        rw [max_eq_left (sub_nonpos.mpr hf), mul_zero]
      · refine le_trans (min_le_right _ _) (le_of_eq (sum_eq_zero ?_))
        intro i hi
        obtain ⟨hr, hf⟩ := Prod.mk.inj (mem_filter.mp hi).2
        simp [flag, hr, hb] at hf
        rw [max_eq_left (sub_nonpos.mpr hf.le), mul_zero]
    · rw [ite_eq_left hb]
      obtain ⟨y, hy⟩ := flag_admissible x t r A b hb
      exact unchanged w x t r _ b y hy
  have u := pooling_gap w x t r
  rw [← sum_sdiff (subset_univ A)] at u
  rw [e] at h
  linarith

end AgriLib.Risk
