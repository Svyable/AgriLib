-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.DownsideReport
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Selection with indivisible reporting fees

The recursion is over distinct labels and a remaining real budget. Evaluate
either child at most once per state with memoization when prices are discrete.
No integrality, strictly positive fees, or ordering of values is assumed.
-/
@[expose] public noncomputable section
namespace AgriLib.Risk
open Finset
variable {B : Type*} [DecidableEq B] (v c : B → ℝ)

/-- Skip or purchase the first label. A purchase consumes its entire fee. -/
def budgetValue : List B → ℝ → ℝ
  | [], _ => 0
  | b :: l, K =>
    if c b ≤ K then max (budgetValue l K) (v b + budgetValue l (K - c b))
    else budgetValue l K

theorem budget_optimal (hc : ∀ b, 0 ≤ c b) (l : List B) (hl : l.Nodup)
    (K : ℝ) (hK : 0 ≤ K) :
    (∃ A ⊆ l.toFinset, ∑ b ∈ A, c b ≤ K ∧ ∑ b ∈ A, v b = budgetValue v c l K) ∧
    ∀ A ⊆ l.toFinset, ∑ b ∈ A, c b ≤ K → ∑ b ∈ A, v b ≤ budgetValue v c l K := by
  induction l generalizing K with
  | nil =>
    refine ⟨⟨∅, empty_subset _, by simpa, by simp [budgetValue]⟩, ?_⟩
    intro A hA _
    have : A = ∅ := by simpa using hA
    simp [this, budgetValue]
  | cons b l ih =>
    obtain ⟨hb, hn⟩ := List.nodup_cons.mp hl
    have fresh : b ∉ l.toFinset := by simpa
    obtain ⟨⟨A, hA, hAc, hAv⟩, upper⟩ := ih hn K hK
    rw [List.toFinset_cons, budgetValue]
    constructor
    · by_cases fit : c b ≤ K
      · rw [ite_eq_left fit]
        obtain ⟨⟨D, hD, hDc, hDv⟩, _⟩ := ih hn (K - c b) (sub_nonneg.mpr fit)
        have hd : b ∉ D := fun h => fresh (hD h)
        rcases le_total (budgetValue v c l K) (v b + budgetValue v c l (K - c b)) with h | h
        · refine ⟨insert b D, insert_subset_insert b hD, ?_, ?_⟩
          · rw [sum_insert hd]; linarith
          · rw [sum_insert hd, hDv, max_eq_right h]
        · exact ⟨A, hA.trans (subset_insert _ _), hAc, by rw [max_eq_left h, hAv]⟩
      · exact ⟨A, hA.trans (subset_insert _ _), hAc, by rw [ite_eq_right fit, hAv]⟩
    · intro D hD hDc
      by_cases hd : b ∈ D
      · have sub : D.erase b ⊆ l.toFinset := by
          intro i hi
          exact (mem_insert.mp (hD (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
        have nn : 0 ≤ ∑ i ∈ D.erase b, c i := sum_nonneg fun i _ => hc i
        rw [← sum_erase_add D c hd] at hDc
        have fit : c b ≤ K := by linarith
        rw [ite_eq_left fit, ← sum_erase_add D v hd, add_comm]
        exact le_trans (add_le_add le_rfl
          ((ih hn (K - c b) (sub_nonneg.mpr fit)).2 _ sub (by linarith))) (le_max_right _ _)
      · have sub : D ⊆ l.toFinset := by
          intro i hi
          exact (mem_insert.mp (hD hi)).resolve_left (fun e => hd (e ▸ hi))
        exact le_trans (upper D sub hDc) (by split; exact le_max_left _ _; exact le_rfl)

/-- Any k largest nonnegative values dominate every purchase of at most k labels. -/
theorem top_dominates (hv : ∀ b, 0 ≤ v b) (A : Finset B)
    (top : ∀ i ∈ A, ∀ j ∉ A, v j ≤ v i) (D : Finset B) (h : D.card ≤ A.card) :
    ∑ j ∈ D, v j ≤ ∑ i ∈ A, v i := by
  have core : ∑ j ∈ D \ A, v j ≤ ∑ i ∈ A \ D, v i := by
    obtain e | ne := (D \ A).eq_empty_or_nonempty
    · rw [e, sum_empty]
      exact sum_nonneg fun i _ => hv i
    obtain ⟨j, hj, high⟩ := exists_max_image _ v ne
    refine le_trans (sum_le_card_nsmul _ _ (v j) high) ?_
    refine le_trans (nsmul_le_nsmul_left (hv j) (card_sdiff_le_card_sdiff_iff.mpr h)) ?_
    rw [← sum_const]
    exact sum_le_sum fun i hi => top i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).2
  have d := sum_sdiff (f := v) (inter_subset_left (s₁ := D) (s₂ := A))
  have a := sum_sdiff (f := v) (inter_subset_left (s₁ := A) (s₂ := D))
  rw [sdiff_inter_self_left] at d a
  rw [inter_comm A D] at a
  linarith

/-- Ties require no global order on labels. -/
theorem top_exists (U : Finset B) (k : ℕ) (hk : k ≤ U.card) :
    ∃ A ⊆ U, A.card = k ∧ ∀ i ∈ A, ∀ j ∈ U, j ∉ A → v j ≤ v i := by
  induction k generalizing U with
  | zero => exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ k ih =>
    obtain ⟨b, hb, high⟩ := exists_max_image U v (card_pos.mp (by omega))
    obtain ⟨D, sub, card, top⟩ := ih (U.erase b) (by rw [card_erase_of_mem hb]; omega)
    have fresh : b ∉ D := fun h => (mem_erase.mp (sub h)).1 rfl
    refine ⟨insert b D, insert_subset hb (sub.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem fresh, card], ?_⟩
    intro i hi j hj hj'
    simp only [mem_insert, not_or] at hj'
    rcases mem_insert.mp hi with rfl | h
    · exact high j hj
    · exact top i h j (mem_erase.mpr ⟨hj'.1, hj⟩) hj'.2

end AgriLib.Risk
