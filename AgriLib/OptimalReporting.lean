-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.ReportSelection
public import AgriLib.ReportBudget
import Mathlib.Tactic.Linarith

/-! # Exact value of advance reporting purchases at one fixed target -/
@[expose] public noncomputable section
namespace AgriLib.Risk
open Finset
variable {S B : Type*} [Fintype S] [Fintype B] [DecidableEq B]
  (w x : S → ℝ) (t : ℝ) (r : S → B) (c : B → ℝ) (K : ℝ)

/-- The recovery frontier, relative to the unrefined report. -/
def recovery := budgetValue (cancelled w x t r) c univ.toList K

/-- A single ex ante purchase attains the frontier with one flag per scenario. -/
theorem recovery_attained (hw : ∀ i, 0 ≤ w i) (hc : ∀ b, 0 ≤ c b) (hK : 0 ≤ K) :
    ∃ A : Finset B, ∑ b ∈ A, c b ≤ K ∧ Admissible r A (flag x t r A) ∧
      pooledDownside w x t (fun i => (r i, flag x t r A i)) - pooledDownside w x t r =
        recovery w x t r c K := by
  obtain ⟨A, _, cost, val⟩ :=
    (budget_optimal (cancelled w x t r) c hc univ.toList (nodup_toList _) K hK).1
  exact ⟨A, cost, flag_admissible x t r A, (flag_gain w x t r A hw).trans val⟩

/-- The same upper bound applies to every affordable finite refinement. -/
theorem recovery_bound (hw : ∀ i, 0 ≤ w i) (hc : ∀ b, 0 ≤ c b) (hK : 0 ≤ K)
    (A : Finset B) (cost : ∑ b ∈ A, c b ≤ K)
    {Y : Type*} [Fintype Y] [DecidableEq Y] (msg : S → Y) (ha : Admissible r A msg) :
    pooledDownside w x t (fun i => (r i, msg i)) - pooledDownside w x t r ≤
      recovery w x t r c K := by
  apply (gain_le w x t r A hw msg ha).trans
  exact (budget_optimal (cancelled w x t r) c hc univ.toList (nodup_toList _) K hK).2
    A (by simp) cost

/-- A k-largest set exists and every such set attains the unit-fee frontier.
For a budget larger than the number of labels take k equal to that number. -/
theorem unit_fee_value (hw : ∀ i, 0 ≤ w i) (k : ℕ) (hk : k ≤ Fintype.card B) :
    let v := cancelled w x t r
    let top := fun A : Finset B => A.card = k ∧ ∀ i ∈ A, ∀ j ∉ A, v j ≤ v i
    (∃ A, top A) ∧ ∀ A, top A →
      recovery w x t r (fun _ => 1) k = ∑ b ∈ A, v b := by
  intro v top
  constructor
  · obtain ⟨A, _, card, high⟩ := top_exists v univ k (by simpa)
    exact ⟨A, card, fun i hi j hj => high i hi j (mem_univ j) hj⟩
  · rintro A ⟨card, high⟩
    have h := budget_optimal v (fun _ => 1) (fun _ => zero_le_one) univ.toList
      (nodup_toList _) k (Nat.cast_nonneg _)
    obtain ⟨D, _, cost, val⟩ := h.1
    apply le_antisymm
    · unfold recovery
      change budgetValue v _ _ _ ≤ _
      rw [← val]
      apply top_dominates v (cancelled_nonneg w x t r hw) A high
      rw [card]
      simpa using cost
    · exact h.2 A (by simp) (by simp [card])

end AgriLib.Risk
