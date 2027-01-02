-- SPDX-License-Identifier: 0BSD
module
public import AgriLib.WaterDistribution
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Field caps and an optional water budget

Unused water may be retained. Each field's independent delivery ceiling
limits its useful demand. The district needs only two totals to test a
shortage target, even if every field is dry or the district is empty.
-/
@[expose] public section
namespace AgriLib.WaterIrrigation
open Finset
variable {F : Type*} [Fintype F]

/-- A feasible allocation attaining the smaller of supply and useful demand. -/
theorem capped_delivery (n c : F → ℝ) (s : ℝ) (hn : ∀ i, 0 ≤ n i)
    (hc : ∀ i, 0 ≤ c i) (hs : 0 ≤ s) :
    ∃ x : F → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ min (n i) (c i)) ∧
      (∑ i, x i) = min s (∑ i, min (n i) (c i)) := by
  let u := fun i => min (n i) (c i)
  have hu : ∀ i, 0 ≤ u i := fun i => le_min (hn i) (hc i)
  rcases le_or_gt (∑ i, u i) s with h | h
  · exact ⟨u, fun i => ⟨hu i, le_rfl⟩, (min_eq_right h).symm⟩
  · have hp := hs.trans_lt h
    obtain ⟨hx, he, _, _⟩ := proportional_delivery u hu hp s hs
    refine ⟨fun i => s / (∑ j, u j) * u i, fun i => ⟨hx i, ?_⟩,
      he.trans (min_eq_left h.le).symm⟩
    exact mul_le_of_le_one_left (hu i) ((div_le_iff₀ hp).mpr (by simpa using h.le))

/-- A shortage target passes exactly the district supply and field-cap tests. -/
theorem capped_deficit_iff (n c : F → ℝ) (s b : ℝ) (hn : ∀ i, 0 ≤ n i)
    (hc : ∀ i, 0 ≤ c i) (hs : 0 ≤ s) :
    (∃ x : F → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ c i) ∧ (∑ i, x i) ≤ s ∧
      allocationDeficit n x ≤ b) ↔
    (∑ i, n i) - s ≤ b ∧ (∑ i, max 0 (n i - c i)) ≤ b := by
  have loss : (∑ i, max 0 (n i - c i)) =
      (∑ i, n i) - ∑ i, min (n i) (c i) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by grind
  constructor
  · rintro ⟨x, hx, hsum, hb⟩
    refine ⟨(sub_le_sub_left hsum _).trans
      ((le_max_right _ _).trans ((allocationDeficit_ge_gap n x).trans hb)), ?_⟩
    exact le_trans (sum_le_sum fun i _ =>
      max_le_max le_rfl (sub_le_sub_left (hx i).2 _)) hb
  · rintro ⟨hsup, hcap⟩
    rw [loss] at hcap
    obtain ⟨x, hx, hsum⟩ := capped_delivery n c s hn hc hs
    refine ⟨x, fun i => ⟨(hx i).1, (hx i).2.trans (min_le_right _ _)⟩,
      hsum.le.trans (min_le_left _ _), ?_⟩
    calc
      allocationDeficit n x = (∑ i, n i) - ∑ i, x i := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun i _ => max_eq_right
          (sub_nonneg.mpr ((hx i).2.trans (min_le_left _ _)))
      _ ≤ b := by rw [hsum]; grind
end AgriLib.WaterIrrigation
