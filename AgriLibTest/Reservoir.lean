-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.Reservoir
import Mathlib.Tactic.NormNum

/-! A028 and exact sizing regressions. All volumes are hypothetical cubic metres. -/
@[expose] public noncomputable section
namespace AgriLibTest.Reservoir
open AgriLib.WaterIrrigation
open AgriLib.WaterIrrigation.Drought

theorem release_limit (q : ℝ) :
    (4 : ℝ) ≤ 10 + 2 - 1 - q ↔ q ≤ 7 := by
  rw [← safeReservoirRelease_iff 10 2 4 1 q (by norm_num)]
  norm_num [safeReservoirRelease, max_def]

theorem clipped_but_impossible :
    safeReservoirRelease 1 0 2 0 = 0 ∧
      (∀ q : ℝ, 0 ≤ q → 1 + 0 - 0 - q < 2) ∧
      (2 : ℝ) ≤ 1 + 0 - 0 - (-1) := by
  refine ⟨?_, fun q hq => no_safe_release 1 0 2 0 q (by norm_num) hq, ?_⟩ <;>
    norm_num [safeReservoirRelease, max_def]

/-- A refill of 12 separates the opening draw from a two-date dry stretch. -/
def calendar : List Day := [⟨2, 5, 1⟩, ⟨-12, -12, 1⟩, ⟨3, 8, 1⟩, ⟨4, 7, 1⟩]

theorem independent_bounds (C s : ℝ) :
    Serves C calendar 1 s ↔ 5 ≤ s ∧ s ≤ C ∧ 12 ≤ C := by
  rw [serves_iff]
  norm_num [calendar, tank, need, max_def]

theorem binding_window : Window calendar 1 12 := by
  have hw : Window calendar 1 (tank calendar 1) := (worst_window calendar 1).1
  have h : tank calendar 1 = 12 := by norm_num [calendar, tank, need, max_def]
  rwa [h] at hw

theorem overfilling_cannot_repair : ¬ ∃ s, Serves 11 calendar 1 s := by
  rintro ⟨s, hs⟩
  have h := ((independent_bounds 11 s).1 hs).2.2
  norm_num at h

/-- The nominal tank is 7. One shock raises it to 12. Two require 15. -/
theorem budget_curve :
    tank calendar 0 = 7 ∧ tank calendar 1 = 12 ∧ tank calendar 2 = 15 := by
  norm_num [calendar, tank, need, max_def]

/-- Two smaller shocks beat spending the whole budget on one larger shock. -/
theorem unequal_costs :
    need [⟨0, 9, 2⟩, ⟨0, 6, 1⟩, ⟨0, 5, 1⟩] 2 = 11 := by
  norm_num [need, max_def]

theorem zero_cost_stress : tank [⟨-1, 3, 0⟩] 0 = 3 := by
  norm_num [tank, need, max_def]

end AgriLibTest.Reservoir
