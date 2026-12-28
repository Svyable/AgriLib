-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.GrainCapacity
import Mathlib.Tactic.NormNum

public section
namespace AgriLibTest.GrainCapacity
open AgriLib.SeasonsStorage

/-- Half remains, deliver two, then receive nine. Both endpoints are tight. -/
theorem interval (s : ℝ) :
    fitsStore 10 [(1/2,0,2),(1,9,0)] s ↔ 4 ≤ s ∧ s ≤ 6 := by
  rw [fitsStore_iff _ (by simp)]
  norm_num [openingReserve, stockShortfall, openingCeiling, max_def, min_def]

theorem impossible : ¬ ∃ s, fitsStore 8 [(1/2,0,2),(1,9,0)] s := by
  rw [exists_fitsStore_iff _ (by simp)]
  norm_num [openingReserve, stockShortfall, openingCeiling, max_def, min_def]

theorem tight (s : ℝ) :
    fitsStore 9 [(1/2,0,2),(1,9,0)] s ↔ s = 4 := by
  have h := minimum_store_unique [(1/2,0,2),(1,9,0)] (by simp) s
  norm_num [openingReserve, stockShortfall, peakStock, stockAfterFlow, retainedStock, max_def] at h
  exact h

end AgriLibTest.GrainCapacity
