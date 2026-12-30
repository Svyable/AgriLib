-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.HarvestPlan
import Mathlib.Tactic.NormNum

public section
namespace AgriLibTest.HarvestPlan
open AgriLib.Yield

/-- A065. On five hectares the 21.6 tonne target requires six input units per hectare. -/
theorem desk_threshold (f : ℝ) (hf : 0 ≤ f) :
    108 / 5 ≤ marketableOutput
      (limitingFactorYield (saturatingFertilizerYield 10 f 4) 7 8) 5 (4/5) (1/10) ↔
    6 ≤ f := by
  rw [marketable_target_iff (p := 10) (k := 4) (a := 5) (g := 4/5) (l := 1/10)
    7 8 (108/5) (by norm_num) (by norm_num) hf (by norm_num [saleFactor])]
  norm_num [saleFactor]

/-- A065. At four units per hectare the desk example sells exactly 18 tonnes. -/
theorem desk_harvest :
    marketableOutput (limitingFactorYield (saturatingFertilizerYield 10 4 4) 7 8)
      5 (4/5) (1/10) = 18 := by
  norm_num [marketableOutput, limitingFactorYield, saturatingFertilizerYield, min_def]

/-- A065. No gross production covers a positive contract under total loss. -/
theorem lost_crop (z a g : ℝ) : ¬ 1 ≤ marketableOutput z a g 1 := by
  rw [zero_factor_iff (a := a) (g := g) (l := 1) (by simp [saleFactor])]
  norm_num

end AgriLibTest.HarvestPlan
