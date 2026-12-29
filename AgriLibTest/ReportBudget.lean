-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.OptimalReporting
import Mathlib.Tactic.NormNum

namespace AgriLibTest
open AgriLib.Risk

/-- The first label wins by value and by value per fee. Buying it leaves
one unit idle. The other two together recover eight. -/
public theorem both_greedy_rules_fail :
    let v : Option Bool → ℝ := fun b => if b = none then 7 else 4
    let c : Option Bool → ℝ := fun b => if b = none then 3 else 2
    v none > v (some true) ∧ v none / c none > v (some true) / c (some true) ∧
    budgetValue v c [some true, some false] (4 - c none) = 0 ∧
    budgetValue v c [none, some true, some false] 4 = 8 := by
  norm_num [budgetValue, max_def]

/-- Free observations remain useful even at zero budget. -/
public theorem free_at_zero :
    budgetValue (fun _ : Bool => 3) (fun b => if b then 0 else 2) [false,true] 0 = 3 := by
  norm_num [budgetValue, max_def]

end AgriLibTest
