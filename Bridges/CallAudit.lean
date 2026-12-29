-- SPDX-License-Identifier: 0BSD
-- Include the three Mathlib roots needed by the pinned FinDist sources
-- in the existing Bridges/*.lean cache scan.
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Order.Monovary
import Mathlib.Tactic.NormNum
import Bridges.CompressedCall

open AgriLib.Option MathEconLib.Probability

/-- At the forward strike, pricing only the mean misses the entire premium. -/
theorem mean_misses_call :
    let p : FinDist Bool := ⟨fun _ => 1/2, by intro i; norm_num,
      by norm_num [Fintype.univ_bool]⟩
    let x := fun i : Bool => if i then (120 : ℝ) else 80
    call x p 100 = 10 ∧ compressed x (fun _ => ()) p 100 = 0 := by
  norm_num [call, FinDist.expect, FinDist.pmf, compressed, Fintype.univ_bool,
    Fintype.univ_unit, Finset.sum_filter, max_def]

#print axioms AgriLib.Risk.packing_cover
#print axioms AgriLib.Risk.minimum_report
#print axioms AgriLib.Risk.packing_lower
#print axioms AgriLib.Risk.minimum_downside_report
#print axioms AgriLib.Option.call_gap
#print axioms AgriLib.Option.compressed_le_call
#print axioms AgriLib.Option.call_error_iff
#print axioms AgriLib.Option.minimum_call_report
#print axioms mean_misses_call
