-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.DownsideReport
import Mathlib.Tactic.NormNum

open AgriLib.Risk
namespace AgriLibTest

/-- Both scenarios together meet the target. Pooling misses the entire downside. -/
public theorem pooling_misses_all :
    let w := fun _ : Bool => (1/2 : ℝ)
    let x := fun i : Bool => if i = false then (0 : ℝ) else 4
    downsideExposure w x 2 = 1 ∧ pooledDownside w x 2 (fun _ => ()) = 0 := by
  norm_num [downsideExposure, pooledDownside, Fintype.univ_bool, Fintype.univ_unit, Finset.sum_filter, max_def]

/-- A zero-weight failed harvest does not spoil the certificate. -/
public theorem zero_weight_failure :
    downsideExposure (fun i : Bool => if i = false then 0 else 1)
      (fun i => if i = false then 0 else 2) 2 = 0 := by
  norm_num [downsideExposure, Fintype.univ_bool, Fintype.univ_unit, max_def]

/-- Testing only the endpoints of [0,4] accepts this report even though
the midpoint loses one unit. Clipping to [2,2] also merges both yields. -/
public theorem endpoints_miss_loss :
    let w := fun _ : Bool => (1/2 : ℝ)
    let x := fun i : Bool => if i = false then (0 : ℝ) else 4
    let r := fun _ : Bool => ()
    pooledDownside w x 0 r = downsideExposure w x 0 ∧
    pooledDownside w x 4 r = downsideExposure w x 4 ∧
    max 2 (min 2 (x false)) = max 2 (min 2 (x true)) ∧
    pooledDownside w x 2 r < downsideExposure w x 2 := by
  norm_num [downsideExposure, pooledDownside, Fintype.univ_bool, Fintype.univ_unit,
    Finset.sum_filter, max_def, min_def]

end AgriLibTest
