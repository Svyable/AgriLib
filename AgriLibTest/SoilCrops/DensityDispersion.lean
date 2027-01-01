-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.SoilCrops.DensityDispersion
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

@[expose] public section
namespace AgriLibTest.SoilCrops.DensityDispersion

open AgriLib.SoilCrops
open scoped BigOperators

/-- Unequal core volume means equal sample count is the wrong weighting. -/
theorem unequal_cores :
    pooledDensity (![1, 9] : Fin 2 → ℝ) ![1, 3] = 5 / 2 ∧
      densityDispersion (![1, 9] : Fin 2 → ℝ) ![1, 3] = 3 ∧
      densityLoss (![1, 9] : Fin 2 → ℝ) ![1, 3] 2 = 4 := by
  norm_num [pooledDensity, densityDispersion, densityLoss, bulkDensity, Fin.sum_univ_two]

/-- Different dry masses can nevertheless have identical densities. -/
theorem homogeneous_cores :
    densityDispersion (![2, 6] : Fin 2 → ℝ) ![1, 3] = 0 := by
  norm_num [pooledDensity, densityDispersion, densityLoss, bulkDensity, Fin.sum_univ_two]

/-- Excluding zero volume is essential: totalized division could hide its mass. -/
theorem zero_volume_falsifier :
    pooledDensity (![1, 9] : Fin 2 → ℝ) ![0, 3] ≠
      AgriLib.Risk.meanReturn (![0, 1] : Fin 2 → ℝ)
        (fun i => bulkDensity ((![1, 9] : Fin 2 → ℝ) i) ((![0, 3] : Fin 2 → ℝ) i)) := by
  norm_num [pooledDensity, bulkDensity, AgriLib.Risk.meanReturn, Fin.sum_univ_two]

/-- Native pairwise and normalized-variance conclusions for the unequal-core fixture. -/
theorem unequal_pairwise_and_variance :
    (∑ i : Fin 2, ∑ j : Fin 2, (![1, 3] : Fin 2 → ℝ) i *
      (![1, 3] : Fin 2 → ℝ) j *
      (bulkDensity ((![1, 9] : Fin 2 → ℝ) i) ((![1, 3] : Fin 2 → ℝ) i) -
        bulkDensity ((![1, 9] : Fin 2 → ℝ) j) ((![1, 3] : Fin 2 → ℝ) j)) ^ 2) = 24 ∧
      AgriLib.Risk.returnVariance (![1 / 4, 3 / 4] : Fin 2 → ℝ) ![1, 3] = 3 / 4 := by
  norm_num [bulkDensity, AgriLib.Risk.returnVariance, AgriLib.Risk.meanReturn,
    Fin.sum_univ_two]

end AgriLibTest.SoilCrops.DensityDispersion
