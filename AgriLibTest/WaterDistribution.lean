-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.WaterDistribution
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! Two farms, volumes in arbitrary common units. -/

@[expose] public section

namespace AgriLibTest.WaterDistribution

open AgriLib.WaterIrrigation
open scoped BigOperators

noncomputable def target : Fin 2 → ℝ := ![2, 2]

theorem balanced_but_short :
    (∑ i, target i) = (∑ i : Fin 2, (![3, 1] : Fin 2 → ℝ) i) ∧
    allocationDeficit target ![3, 1] = 1 := by
  norm_num [allocationDeficit, target, Fin.sum_univ_two, max_def]

theorem half_uniformity : uniformityCoefficient ![1, 3] target = 1 / 2 := by
  norm_num [uniformityCoefficient, target, Fin.sum_univ_two, abs_of_neg, abs_of_pos]

theorem exact_delivery : uniformityCoefficient target target = 1 :=
  (uniformityCoefficient_eq_one_iff target target
    (by norm_num [target, Fin.sum_univ_two])).mpr fun _ => rfl

theorem severe_excess : uniformityCoefficient ![8, 8] target = -2 ∧
    allocationDeficit target ![8, 8] = 0 := by
  norm_num [uniformityCoefficient, allocationDeficit, target, Fin.sum_univ_two,
    max_def, abs_of_pos]

theorem drought_and_misdirection :
    allocationDeficit target ![3, 0] = 2 ∧ allocationDeficit target ![3/2, 3/2] = 1 ∧
    uniformityCoefficient ![3, 0] target = 1 / 4 ∧
    uniformityCoefficient ![3/2, 3/2] target = 3 / 4 := by
  norm_num [allocationDeficit, uniformityCoefficient, target, Fin.sum_univ_two,
    max_def, abs_of_neg, abs_of_pos]

end AgriLibTest.WaterDistribution
