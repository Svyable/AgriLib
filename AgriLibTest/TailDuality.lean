-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.TailDuality
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace AgriLibTest.TailDuality
open AgriLib.Risk

/- Two farms tie at 2 with weights 1/6 and 1/3. The severe loss 8 has
weight 1/2. A reported extreme loss of 99 has weight zero. -/
def loss (i : Bool × Bool) : ℝ := if i.1 then (if i.2 then 99 else 8) else 2
def weight (i : Bool × Bool) : ℝ :=
  if i.1 then (if i.2 then 0 else 1/2) else (if i.2 then 1/3 else 1/6)

private theorem nonneg (i : Bool × Bool) : 0 ≤ weight i := by
  rcases i with ⟨a, b⟩
  cases a <;> cases b <;> norm_num [weight]

private theorem total : ∑ i, weight i = 1 := by
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, weight]

/-- The zero-weight outlier cannot move the cutoff. -/
theorem cutoff : tailCut weight loss (3/4) = 2 := by
  have h := tailCut_bounds weight loss (3/4) (by norm_num) (by rw [total]; norm_num)
  generalize tailCut weight loss (3/4) = t at *
  rcases lt_trichotomy t 2 with a | a | a
  · have b : t < 8 := by linarith
    norm_num [massAbove, Fintype.sum_prod_type, Fintype.sum_bool, loss, weight, a, b] at h
  · exact a
  · have e := h.2
    norm_num [massAtLeast, Fintype.sum_prod_type, Fintype.sum_bool, loss, weight, a.not_ge] at e
    split at e <;> norm_num at e

/-- The two tied scenarios are each charged half their weight. -/
theorem tied_split :
    let q := tailFill weight loss (3/4) (tailCut weight loss (3/4))
    q (false, false) = 1/12 ∧ q (false, true) = 1/6 ∧
      q (true, false) = 1/2 ∧ q (true, true) = 0 ∧ meanReturn q loss / (3/4) = 6 := by
  norm_num [cutoff, tailFill, massAbove, massAtLeast, weight, loss, meanReturn,
    Fintype.sum_prod_type, Fintype.sum_bool]

/-- Half the mass sits above the entire gap. Every point of the closed gap works. -/
theorem flat (t : ℝ) (ha : 2 ≤ t) (hb : t ≤ 8) :
    ∀ u, tailRiskAtThreshold weight loss (1/2) t ≤ tailRiskAtThreshold weight loss (1/2) u := by
  apply (tail_min_iff_mass weight loss _ t nonneg (by norm_num) (by rw [total]; norm_num)).mpr
  constructor
  · norm_num [massAbove, Fintype.sum_prod_type, Fintype.sum_bool, loss, weight, ha.not_gt]
    split <;> norm_num
  · norm_num [massAtLeast, Fintype.sum_prod_type, Fintype.sum_bool, loss, weight, hb]
    split <;> norm_num

/-- At full mass the actual mean is attained, including the zero-weight outlier. -/
theorem full_mass : tailRiskAtThreshold weight loss 1 (tailCut weight loss 1) =
    meanReturn weight loss := by
  obtain ⟨_, _, _, _, h, _⟩ := tail_duality weight loss 1 nonneg (by norm_num) total.ge
  refine le_antisymm ((h 2).trans ?_) (mean_le_tail loss _ zero_lt_one le_rfl nonneg total)
  norm_num [tailRiskAtThreshold, meanReturn, Fintype.sum_prod_type, Fintype.sum_bool, weight, loss]

end AgriLibTest.TailDuality
