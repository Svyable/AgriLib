-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.RobustTail
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Two hazards require opposite actions. At the old cutoff every excess is zero,
yet a perfect warning saves six units by making a lower threshold viable.
-/
@[expose] public noncomputable section
namespace AgriLibTest.RobustTail
open AgriLib.Risk

def cap (_ : Bool) : ℝ := 3/4
def loss (i a : Bool) : ℝ := if i = a then 2 else 8
def blind (_ : Bool) : Bool := false

theorem high_cut (r : Bool → Bool) : reportCurve cap (1/2) loss r 8 = 8 := by
  obtain ⟨π, he⟩ := (reportCurve_exact cap (1/2) loss r 8 (by norm_num)).2
  rw [he]
  have z (i a : Bool) : max 0 (loss i a - 8) = 0 := by
    cases i <;> cases a <;> norm_num [loss]
  simp [tailRiskAtThreshold, z]

theorem blind_low : reportCurve cap (1/2) loss blind 2 = 11 := by
  obtain ⟨π, he⟩ := (reportCurve_exact cap (1/2) loss blind 2 (by norm_num)).2
  rw [he]
  unfold blind
  cases h : π false <;> norm_num [tailRiskAtThreshold, Fintype.sum_bool, loss, cap, h]

theorem informed_low : reportCurve cap (1/2) loss id 2 = 2 := by
  obtain ⟨h, ⟨π, he⟩⟩ := reportCurve_exact cap (1/2) loss id 2 (by norm_num)
  apply le_antisymm
  · exact (h id).trans (by norm_num [tailRiskAtThreshold, Fintype.sum_bool, loss])
  · rw [he]
    cases h₁ : π true <;> cases h₂ : π false <;>
      norm_num [tailRiskAtThreshold, Fintype.sum_bool, loss, cap, h₁, h₂]

private theorem value (r : Bool → Bool) (v : ℝ)
    (h : reportCurve cap (1/2) loss r 2 = v) :
    reportValue cap (1/2) loss r = min 8 v := by
  let f := fun z : Bool × Bool => reportCurve cap (1/2) loss r (loss z.1 z.2)
  unfold reportValue
  apply le_antisymm
  · apply le_min
    · exact (Finset.inf'_le f (Finset.mem_univ (true, false))).trans_eq (high_cut r)
    · exact (Finset.inf'_le f (Finset.mem_univ (true, true))).trans_eq h
  · apply Finset.le_inf'
    rintro ⟨i, a⟩ _
    change min 8 v ≤ reportCurve cap (1/2) loss r (loss i a)
    unfold loss
    split
    · rw [h]; exact min_le_right _ _
    · rw [high_cut]; exact min_le_left _ _

/-- Holding the threshold fixed can miss the entire information value. -/
theorem retuning :
    reportCurve cap (1/2) loss blind 8 = reportCurve cap (1/2) loss id 8 ∧
    reportValue cap (1/2) loss blind = 8 ∧ reportValue cap (1/2) loss id = 2 := by
  rw [high_cut, high_cut, value blind 11 blind_low, value id 2 informed_low]
  norm_num

/-- Six is the inclusive break-even price, tested against all capped laws. -/
theorem warning_fee (fee : ℝ) :
    fee ≤ 6 ↔ ∃ π : Bool → Bool, ∀ p, CappedLaw cap p →
      fee + tailMean p (fun i => loss i (π i)) (1/2) ≤ 8 := by
  have h := (information_value cap (1/2) loss blind id blind (fun _ => rfl)
    (by intro i; norm_num [cap]) (by norm_num [Fintype.sum_bool, cap])
    (by norm_num) (by norm_num)).2 fee
  norm_num [retuning.2.1, retuning.2.2] at h
  exact h

end AgriLibTest.RobustTail
