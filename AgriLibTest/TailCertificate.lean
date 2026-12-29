-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.TailCertificate
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
namespace AgriLibTest.TailCertificate
open AgriLib.Risk

def loss (i : Bool) : ℝ := if i then 8 else 2
def weight (_ : Bool) : ℝ := 1/2
def takeMass (i : Bool) : ℝ := if i then 1/2 else 1/4

/-- Crop losses of 2 and 8 with equal weights. No whole event has mass 3/4.
The unique optimum is 2 and the tail average is 6. -/
theorem fractional (t : ℝ) :
    (∀ v, tailRiskAtThreshold weight loss (3/4) t ≤
      tailRiskAtThreshold weight loss (3/4) v) ↔ t = 2 := by
  rw [tail_min_iff (q := takeMass) loss t 2 (by norm_num)
    (by intro i; cases i <;> norm_num [takeMass])
    (by intro i; cases i <;> norm_num [weight, takeMass])
    (by norm_num [Fintype.sum_bool, takeMass])
    (by intro i; cases i <;> norm_num [weight, takeMass, loss])]
  constructor
  · intro h
    have e := h false
    norm_num [takeMass, weight, loss] at e
    apply le_antisymm <;> linarith
  · rintro rfl i
    cases i <;> norm_num [weight, takeMass, loss]

theorem value : tailRiskAtThreshold weight loss (3/4) 2 = 6 := by
  norm_num [tailRiskAtThreshold, Fintype.sum_bool, weight, loss]

theorem constant_loss (x : ℝ) :
    tailRiskAtThreshold weight (fun _ => x) (3/4) x = x := by
  simp [tailRiskAtThreshold]

theorem oversized :
    tailRiskAtThreshold weight loss 2 0 < meanReturn weight loss := by
  norm_num [tailRiskAtThreshold, meanReturn, Fintype.sum_bool, weight, loss]

end AgriLibTest.TailCertificate
