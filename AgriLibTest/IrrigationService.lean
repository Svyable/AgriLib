-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.IrrigationService
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
namespace AgriLibTest
open AgriLib.WaterIrrigation

/-- Even with a full reservoir a half-efficient gate capped at six cannot
supply more than three units of a four-unit net need. -/
theorem capped_gate (r : ℝ) (hr : 0 ≤ r) :
    (∃ x : Unit → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 6) ∧ (∑ i, x i) ≤ 12 ∧
      allocationDeficit (fun _ => r * 4) (fun i => (1 / 2) * x i) = 0) ↔
      r ≤ 3 / 4 := by
  rw [service_iff (fun _ : Unit => 4) (fun _ => 1 / 2) (fun _ => 6)
    (by intro; norm_num) (by intro; norm_num) hr 12]
  norm_num [grossIrrigationDemand]
  constructor
  · intro h; linarith
  · intro h; constructor <;> linarith

end AgriLibTest
