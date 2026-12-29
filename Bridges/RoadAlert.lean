-- SPDX-License-Identifier: 0BSD
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
namespace AgriLib.RoadAlert

/-- Scenario masses within one message. Full harvest, short with road open,
short with road closed. Advance freight is paid even on surplus. -/
def score (full road shut freight late localPrice : ℝ) :=
  road * late + shut * localPrice - (full + road + shut) * freight

def bill (full road shut freight late localPrice D x : ℝ) :=
  full * (freight*x) + road * (freight*x + late*(D-x)) +
  shut * (freight*x + localPrice*(D-x))

theorem reduction (f r s c l p D x : ℝ) :
    bill f r s c l p D 0 - bill f r s c l p D x = score f r s c l p * x := by
  unfold bill score
  ring

def send (D a : ℝ) := if 0 < a then D else 0

theorem best {D : ℝ} (h : 0 ≤ D) (a : ℝ) :
    0 ≤ send D a ∧ send D a ≤ D ∧ a * send D a = max 0 a * D ∧
    ∀ x : ℝ, 0 ≤ x → x ≤ D → a * x ≤ max 0 a * D := by
  rcases le_or_gt a 0 with ha|ha
  · rw [send, ite_eq_right (not_lt.mpr ha), max_eq_left ha, zero_mul, mul_zero]
    exact ⟨le_rfl,h,rfl,fun _ hx _ => mul_nonpos_of_nonpos_of_nonneg ha hx⟩
  · rw [send, ite_eq_left ha, max_eq_right ha.le]
    exact ⟨h,le_rfl,rfl,fun _ _ hx => mul_le_mul_of_nonneg_left hx ha.le⟩

def value (D a b : ℝ) := (max 0 a + max 0 b - max 0 (a+b)) * D

theorem exact_split {D : ℝ} (h : 0 ≤ D) (a b : ℝ) :
    a * send D a + b * send D b - (a+b) * send D (a+b) = value D a b := by
  rw [(best h a).2.2.1,(best h b).2.2.1,(best h (a+b)).2.2.1,value]
  ring

theorem strict {D a b : ℝ} (h : 0 < D) :
    0 < value D a b ↔ (a < 0 ∧ 0 < b) ∨ (b < 0 ∧ 0 < a) := by
  rw [value, mul_pos_iff_of_pos_right h]
  grind

/-- Ten tonnes. Alert masses (0.05,0.05,0.20), quiet (0.45,0.20,0.05).
$4 early, $5 late, $15 local. -/
theorem example_value :
    value 10 (score (5/100) (5/100) (20/100) 4 5 15)
      (score (45/100) (20/100) (5/100) 4 5 15) = 21/2 := by
  norm_num [value, score]

theorem useless : value 10 2 1 = 0 := by norm_num [value]
end AgriLib.RoadAlert
