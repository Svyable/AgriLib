-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.SeasonsStorage
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Minimum opening inventory with loss before harvest and withdrawal.
A row is (retained fraction, fresh harvest, promised withdrawal).
Physical applications take fractions at most one and nonnegative flows.
The inverse needs only strictly positive retention. -/

@[expose] public section
namespace AgriLib.SeasonsStorage

theorem stockAfterFlow_nonneg_iff (s r h w : ℝ) :
    0 ≤ stockAfterFlow s r h w ↔ w ≤ retainedStock s r + h :=
  sub_nonneg

theorem stockAfterFlow_conservation (s r h w : ℝ) :
    stockAfterFlow s r h w + w + storageLoss s r = s + h := by
  unfold stockAfterFlow retainedStock storageLoss
  ring

/-- Check every opening and the final balance. No borrowing against later harvests. -/
def coversSchedule : List (ℝ × ℝ × ℝ) → ℝ → Prop
  | [], s => 0 ≤ s
  | (r,h,w) :: rows, s => 0 ≤ s ∧ coversSchedule rows (stockAfterFlow s r h w)

/-- Backward requirement, clipping at zero at every date. -/
noncomputable def openingReserve : List (ℝ × ℝ × ℝ) → ℝ
  | [] => 0
  | (r,h,w) :: rows => stockShortfall h (w + openingReserve rows) / r

theorem coversSchedule_iff (rows : List (ℝ × ℝ × ℝ))
    (hr : ∀ row ∈ rows, 0 < row.1) (s : ℝ) :
    coversSchedule rows s ↔ openingReserve rows ≤ s := by
  induction rows generalizing s with
  | nil => simp [coversSchedule, openingReserve]
  | cons row rows ih =>
    obtain ⟨r,h,w⟩ := row
    have hp : 0 < r := hr _ List.mem_cons_self
    rw [coversSchedule, openingReserve, ih (fun x hx => hr x (List.mem_cons_of_mem _ hx)),
      div_le_iff₀ hp, stockShortfall, max_le_iff, stockAfterFlow, retainedStock]
    exact and_congr (mul_nonneg_iff_of_pos_right hp).symm (by constructor <;> intro a <;> linarith)

theorem openingReserve_least (rows : List (ℝ × ℝ × ℝ))
    (hr : ∀ row ∈ rows, 0 < row.1) :
    IsLeast {s | coversSchedule rows s} (openingReserve rows) :=
  ⟨(coversSchedule_iff rows hr _).2 le_rfl, fun s hs => (coversSchedule_iff rows hr s).1 hs⟩

end AgriLib.SeasonsStorage
