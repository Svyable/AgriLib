-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.GrainReserve
import Mathlib.Tactic.Linarith

/-! A fixed delivery plan without disposal. Capacity applies at the opening
and after each delivery. Fresh harvest can go directly to delivery. -/

@[expose] public section
namespace AgriLib.SeasonsStorage

/-- Largest boundary stock, including the initial inventory. -/
noncomputable def peakStock : List (ℝ × ℝ × ℝ) → ℝ → ℝ
  | [], s => s
  | (r,h,w) :: rows, s => max s (peakStock rows (stockAfterFlow s r h w))

/-- Upper bound from all future capacity constraints. A negative result is meaningful. -/
noncomputable def openingCeiling (C : ℝ) : List (ℝ × ℝ × ℝ) → ℝ
  | [] => C
  | (r,h,w) :: rows => min C ((openingCeiling C rows + w - h) / r)

/-- No shortages and no boundary overflow. -/
def fitsStore (C : ℝ) (rows : List (ℝ × ℝ × ℝ)) (s : ℝ) : Prop :=
  coversSchedule rows s ∧ peakStock rows s ≤ C

variable (rows : List (ℝ × ℝ × ℝ)) (hr : ∀ row ∈ rows, 0 < row.1)
include hr

theorem peakStock_le_iff (C s : ℝ) :
    peakStock rows s ≤ C ↔ s ≤ openingCeiling C rows := by
  induction rows generalizing s with
  | nil => simp [peakStock, openingCeiling]
  | cons row rows ih =>
    obtain ⟨r,h,w⟩ := row
    have hp : 0 < r := hr _ List.mem_cons_self
    rw [peakStock, max_le_iff, openingCeiling, le_min_iff,
      ih (fun x hx => hr x (List.mem_cons_of_mem _ hx)), le_div_iff₀ hp,
      stockAfterFlow, retainedStock]
    exact and_congr_right fun _ => by constructor <;> intro a <;> linarith

theorem fitsStore_iff (C s : ℝ) :
    fitsStore C rows s ↔ openingReserve rows ≤ s ∧ s ≤ openingCeiling C rows :=
  and_congr (coversSchedule_iff rows hr s) (peakStock_le_iff rows hr C s)

theorem exists_fitsStore_iff (C : ℝ) :
    (∃ s, fitsStore C rows s) ↔ openingReserve rows ≤ openingCeiling C rows := by
  simp only [fitsStore_iff rows hr]
  exact ⟨fun ⟨_,hl,hu⟩ => hl.trans hu, fun h => ⟨_,le_rfl,h⟩⟩

theorem peakStock_strictMono : StrictMono (peakStock rows) := by
  induction rows with
  | nil => exact fun _ _ h => h
  | cons row rows ih =>
    obtain ⟨r,h,w⟩ := row
    have hp : 0 < r := hr _ List.mem_cons_self
    intro a b hab
    rw [peakStock, peakStock]
    have step : stockAfterFlow a r h w < stockAfterFlow b r h w :=
      sub_lt_sub_right (add_lt_add_left (mul_lt_mul_of_pos_right hab hp) h) w
    exact max_lt (lt_of_lt_of_le hab (le_max_left _ _))
      (lt_of_lt_of_le (ih (fun x hx => hr x (List.mem_cons_of_mem _ hx)) step) (le_max_right _ _))

theorem minimum_store :
    IsLeast {C | ∃ s, fitsStore C rows s} (peakStock rows (openingReserve rows)) := by
  refine ⟨⟨_, (openingReserve_least rows hr).1, le_rfl⟩, ?_⟩
  rintro C ⟨s,hs,hC⟩
  exact ((peakStock_strictMono rows hr).monotone ((coversSchedule_iff rows hr s).1 hs)).trans hC

theorem minimum_store_unique (s : ℝ) :
    fitsStore (peakStock rows (openingReserve rows)) rows s ↔ s = openingReserve rows := by
  rw [fitsStore, coversSchedule_iff rows hr, (peakStock_strictMono rows hr).le_iff_le]
  exact ⟨fun h => le_antisymm h.2 h.1, by rintro rfl; exact ⟨le_rfl,le_rfl⟩⟩

end AgriLib.SeasonsStorage
