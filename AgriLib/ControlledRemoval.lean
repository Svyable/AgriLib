-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.GrainReserve
import Mathlib.Tactic.Linarith

/-! After retention, harvest and mandatory delivery, any nonnegative
surplus may leave. Capacity applies to the stock carried across boundaries.
Total removal excludes spoilage, which happens before each harvest. -/

@[expose] public section
namespace AgriLib.SeasonsStorage

/-- A feasible trajectory with given opening stock and total physical removal.
The existential y is the closing stock. The last balance may be positive. -/
def removalPlan (C : ℝ) : List (ℝ × ℝ × ℝ) → ℝ → ℝ → Prop
  | [], s, q => 0 ≤ s ∧ s ≤ C ∧ q = 0
  | (r,h,w) :: xs, s, q => 0 ≤ s ∧ s ≤ C ∧ ∃ y p,
      y ≤ stockAfterFlow s r h w ∧ removalPlan C xs y p ∧ q = stockAfterFlow s r h w - y + p

/-- Maximum of the uncapacitated opening reserves over every suffix. -/
noncomputable def removalCapacity : List (ℝ × ℝ × ℝ) → ℝ
  | [] => 0
  | row :: xs => max (openingReserve (row :: xs)) (removalCapacity xs)

/-- Carry as much as fits, removing only the excess. -/
noncomputable def overflowTotal (C : ℝ) : List (ℝ × ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | (r,h,w) :: xs, s => storageCapacityExcess (stockAfterFlow s r h w) C +
      overflowTotal C xs (min C (stockAfterFlow s r h w))

variable (xs : List (ℝ × ℝ × ℝ))

theorem reserve_le_removalCapacity : openingReserve xs ≤ removalCapacity xs := by
  cases xs with
  | nil => exact le_rfl
  | cons a ys => rw [removalCapacity]; exact le_max_left _ _

theorem removalPlan_bounds {C s q : ℝ} (hp : removalPlan C xs s q) :
    0 ≤ s ∧ s ≤ C ∧ 0 ≤ q := by
  induction xs generalizing s q with
  | nil => rw [removalPlan] at hp; exact ⟨hp.1,hp.2.1,hp.2.2.ge⟩
  | cons a xs ih =>
    obtain ⟨r,h,w⟩ := a
    rw [removalPlan] at hp
    obtain ⟨hs,hc,y,p,hy,ht,rfl⟩ := hp
    exact ⟨hs,hc,add_nonneg (sub_nonneg.mpr hy) (ih ht).2.2⟩

variable (hr : ∀ a ∈ xs, 0 < a.1)
include hr

theorem removalPlan_necessary {C s q : ℝ} (hp : removalPlan C xs s q) :
    openingReserve xs ≤ s ∧ s ≤ C ∧ removalCapacity xs ≤ C := by
  induction xs generalizing s q with
  | nil =>
    rw [removalPlan] at hp
    exact ⟨hp.1,hp.2.1,hp.1.trans hp.2.1⟩
  | cons a xs ih =>
    obtain ⟨r,h,w⟩ := a
    rw [removalPlan] at hp
    obtain ⟨hs,hc,y,p,hy,ht,_⟩ := hp
    have hx := fun x hx => hr x (List.mem_cons_of_mem (r,h,w) hx)
    obtain ⟨hl,_,hu⟩ := ih hx ht
    have low := (coversSchedule_iff ((r,h,w)::xs) hr s).mp (by
      rw [coversSchedule]
      exact ⟨hs,(coversSchedule_iff xs hx _).mpr (hl.trans hy)⟩)
    rw [removalCapacity]
    exact ⟨low,hc,max_le (low.trans hc) hu⟩

theorem overflow_attains {C s : ℝ} (hl : openingReserve xs ≤ s) (hu : s ≤ C)
    (hc : removalCapacity xs ≤ C) : removalPlan C xs s (overflowTotal C xs s) := by
  induction xs generalizing s with
  | nil => exact ⟨hl,hu,rfl⟩
  | cons a xs ih =>
    obtain ⟨r,h,w⟩ := a
    have hx := fun x hx => hr x (List.mem_cons_of_mem (r,h,w) hx)
    have hcov := (coversSchedule_iff _ hr s).mpr hl
    rw [coversSchedule] at hcov
    rw [removalCapacity, max_le_iff] at hc
    have hb := le_min ((reserve_le_removalCapacity xs).trans hc.2)
      ((coversSchedule_iff xs hx _).mp hcov.2)
    rw [removalPlan, overflowTotal]
    refine ⟨hcov.1,hu,_,_,min_le_right _ _,ih hx hb (min_le_left _ _) hc.2,?_⟩
    rw [storageCapacityExcess]
    rcases le_total C (stockAfterFlow s r h w) with he | he
    · rw [min_eq_left he, max_eq_right (sub_nonneg.mpr he)]
    · rw [min_eq_right he, max_eq_left (sub_nonpos.mpr he), sub_self]

theorem removal_feasible_iff (C s : ℝ) :
    (∃ q, removalPlan C xs s q) ↔
      openingReserve xs ≤ s ∧ s ≤ C ∧ removalCapacity xs ≤ C :=
  ⟨fun ⟨_,hp⟩ => removalPlan_necessary xs hr hp,
    fun ⟨hl,hu,hc⟩ => ⟨_,overflow_attains xs hr hl hu hc⟩⟩

theorem least_removal_capacity :
    IsLeast {C | ∃ s q, removalPlan C xs s q} (removalCapacity xs) := by
  refine ⟨⟨_,_,overflow_attains xs hr le_rfl (reserve_le_removalCapacity xs) le_rfl⟩,?_⟩
  rintro C ⟨s,q,hp⟩
  exact (removalPlan_necessary xs hr hp).2.2

/-- Larger stores can keep more. Each additional opening tonne can add
at most one tonne to the total removed, even against an arbitrary plan. -/
theorem overflow_comparison (hu : ∀ a ∈ xs, a.1 ≤ 1) {C D s t q : ℝ}
    (hCD : C ≤ D) (hst : s ≤ t) (hp : removalPlan C xs s q) :
    overflowTotal D xs t ≤ q + (t - s) := by
  induction xs generalizing s t q with
  | nil =>
    rw [removalPlan] at hp
    rw [overflowTotal, hp.2.2, zero_add]
    exact sub_nonneg.mpr hst
  | cons a xs ih =>
    obtain ⟨r,h,w⟩ := a
    rw [removalPlan] at hp
    obtain ⟨_,_,y,p,hy,ht,rfl⟩ := hp
    have hpos : 0 < r := hr _ List.mem_cons_self
    have hone : r ≤ 1 := hu _ List.mem_cons_self
    have hab : stockAfterFlow s r h w ≤ stockAfterFlow t r h w := by
      unfold stockAfterFlow retainedStock
      linarith [mul_le_mul_of_nonneg_right hst hpos.le]
    have hgap : stockAfterFlow t r h w - stockAfterFlow s r h w ≤ t - s := by
      unfold stockAfterFlow retainedStock
      linarith [mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hone)]
    have hb := le_min (((removalPlan_bounds xs ht).2.1).trans hCD) (hy.trans hab)
    have recBound := ih (fun x hx => hr x (List.mem_cons_of_mem _ hx))
      (fun x hx => hu x (List.mem_cons_of_mem _ hx)) hb ht
    rw [overflowTotal, storageCapacityExcess]
    rcases le_total D (stockAfterFlow t r h w) with he | he
    · rw [min_eq_left he] at recBound
      rw [min_eq_left he, max_eq_right (sub_nonneg.mpr he)]
      linarith
    · rw [min_eq_right he] at recBound
      rw [min_eq_right he, max_eq_left (sub_nonpos.mpr he)]
      linarith

theorem least_removal (hu : ∀ a ∈ xs, a.1 ≤ 1) {C s : ℝ}
    (hl : openingReserve xs ≤ s) (hs : s ≤ C) (hc : removalCapacity xs ≤ C) :
    IsLeast {q | removalPlan C xs s q} (overflowTotal C xs s) := by
  refine ⟨overflow_attains xs hr hl hs hc, fun q hp => ?_⟩
  simpa using overflow_comparison xs hr hu (le_refl C) (le_refl s) (q := q) hp

end AgriLib.SeasonsStorage
