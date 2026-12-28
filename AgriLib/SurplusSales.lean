-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.RemovalValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A buyer pays a constant nonnegative net price for up to K tonnes in
total. Unbought removals incur a nonnegative disposal cost. Carrying costs,
terminal salvage, timing constraints on sales and discounts are absent. -/

@[expose] public section
namespace AgriLib.SeasonsStorage

/-- Sell all stock above the reserve needed for remaining deliveries. -/
noncomputable def salePotential : List (ℝ × ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | (r,h,w) :: xs, s => stockAfterFlow s r h w - openingReserve xs +
      salePotential xs (openingReserve xs)

theorem saleLimit (xs : List (ℝ × ℝ × ℝ)) (hr : ∀ a ∈ xs, 0 < a.1)
    (hu : ∀ a ∈ xs, a.1 ≤ 1) {C s t q : ℝ} (hst : s ≤ t) (hp : removalPlan C xs t q) :
    q ≤ salePotential xs s + (t - s) := by
  induction xs generalizing s t q with
  | nil =>
    rw [removalPlan] at hp
    rw [hp.2.2,salePotential,zero_add]
    exact sub_nonneg.mpr hst
  | cons a xs ih =>
    obtain ⟨r,h,w⟩ := a
    have hx := fun x hx => hr x (List.mem_cons_of_mem (r,h,w) hx)
    have hone : r ≤ 1 := hu _ List.mem_cons_self
    rw [removalPlan] at hp
    obtain ⟨_,_,y,p,_,ht,rfl⟩ := hp
    have hb := ih hx (fun x hm => hu x (List.mem_cons_of_mem _ hm))
      (removalPlan_necessary xs hx ht).1 ht
    rw [salePotential]
    unfold stockAfterFlow retainedStock
    linarith [mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hone)]

theorem greatest_removal (xs : List (ℝ × ℝ × ℝ)) (hr : ∀ a ∈ xs, 0 < a.1)
    (hu : ∀ a ∈ xs, a.1 ≤ 1) {C s : ℝ} (hl : openingReserve xs ≤ s)
    (hs : s ≤ C) (hc : removalCapacity xs ≤ C) :
    IsGreatest {q | removalPlan C xs s q} (salePotential xs s) := by
  constructor
  · change removalPlan C xs s (salePotential xs s)
    induction xs generalizing s with
    | nil => exact ⟨hl,hs,rfl⟩
    | cons a xs ih =>
      obtain ⟨r,h,w⟩ := a
      have hx := fun x hx => hr x (List.mem_cons_of_mem (r,h,w) hx)
      have ha := (coversSchedule_iff _ hr s).mpr hl
      rw [coversSchedule] at ha
      rw [removalCapacity,max_le_iff] at hc
      rw [removalPlan,salePotential]
      exact ⟨ha.1,hs,_,_,(coversSchedule_iff xs hx _).mp ha.2,
        ih hx (fun x hm => hu x (List.mem_cons_of_mem _ hm)) le_rfl
          ((reserve_le_removalCapacity xs).trans hc.2) hc.2,rfl⟩
  · intro q hq
    simpa using saleLimit xs hr hu (le_refl s) (C := C) (q := q) hq

private theorem mix_le {a b x y u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x ≤ u) (hy : y ≤ v) : a*x+b*y ≤ a*u+b*v :=
  add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

/-- Mix two complete trajectories season by season, including their openings. -/
theorem mix_removal (xs : List (ℝ × ℝ × ℝ)) {a b C s t q z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (hp : removalPlan C xs s q) (ht : removalPlan C xs t z) :
    removalPlan C xs (a*s+b*t) (a*q+b*z) := by
  induction xs generalizing s t q z with
  | nil =>
    rw [removalPlan] at hp ht ⊢
    refine ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb ht.1),?_,?_⟩
    · simpa [← add_mul,hab] using mix_le ha hb hp.2.1 ht.2.1
    · rw [hp.2.2,ht.2.2]; ring
  | cons row xs ih =>
    obtain ⟨r,h,w⟩ := row
    rw [removalPlan] at hp ht ⊢
    obtain ⟨hs,hsc,x,p,hx,hp,rfl⟩ := hp
    obtain ⟨ht,htc,y,u,hy,hu,rfl⟩ := ht
    have he : stockAfterFlow (a*s+b*t) r h w =
        a*stockAfterFlow s r h w+b*stockAfterFlow t r h w := by
      unfold stockAfterFlow retainedStock
      rw [show b = 1-a by linarith]
      ring
    refine ⟨add_nonneg (mul_nonneg ha hs) (mul_nonneg hb ht),?_,_,_,?_,ih hp hu,?_⟩
    · simpa [← add_mul,hab] using mix_le ha hb hsc htc
    · rw [he]; exact mix_le ha hb hx hy
    · rw [he]; ring

theorem removal_interval {xs : List (ℝ × ℝ × ℝ)} {C s L U : ℝ}
    (hl : IsLeast {z | removalPlan C xs s z} L)
    (hu : IsGreatest {z | removalPlan C xs s z} U) (q : ℝ) :
    removalPlan C xs s q ↔ L ≤ q ∧ q ≤ U := by
  refine ⟨fun h => ⟨hl.2 h,hu.2 h⟩,?_⟩
  rintro ⟨h1,h2⟩
  rcases (h1.trans h2).eq_or_lt with he | he
  · rw [show q = L by linarith]; exact hl.1
  let b := (q-L)/(U-L)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr he.le)
  have h1b : b ≤ 1 := (div_le_iff₀ (sub_pos.mpr he)).mpr (by linarith)
  have hm := mix_removal xs (sub_nonneg.mpr h1b) hb (sub_add_cancel 1 b)
    (C := C) (s := s) (t := s) (q := L) (z := U) hl.1 hu.1
  have heq : b*(U-L) = q-L := div_mul_cancel₀ _ (sub_ne_zero.mpr he.ne')
  rwa [show (1-b)*s+b*s=s by ring,show (1-b)*L+b*U=q by linarith] at hm

/-- A single plan simultaneously maximizes sales and minimizes discard.
The target removal is the buyer quota clipped to the attainable interval. -/
theorem sale_and_discard {xs : List (ℝ × ℝ × ℝ)} {C s L U K : ℝ}
    (hl : IsLeast {z | removalPlan C xs s z} L)
    (hu : IsGreatest {z | removalPlan C xs s z} U) (hk : 0 ≤ K) :
    routedPlan C K xs s (min K U + stockShortfall K L) (stockShortfall K L) := by
  have hlu := hl.2 hu.1
  have hn := (removalPlan_bounds xs hl.1).2.2
  unfold stockShortfall
  refine ⟨(removal_interval hl hu _).mpr ?_,le_max_left _ _,?_,?_⟩
  · rcases le_total L K with h | h
    · rw [max_eq_left (sub_nonpos.mpr h),add_zero]
      exact ⟨le_min h hlu,min_le_right _ _⟩
    · rw [max_eq_right (sub_nonneg.mpr h),min_eq_left (h.trans hlu)]
      constructor <;> linarith
  · exact le_add_of_nonneg_left (le_min hk (hn.trans hlu))
  · rw [add_sub_cancel_right]; exact min_le_left _ _

/-- Best net revenue, attainable even with a binding shared buyer quota. -/
theorem sale_value {xs : List (ℝ × ℝ × ℝ)} {C s L U K price fee : ℝ}
    (hl : IsLeast {z | removalPlan C xs s z} L)
    (hu : IsGreatest {z | removalPlan C xs s z} U) (hk : 0 ≤ K)
    (hp : 0 ≤ price) (hf : 0 ≤ fee) :
    IsGreatest {v | ∃ q d, routedPlan C K xs s q d ∧ v = price*(q-d)-fee*d}
      (price*min K U - fee*stockShortfall K L) := by
  constructor
  · exact ⟨_,_,sale_and_discard hl hu hk,by rw [add_sub_cancel_right]⟩
  · rintro v ⟨q,d,h,rfl⟩
    have hq : q ≤ U := hu.2 h.1
    have hd : stockShortfall K L ≤ d := (least_discard hk hl).2 ⟨q,h⟩
    exact sub_le_sub (mul_le_mul_of_nonneg_left
      (le_min h.2.2.2 ((sub_le_self q h.2.1).trans hq)) hp)
      (mul_le_mul_of_nonneg_left hd hf)

/-- Additional capacity under profitable sales saves exactly the disposal
charge on avoided waste. The sales term is independent of capacity. -/
theorem sales_expansion {xs : List (ℝ × ℝ × ℝ)} (hr : ∀ a ∈ xs, 0 < a.1)
    (hu : ∀ a ∈ xs, a.1 ≤ 1) {C D K s price fee : ℝ}
    (hk : 0 ≤ K) (hp : 0 ≤ price) (hf : 0 ≤ fee)
    (hl : openingReserve xs ≤ s) (hs : s ≤ C) (hcap : removalCapacity xs ≤ C) (hCD : C ≤ D) :
    IsGreatest {f | ∃ q d, routedPlan D K xs s q d ∧
        price*min K (salePotential xs s) - fee*stockShortfall K (overflowTotal C xs s) + f ≤
          price*(q-d)-fee*d}
      (fee*(stockShortfall K (overflowTotal C xs s) - stockShortfall K (overflowTotal D xs s))) := by
  have h := sale_value (least_removal xs hr hu hl (hs.trans hCD) (hcap.trans hCD))
    (greatest_removal xs hr hu hl (hs.trans hCD) (hcap.trans hCD)) hk hp hf
  constructor
  · obtain ⟨q,d,hp',he⟩ := h.1
    exact ⟨q,d,hp',by linarith⟩
  · rintro f ⟨q,d,hp',he⟩
    have hv : price*(q-d)-fee*d ≤
        price*min K (salePotential xs s) - fee*stockShortfall K (overflowTotal D xs s) :=
      h.2 ⟨q,d,hp',rfl⟩
    linarith

end AgriLib.SeasonsStorage
