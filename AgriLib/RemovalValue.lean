-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.ControlledRemoval
import Mathlib.Tactic.Linarith

/-! A single divisible outlet quota K for the entire horizon. Each tonne
removed costs a net amount c even if routed, and discarded tonnes cost
another p. Sale proceeds can offset routing costs. No speculative sales. -/

@[expose] public section
namespace AgriLib.SeasonsStorage

/-- Total removed q, of which d tonnes are discarded. The other q-d
tonnes are sold or transferred under the pooled quota. -/
def routedPlan (C K : ℝ) (xs : List (ℝ × ℝ × ℝ)) (s q d : ℝ) : Prop :=
  removalPlan C xs s q ∧ 0 ≤ d ∧ d ≤ q ∧ q - d ≤ K

/-- Minimum bill under nonnegative net removal costs and discard surcharge. -/
noncomputable def removalBill (c p K q : ℝ) : ℝ :=
  c * q + p * stockShortfall K q

theorem least_discard {C K s q : ℝ} {xs : List (ℝ × ℝ × ℝ)}
    (hK : 0 ≤ K) (hq : IsLeast {z | removalPlan C xs s z} q) :
    IsLeast {d | ∃ z, routedPlan C K xs s z d} (stockShortfall K q) := by
  have hn := (removalPlan_bounds xs hq.1).2.2
  unfold stockShortfall
  constructor
  · exact ⟨q,hq.1,le_max_left _ _,max_le hn (sub_le_self _ hK),
      sub_le_comm.mp (le_max_right 0 (q-K))⟩
  · rintro d ⟨z,hz,hd,_,hk⟩
    have h : q ≤ z := hq.2 hz
    exact max_le hd (by linarith)

theorem least_bill {C K s q c p : ℝ} {xs : List (ℝ × ℝ × ℝ)}
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hq : IsLeast {z | removalPlan C xs s z} q) :
    IsLeast {b | ∃ z d, routedPlan C K xs s z d ∧ b = c*z+p*d} (removalBill c p K q) := by
  have hd := least_discard hK hq
  constructor
  · have hn := (removalPlan_bounds xs hq.1).2.2
    refine ⟨q,stockShortfall K q,⟨hq.1,le_max_left _ _,max_le hn (sub_le_self _ hK),?_⟩,rfl⟩
    exact sub_le_comm.mp (le_max_right 0 (q-K))
  · rintro b ⟨z,d,hr,rfl⟩
    exact add_le_add (mul_le_mul_of_nonneg_left (hq.2 hr.1) hc)
      (mul_le_mul_of_nonneg_left (hd.2 ⟨z,hr⟩) hp)

/-- Largest fee justified by the expansion at a fixed opening. -/
theorem expansion_fee {xs : List (ℝ × ℝ × ℝ)} (hr : ∀ a ∈ xs, 0 < a.1)
    (hu : ∀ a ∈ xs, a.1 ≤ 1) {C D K s c p : ℝ}
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hl : openingReserve xs ≤ s) (hs : s ≤ C) (hcap : removalCapacity xs ≤ C) (hCD : C ≤ D) :
    IsGreatest {f | ∃ z d, routedPlan D K xs s z d ∧
      f + (c*z+p*d) ≤ removalBill c p K (overflowTotal C xs s)}
        (removalBill c p K (overflowTotal C xs s) - removalBill c p K (overflowTotal D xs s)) := by
  have hd := least_bill hK hc hp (least_removal xs hr hu hl (hs.trans hCD) (hcap.trans hCD))
  constructor
  · obtain ⟨z,d,hz,he⟩ := hd.1
    exact ⟨z,d,hz,by rw [← he, sub_add_cancel]⟩
  · rintro f ⟨z,d,hz,hf⟩
    have hb : removalBill c p K (overflowTotal D xs s) ≤ c*z+p*d := hd.2 ⟨z,d,hz,rfl⟩
    exact le_sub_iff_add_le.mpr ((add_le_add_right hb f).trans hf)

theorem expansion_saves {xs : List (ℝ × ℝ × ℝ)} (hr : ∀ a ∈ xs, 0 < a.1)
    (hu : ∀ a ∈ xs, a.1 ≤ 1) {C D K s c p : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hl : openingReserve xs ≤ s) (hs : s ≤ C) (hcap : removalCapacity xs ≤ C) (hCD : C ≤ D) :
    removalBill c p K (overflowTotal D xs s) ≤ removalBill c p K (overflowTotal C xs s) := by
  have h : overflowTotal D xs s ≤ overflowTotal C xs s := by
    simpa using overflow_comparison xs hr hu hCD (le_refl s) (overflow_attains xs hr hl hs hcap)
  exact add_le_add (mul_le_mul_of_nonneg_left h hc)
    (mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub h (le_refl K))) hp)

end AgriLib.SeasonsStorage
