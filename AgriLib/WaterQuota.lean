-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.WaterPlan
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Irrigation with protected allocations and farm delivery limits

The station must deliver all water surviving the common loss. Each farm has
a contractual floor `a`, a target `n` and a physical ceiling `c`. A floor can
exceed a target. A ceiling can fall short. The district can split flow freely
within these limits. Volumes are real and measured in the same units.

First fill to the clipped targets. Below that total, interpolate from the
floors. Above it, interpolate toward the ceilings. This realizes every
admissible volume and minimizes aggregate shortage at each volume.
-/

@[expose] public noncomputable section
namespace AgriLib.WaterIrrigation.Station

open AgriLib.WaterIrrigation.Drought

variable {F : Type*} [Fintype F]

/-- Divisible deliveries realize every total in the sum of the farm intervals. -/
theorem quota_interpolate (a c : F → ℝ) (hac : ∀ i, a i ≤ c i)
    (s : ℝ) (hl : (∑ i, a i) ≤ s) (hu : s ≤ ∑ i, c i) :
    ∃ x : F → ℝ, (∀ i, a i ≤ x i) ∧ (∀ i, x i ≤ c i) ∧ (∑ i, x i) = s := by
  rcases lt_or_eq_of_le hl with h | h
  · have hd : 0 < (∑ i, c i) - ∑ i, a i := sub_pos.mpr (h.trans_le hu)
    let t := (s - ∑ i, a i) / ((∑ i, c i) - ∑ i, a i)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hd.le
    have ht' : t ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
    refine ⟨fun i => a i + t * (c i - a i), ?_, ?_, ?_⟩
    · exact fun i => le_add_of_nonneg_right (mul_nonneg ht (sub_nonneg.mpr (hac i)))
    · intro i
      have hm := mul_le_of_le_one_left (sub_nonneg.mpr (hac i)) ht'
      linarith
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      unfold t
      rw [div_mul_cancel₀ _ hd.ne']
      linarith
  · exact ⟨a, fun _ => le_rfl, hac, h⟩

/-- Any compulsory overdelivery consumes water before other needs are met. -/
theorem quota_floor_bound (n a x : F → ℝ) (ha : ∀ i, a i ≤ x i) :
    (∑ i, max (n i) (a i)) ≤ allocationDeficit n x + ∑ i, x i := by
  unfold allocationDeficit
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  exact max_le (by linarith [le_max_right (0 : ℝ) (n i - x i)])
    ((ha i).trans (le_add_of_nonneg_left (le_max_left _ _)))

/-- A030. Exact shortage test at a prescribed delivered volume. The two
shortage bounds need only hold separately, even when both are binding. -/
theorem quota_allocation_iff (n a c : F → ℝ) (hac : ∀ i, a i ≤ c i) (s B : ℝ) :
    (∃ x : F → ℝ, (∀ i, a i ≤ x i) ∧ (∀ i, x i ≤ c i) ∧
      (∑ i, x i) = s ∧ allocationDeficit n x ≤ B) ↔
    (∑ i, a i) ≤ s ∧ s ≤ (∑ i, c i) ∧ allocationDeficit n c ≤ B ∧
      (∑ i, max (n i) (a i)) - s ≤ B := by
  constructor
  · rintro ⟨x, ha, hc, rfl, hB⟩
    refine ⟨Finset.sum_le_sum (fun i _ => ha i), Finset.sum_le_sum (fun i _ => hc i),
      le_trans ?_ hB, by linarith [quota_floor_bound n a x ha]⟩
    unfold allocationDeficit
    exact Finset.sum_le_sum fun i _ => max_le_max le_rfl (sub_le_sub_left (hc i) (n i))
  · rintro ⟨hl, hu, hcap, hgap⟩
    let y := fun i => min (c i) (max (n i) (a i))
    have hay : ∀ i, a i ≤ y i := fun i => le_min (hac i) (le_max_right _ _)
    have hyc : ∀ i, y i ≤ c i := fun _ => min_le_left _ _
    rcases le_total s (∑ i, y i) with hs | hs
    · obtain ⟨x, ha, hx, hsum⟩ := quota_interpolate a y hay s hl hs
      refine ⟨x, ha, fun i => (hx i).trans (hyc i), hsum, ?_⟩
      have hcost : allocationDeficit n x + ∑ i, x i ≤ ∑ i, max (n i) (a i) := by
        unfold allocationDeficit
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        have hi : x i ≤ max (n i) (a i) := (hx i).trans (min_le_right _ _)
        apply le_sub_iff_add_le.mp
        exact max_le (sub_nonneg.mpr hi) (by linarith [le_max_left (n i) (a i)])
      linarith
    · obtain ⟨x, hx, hc, hsum⟩ := quota_interpolate y c hyc s hs hu
      refine ⟨x, fun i => (hay i).trans (hx i), hc, hsum, le_trans ?_ hcap⟩
      unfold allocationDeficit
      apply Finset.sum_le_sum
      intro i _
      rcases le_total (n i) (c i) with h | h
      · have hy : n i ≤ y i := le_min h (le_max_left _ _)
        rw [max_eq_left (sub_nonpos.mpr (hy.trans (hx i)))]
        exact le_max_left _ _
      · have hy : c i ≤ y i := le_min le_rfl (h.trans (le_max_left _ _))
        exact max_le_max le_rfl (sub_le_sub_left (hy.trans (hx i)) (n i))

variable (p : Data) (ds : List Day) (b : ℕ) (n a c : F → ℝ) (e : ℝ)

/-- The native station runs at diversion q and delivers q times efficiency,
respecting both farm bounds and a district shortage allowance B. -/
def MeetsQuota (q B : ℝ) : Prop :=
  CanRun p ds b q ∧ ∃ x : F → ℝ, (∀ i, a i ≤ x i) ∧ (∀ i, x i ≤ c i) ∧
    (∑ i, x i) = q * e ∧ allocationDeficit n x ≤ B

/-- Exact diversion interval. A failed tank test or insufficient farm
capacity defeats every diversion. An inverted interval is empty. -/
theorem quota_diversion_iff (hp : Positive p) (ha : ∀ i, 0 ≤ a i)
    (hac : ∀ i, a i ≤ c i) (he : 0 < e) (q B : ℝ) :
    MeetsQuota p ds b n a c e q B ↔
      tank ds b ≤ p.capacity ∧ allocationDeficit n c ≤ B ∧
      max (∑ i, a i) ((∑ i, max (n i) (a i)) - B) / e ≤ q ∧
      q ≤ min (limit p ds b) ((∑ i, c i) / e) := by
  rw [MeetsQuota, canRun_iff p ds b hp, quota_allocation_iff n a c hac,
    div_le_iff₀ he, max_le_iff, le_min_iff, le_div_iff₀ he]
  constructor
  · rintro ⟨⟨_, hq, ht⟩, hl, hu, hc, hd⟩
    exact ⟨ht, hc, ⟨hl, by linarith⟩, hq, hu⟩
  · rintro ⟨ht, hc, ⟨hl, hd⟩, hq, hu⟩
    have hl' : 0 ≤ q * e := (Finset.sum_nonneg fun i _ => ha i).trans hl
    have hq' := (div_le_iff₀ he).mpr hl'
    rw [zero_div] at hq'
    exact ⟨⟨hq', hq, ht⟩, hl, hu, hc, by linarith⟩

/-- Eliminate both the station decision and the farm allocation. This also
detects when the protected quotas cannot be funded at any shortage allowance. -/
theorem quota_feasible_iff (hp : Positive p) (ha : ∀ i, 0 ≤ a i)
    (hac : ∀ i, a i ≤ c i) (he : 0 < e) (B : ℝ) :
    (∃ q, MeetsQuota p ds b n a c e q B) ↔
      tank ds b ≤ p.capacity ∧ (∑ i, a i) ≤ limit p ds b * e ∧
      allocationDeficit n c ≤ B ∧ (∑ i, max (n i) (a i)) - limit p ds b * e ≤ B := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨ht, hc, hl, hu⟩ := (quota_diversion_iff p ds b n a c e hp ha hac he q B).mp hq
    have hv := (div_le_iff₀ he).mp (hl.trans (hu.trans (min_le_left _ _)))
    obtain ⟨ha', hd⟩ := max_le_iff.mp hv
    exact ⟨ht, ha', hc, by linarith⟩
  · rintro ⟨ht, hl, hc, hd⟩
    refine ⟨_, (quota_diversion_iff p ds b n a c e hp ha hac he _ B).mpr
      ⟨ht, hc, le_rfl, ?_⟩⟩
    rw [le_min_iff, div_le_iff₀ he, max_le_iff]
    refine ⟨⟨hl, by linarith⟩, ?_⟩
    refine div_le_div_of_nonneg_right ?_ he.le
    exact max_le (Finset.sum_le_sum (fun i _ => hac i))
      (by linarith [quota_floor_bound n a c hac])

/-- Sharp minimum aggregate shortage, attained even when the station can
deliver more than the farms can take or when some intervals collapse. -/
theorem least_quota_shortfall (hp : Positive p) (ha : ∀ i, 0 ≤ a i)
    (hac : ∀ i, a i ≤ c i) (he : 0 < e)
    (ht : tank ds b ≤ p.capacity) (hl : (∑ i, a i) ≤ limit p ds b * e) :
    IsLeast {B | ∃ q, MeetsQuota p ds b n a c e q B}
      (max (allocationDeficit n c) ((∑ i, max (n i) (a i)) - limit p ds b * e)) := by
  constructor
  · exact (quota_feasible_iff p ds b n a c e hp ha hac he _).mpr
      ⟨ht, hl, le_max_left _ _, le_max_right _ _⟩
  · intro B hB
    obtain ⟨_, _, hc, hd⟩ := (quota_feasible_iff p ds b n a c e hp ha hac he B).mp hB
    exact max_le hc hd

end AgriLib.WaterIrrigation.Station
