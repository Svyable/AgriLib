-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.SoilCrops
public import AgriLib.Risk
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Volume-weighted density of pooled soil cores (ATC-A013)

The positive pairing and orthogonal decomposition analogy in arithmetic
tensor curve Papers II, XIV, XVIII motivates this finite accounting client.
No donor theorem is a premise. Native bulkDensity and normalized scenario
variance are reused; no sampling representativeness is assumed.

Core masses and volumes are supplied in coherent units. The squared loss
weights each core by volume, not by number of cores.
-/

@[expose] public section
namespace AgriLib.SoilCrops

open scoped BigOperators

variable {I : Type*} [Fintype I]

/-- Dry mass divided by total sampled volume. -/
noncomputable def pooledDensity (mass volume : I → ℝ) : ℝ :=
  bulkDensity (∑ i, mass i) (∑ i, volume i)

/-- Volume-weighted squared density error at a supplied density. -/
noncomputable def densityLoss (mass volume : I → ℝ) (center : ℝ) : ℝ :=
  ∑ i, volume i * (bulkDensity (mass i) (volume i) - center) ^ 2

/-- Within-sample volume-weighted heterogeneity, not a population estimate. -/
noncomputable def densityDispersion (mass volume : I → ℝ) : ℝ :=
  densityLoss mass volume (pooledDensity mass volume)

theorem totalVolume_pos [Nonempty I] (volume : I → ℝ)
    (hv : ∀ i, 0 < volume i) : 0 < ∑ i, volume i :=
  Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty

/-- Individual volume times density recovers each measured dry mass. -/
theorem weighted_density_sum (mass volume : I → ℝ) (hv : ∀ i, 0 < volume i) :
    (∑ i, volume i * bulkDensity (mass i) (volume i)) = ∑ i, mass i := by
  apply Finset.sum_congr rfl
  intro i _
  rw [bulkDensity, ← mul_div_assoc, mul_comm (volume i) (mass i),
    mul_div_cancel_right₀ _ (hv i).ne']

/-- The pooled density exactly centers the volume-weighted deviations. -/
theorem pooled_centered [Nonempty I] (mass volume : I → ℝ) (hv : ∀ i, 0 < volume i) :
    (∑ i, volume i * (bulkDensity (mass i) (volume i) - pooledDensity mass volume)) =
      0 := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, weighted_density_sum mass volume hv]
  unfold pooledDensity bulkDensity
  rw [← mul_div_assoc, mul_comm (∑ i, volume i) (∑ i, mass i),
    mul_div_cancel_right₀ _ (totalVolume_pos volume hv).ne', sub_self]

/-- Exact cost of using any other density in the weighted square loss. -/
theorem density_loss_gap [Nonempty I] (mass volume : I → ℝ) (hv : ∀ i, 0 < volume i)
    (center : ℝ) :
    densityLoss mass volume center = densityDispersion mass volume +
      (∑ i, volume i) * (pooledDensity mass volume - center) ^ 2 := by
  let d : I → ℝ := fun i => bulkDensity (mass i) (volume i)
  let mu := pooledDensity mass volume
  have hzero : (∑ i, volume i * (d i - mu)) = 0 := pooled_centered mass volume hv
  change (∑ i, volume i * (d i - center) ^ 2) =
    (∑ i, volume i * (d i - mu) ^ 2) + (∑ i, volume i) * (mu - center) ^ 2
  calc
    _ = ∑ i, (volume i * (d i - mu) ^ 2 +
          (2 * (mu - center)) * (volume i * (d i - mu)) +
          volume i * (mu - center) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hzero,
        mul_zero, add_zero, ← Finset.sum_mul]

/-- The pooled density is the unique minimizer when all measured volumes are positive. -/
theorem pooled_minimum [Nonempty I] (mass volume : I → ℝ) (hv : ∀ i, 0 < volume i)
    (center : ℝ) :
    densityDispersion mass volume ≤ densityLoss mass volume center ∧
      (densityDispersion mass volume = densityLoss mass volume center ↔
        center = pooledDensity mass volume) := by
  rw [density_loss_gap mass volume hv center]
  have hp := totalVolume_pos volume hv
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hp.le (sq_nonneg _))
  · constructor
    · intro h
      have hz : (∑ i, volume i) * (pooledDensity mass volume - center) ^ 2 = 0 := by
        linarith
      have hs := (mul_eq_zero.mp hz).resolve_left hp.ne'
      rw [pow_two] at hs
      rcases mul_eq_zero.mp hs with h | h
      · exact (sub_eq_zero.mp h).symm
      · exact (sub_eq_zero.mp h).symm
    · intro h
      rw [h, sub_self]
      simp

/-- The pairwise formula uses ordered pairs, counting each unordered pair twice. -/
theorem density_pairwise [Nonempty I] (mass volume : I → ℝ) (hv : ∀ i, 0 < volume i) :
    (∑ i, ∑ j, volume i * volume j *
      (bulkDensity (mass i) (volume i) - bulkDensity (mass j) (volume j)) ^ 2) =
        2 * (∑ i, volume i) * densityDispersion mass volume := by
  let d : I → ℝ := fun i => bulkDensity (mass i) (volume i)
  let mu := pooledDensity mass volume
  let V := ∑ i, volume i
  let D := densityDispersion mass volume
  have hD : (∑ i, volume i * (d i - mu) ^ 2) = D := rfl
  have inner (i : I) :
      (∑ j, volume i * volume j * (d i - d j) ^ 2) =
        volume i * D + V * (volume i * (d i - mu) ^ 2) := by
    calc
      _ = volume i * densityLoss mass volume (d i) := by
        unfold densityLoss
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        change volume i * volume j * (d i - d j) ^ 2 =
          volume i * (volume j * (d j - d i) ^ 2)
        ring
      _ = volume i * D + V * (volume i * (d i - mu) ^ 2) := by
        rw [density_loss_gap mass volume hv]
        change volume i * (D + V * (mu - d i) ^ 2) = _
        ring
  change (∑ i, ∑ j, volume i * volume j * (d i - d j) ^ 2) = 2 * V * D
  calc
    _ = ∑ i, (volume i * D + V * (volume i * (d i - mu) ^ 2)) :=
      Finset.sum_congr rfl fun i _ => inner i
    _ = V * D + V * D := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hD]
    _ = _ := by ring

/-- Zero heterogeneity is exactly common density, not common dry mass. -/
theorem dispersion_zero_iff (mass volume : I → ℝ) (hv : ∀ i, 0 < volume i) :
    densityDispersion mass volume = 0 ↔
      ∀ i, bulkDensity (mass i) (volume i) = pooledDensity mass volume := by
  unfold densityDispersion densityLoss
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hv i).le (sq_nonneg _))]
  constructor
  · intro h i
    have hs := (mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left (hv i).ne'
    rw [pow_two] at hs
    rcases mul_eq_zero.mp hs with h | h
    · exact sub_eq_zero.mp h
    · exact sub_eq_zero.mp h
  · intro h i _
    rw [h i, sub_self]
    simp

/-- Existing risk mean consumes volume weights normalized by the measured total. -/
theorem normalized_density_mean [Nonempty I] (mass volume : I → ℝ)
    (hv : ∀ i, 0 < volume i) :
    AgriLib.Risk.meanReturn (fun i => volume i / (∑ j, volume j))
      (fun i => bulkDensity (mass i) (volume i)) = pooledDensity mass volume := by
  unfold AgriLib.Risk.meanReturn pooledDensity
  change (∑ i, (volume i / (∑ j, volume j)) * bulkDensity (mass i) (volume i)) =
    (∑ i, mass i) / (∑ j, volume j)
  calc
    _ = (∑ i, volume i * bulkDensity (mass i) (volume i)) / (∑ j, volume j) := by
      simp_rw [div_eq_mul_inv]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [weighted_density_sum mass volume hv]

/-- Reuse the native finite normalized-weight variance; no new probability carrier. -/
theorem normalized_density_variance [Nonempty I] (mass volume : I → ℝ)
    (hv : ∀ i, 0 < volume i) :
    AgriLib.Risk.returnVariance (fun i => volume i / (∑ j, volume j))
      (fun i => bulkDensity (mass i) (volume i)) =
        densityDispersion mass volume / (∑ j, volume j) := by
  unfold AgriLib.Risk.returnVariance
  rw [normalized_density_mean mass volume hv]
  unfold densityDispersion densityLoss
  simp_rw [div_eq_mul_inv]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

end AgriLib.SoilCrops
