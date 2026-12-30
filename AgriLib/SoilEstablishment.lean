-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.SoilCrops
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A001–A010 · Soil accounting and establishment

The stand target is an expected count per unit area. Survival is conditional on
germination. The robust seed requirement permits all pairs of rates in the given
rectangle and treats seed quantities as divisible. The least favourable pair is
admissible, so the bound is attained even if the rates move together.
-/

@[expose] public section

namespace AgriLib.SoilCrops

/-- A001. Nonnegative mass in a positive core gives nonnegative bulk density. -/
theorem bulkDensity_nonneg {m v : ℝ} (hm : 0 ≤ m) (hv : 0 < v) :
    0 ≤ bulkDensity m v :=
  div_nonneg hm hv.le

/-- A001. A heavier sample at the same volume has weakly higher bulk density. -/
theorem bulkDensity_mono {m n v : ℝ} (hm : m ≤ n) (hv : 0 < v) :
    bulkDensity m v ≤ bulkDensity n v :=
  (div_le_div_iff₀ hv hv).mpr (mul_le_mul_of_nonneg_right hm hv.le)

/-- A002. Compatible bulk and particle densities give a pore fraction in the unit interval. -/
theorem porosity_bounds {d p : ℝ} (hd : 0 ≤ d) (hp : 0 < p) (h : d ≤ p) :
    0 ≤ porosity d p ∧ porosity d p ≤ 1 := by
  have hu : d / p ≤ 1 := (div_le_iff₀ hp).mpr (by rw [one_mul]; exact h)
  unfold porosity
  exact ⟨sub_nonneg.mpr hu, sub_le_self _ (div_nonneg hd hp.le)⟩

/-- A003. The moisture floor rules out negative capacity at nonnegative depth. -/
theorem rootWaterCapacity_nonneg {d : ℝ} (hd : 0 ≤ d) (f w : ℝ) :
    0 ≤ rootWaterCapacity d f w :=
  mul_nonneg hd (le_max_left _ _)

/-- A003. Increasing field capacity weakly increases available water. -/
theorem rootWaterCapacity_mono {d f g : ℝ} (hd : 0 ≤ d) (h : f ≤ g) (w : ℝ) :
    rootWaterCapacity d f w ≤ rootWaterCapacity d g w := by
  have hdiff : f - w ≤ g - w := by linarith
  exact mul_le_mul_of_nonneg_left (max_le_max le_rfl hdiff) hd

/-- A003. No water is available at or below wilting. -/
theorem rootWaterCapacity_zero (d : ℝ) {f w : ℝ} (h : f ≤ w) :
    rootWaterCapacity d f w = 0 := by
  rw [rootWaterCapacity, max_eq_left (sub_nonpos.mpr h), mul_zero]

/-- A004. Organic matter is bounded by the dry mass of its layer. -/
theorem organicMatterStock_bounds {a d ρ f : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hρ : 0 ≤ ρ) (hf : 0 ≤ f) (hu : f ≤ 1) :
    0 ≤ organicMatterStock a d ρ f ∧ organicMatterStock a d ρ f ≤ a * d * ρ := by
  have hm := mul_nonneg (mul_nonneg ha hd) hρ
  exact ⟨mul_nonneg hm hf, (mul_le_mul_of_nonneg_left hu hm).trans (mul_one _).le⟩

/-- A005. Nonnegative harvest and concentrations cannot give negative removal. -/
theorem nutrientRemoval_nonneg {N : Type*} [Fintype N] {y : ℝ} {c : N → ℝ}
    (hy : 0 ≤ y) (hc : ∀ i, 0 ≤ c i) : 0 ≤ nutrientRemoval y c :=
  Finset.sum_nonneg (fun i _ => mul_nonneg hy (hc i))

/-- A005. One harvest multiplier applies to the sum of all concentrations. -/
theorem nutrientRemoval_factor {N : Type*} [Fintype N] (y : ℝ) (c : N → ℝ) :
    nutrientRemoval y c = y * ∑ i, c i := by
  rw [nutrientRemoval, Finset.mul_sum]

/-- A006. Extraction and leaching leave a nonnegative stock in this compartment. -/
def FeasibleNutrientBalance (initial added mineralized removed leached : ℝ) : Prop :=
  0 ≤ nutrientBalance initial added mineralized removed leached

/-- A006. Inputs must cover precisely the exports beyond initial stock. -/
theorem feasibleNutrientBalance_iff (i a m r l : ℝ) :
    FeasibleNutrientBalance i a m r l ↔ r + l - i ≤ a + m := by
  unfold FeasibleNutrientBalance nutrientBalance
  constructor <;> intro h <;> linarith

/-- A006. Any increment of leaching, including one unit, is lost one for one. -/
theorem nutrientBalance_extra_loss (i a m r l δ : ℝ) :
    nutrientBalance i a m r (l + δ) = nutrientBalance i a m r l - δ := by
  unfold nutrientBalance
  ring

/-- A007. At most one expected plant per seed implies a lower bound on seed demand. -/
theorem target_le_seedRequirement {a t g : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hg : 0 < g) (hu : g ≤ 1) : a * t ≤ seedRequirement a t g :=
  (le_div_iff₀ hg).mpr ((mul_le_mul_of_nonneg_left hu (mul_nonneg ha ht)).trans (mul_one _).le)

/-- A007. The required seed quantity delivers exactly the target under positive germination. -/
theorem seedRequirement_delivers (a t : ℝ) {g : ℝ} (hg : 0 < g) :
    seedRequirement a t g * g = a * t :=
  div_mul_cancel₀ _ hg.ne'

/-- A008. The expected established stand is between zero and the number sown. -/
theorem emergedPlants_bounds {n g s : ℝ} (hn : 0 ≤ n) (hg : 0 ≤ g) (hgu : g ≤ 1)
    (hs : 0 ≤ s) (hsu : s ≤ 1) : 0 ≤ emergedPlants n g s ∧ emergedPlants n g s ≤ n := by
  have hng := mul_nonneg hn hg
  have h1 : n * g ≤ n := (mul_le_mul_of_nonneg_left hgu hn).trans (mul_one _).le
  have h2 := (mul_le_mul_of_nonneg_left hsu hng).trans (mul_one _).le
  exact ⟨mul_nonneg hng hs, h2.trans h1⟩

/-- A007–A008. The exact inverse uses the product of germination and conditional survival. -/
theorem stand_iff_seedRequirement (a t n : ℝ) {g s : ℝ} (hg : 0 < g) (hs : 0 < s) :
    a * t ≤ emergedPlants n g s ↔ seedRequirement a t (g * s) ≤ n := by
  rw [emergedPlants, mul_assoc n g s, seedRequirement, div_le_iff₀ (mul_pos hg hs)]

/-- A007–A008. The survival-adjusted seed quantity attains the target with equality. -/
theorem seedRequirement_emerges (a t : ℝ) {g s : ℝ} (hg : 0 < g) (hs : 0 < s) :
    emergedPlants (seedRequirement a t (g * s)) g s = a * t := by
  rw [emergedPlants, mul_assoc, seedRequirement_delivers a t (mul_pos hg hs)]

/-- A007–A008. A single seed quantity meets every stand target in the rate rectangle
exactly when it covers the requirement at the two lower endpoints. -/
theorem robust_stand_iff (a t : ℝ) {n g s : ℝ} (hn : 0 ≤ n)
    (hg : 0 < g) (hgu : g ≤ 1) (hs : 0 < s) (hsu : s ≤ 1) :
    (∀ x y : ℝ, g ≤ x → x ≤ 1 → s ≤ y → y ≤ 1 → a * t ≤ emergedPlants n x y) ↔
      seedRequirement a t (g * s) ≤ n := by
  rw [← stand_iff_seedRequirement a t n hg hs]
  constructor
  · intro h
    exact h g s le_rfl hgu le_rfl hsu
  · intro h x y hx _ hy _
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hn) hs.le
    have h2 := mul_le_mul_of_nonneg_left hy (mul_nonneg hn (hg.le.trans hx))
    exact h.trans (h1.trans h2)

/-- A007–A008. The worst-case requirement is the least feasible nonnegative seed quantity. -/
theorem least_robust_seedRequirement {a t g s : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hg : 0 < g) (hgu : g ≤ 1) (hs : 0 < s) (hsu : s ≤ 1) :
    IsLeast {n : ℝ | 0 ≤ n ∧
      ∀ x y : ℝ, g ≤ x → x ≤ 1 → s ≤ y → y ≤ 1 → a * t ≤ emergedPlants n x y}
      (seedRequirement a t (g * s)) := by
  have hn : 0 ≤ seedRequirement a t (g * s) :=
    div_nonneg (mul_nonneg ha ht) (mul_pos hg hs).le
  refine ⟨⟨hn, (robust_stand_iff a t hn hg hgu hs hsu).2 le_rfl⟩, ?_⟩
  rintro n ⟨hn', h⟩
  exact (robust_stand_iff a t hn' hg hgu hs hsu).1 h

/-- A008. Complete seedling loss makes every positive target impossible. -/
theorem zero_survival_impossible {a t : ℝ} (h : 0 < a * t) (g n : ℝ) :
    emergedPlants n g 0 < a * t := by
  rw [emergedPlants, mul_zero]
  exact h

/-- A009. Growing degree days are nonnegative on every finite horizon. -/
theorem growingDegreeDays_nonneg {D : Type*} [Fintype D] (temp : D → ℝ) (b : ℝ) :
    0 ≤ growingDegreeDays temp b :=
  Finset.sum_nonneg (fun d _ => le_max_left 0 (temp d - b))

/-- A009. A higher base temperature cannot increase accumulated heat. -/
theorem growingDegreeDays_antitone {D : Type*} [Fintype D] (temp : D → ℝ) :
    Antitone (growingDegreeDays temp) := by
  intro b c h
  unfold growingDegreeDays
  apply Finset.sum_le_sum
  intro d _
  have hd : temp d - c ≤ temp d - b := by linarith
  exact max_le_max le_rfl hd

/-- A009. Zero cumulative heat is equivalent to no day exceeding the base. -/
theorem growingDegreeDays_zero_iff {D : Type*} [Fintype D] (temp : D → ℝ) (b : ℝ) :
    growingDegreeDays temp b = 0 ↔ ∀ d, temp d ≤ b := by
  unfold growingDegreeDays
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun d _ => le_max_left 0 (temp d - b))]
  constructor
  · intro h d
    exact sub_nonpos.mp ((le_max_right _ _).trans (h d (Finset.mem_univ d)).le)
  · intro h d _
    exact max_eq_left (sub_nonpos.mpr (h d))

/-- A010. Nonnegative slack is equivalent to fitting all planted areas on the holding. -/
theorem landUseSlack_nonneg_iff {C : Type*} [Fintype C] (a : ℝ) (p : C → ℝ) :
    0 ≤ landUseSlack a p ↔ ∑ i, p i ≤ a :=
  sub_nonneg

/-- A010. Reallocation preserving total planted area preserves the slack exactly. -/
theorem landUseSlack_congr {C : Type*} [Fintype C] (a : ℝ) {p q : C → ℝ}
    (h : ∑ i, p i = ∑ i, q i) : landUseSlack a p = landUseSlack a q := by
  rw [landUseSlack, landUseSlack, h]

end AgriLib.SoilCrops
