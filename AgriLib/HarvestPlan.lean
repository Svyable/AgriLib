-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.YieldResponse
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring

/-!
# Parcel-specific marketable contracts

Input and yield are per unit area. Contracts are total marketable mass.
The common budget counts actual input mass weighted by planted area.
Parcels cannot offset one another's shortages.
-/

@[expose] public noncomputable section
namespace AgriLib.Yield

/-- A065. Conversion from gross yield per area to total saleable mass. -/
def saleFactor (a g l : ℝ) : ℝ := a * g * (1 - l)

/-- A065. Conversion includes area, grade and retention. -/
theorem marketable_factor (z a g l : ℝ) :
    marketableOutput z a g l = z * saleFactor a g l := by
  unfold marketableOutput saleFactor
  ring

/-- A065. With zero conversion only nonpositive targets can be met. -/
theorem zero_factor_iff {a g l : ℝ} (h : saleFactor a g l = 0) (z t : ℝ) :
    t ≤ marketableOutput z a g l ↔ t ≤ 0 := by
  rw [marketable_factor, h, mul_zero]

/-- A061, A062, A065. Exact contract threshold, including the strict asymptote. -/
theorem marketable_target_iff {p k f a g l : ℝ} (w n t : ℝ)
    (hp : 0 < p) (hk : 0 < k) (hf : 0 ≤ f) (hc : 0 < saleFactor a g l) :
    t ≤ marketableOutput
      (limitingFactorYield (saturatingFertilizerYield p f k) w n) a g l ↔
    let y := t / saleFactor a g l
    y ≤ w ∧ y ≤ n ∧ y < p ∧ y * k / (p - y) ≤ f := by
  rw [marketable_factor, ← div_le_iff₀ hc]
  exact capped_target_iff w n _ hp hf hk

/-- A061, A062, A065. Minimum total input for heterogeneous contracts is
attained by their separate threshold rates, weighted by planted area. -/
theorem contract_budget_iff {I : Type*} [Fintype I]
    (a g l t p k w n : I → ℝ) (B : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 < saleFactor (a i) (g i) (l i))
    (hp : ∀ i, 0 < p i) (hk : ∀ i, 0 < k i) (ht : ∀ i, 0 ≤ t i) :
    (∃ f : I → ℝ, (∀ i, 0 ≤ f i) ∧ (∑ i, a i * f i) ≤ B ∧
      ∀ i, t i ≤ marketableOutput
        (limitingFactorYield (saturatingFertilizerYield (p i) (f i) (k i)) (w i) (n i))
        (a i) (g i) (l i)) ↔
    let y := fun i => t i / saleFactor (a i) (g i) (l i)
    (∀ i, y i ≤ w i ∧ y i ≤ n i ∧ y i < p i) ∧
      (∑ i, a i * (y i * k i / (p i - y i))) ≤ B := by
  let y := fun i => t i / saleFactor (a i) (g i) (l i)
  let r := fun i => y i * k i / (p i - y i)
  constructor
  · rintro ⟨f,hf,hb,hout⟩
    have h := fun i =>
      (marketable_target_iff (w i) (n i) (t i) (hp i) (hk i) (hf i) (hc i)).mp (hout i)
    have hle : ∀ i, r i ≤ f i := fun i => (h i).2.2.2
    exact ⟨fun i => ⟨(h i).1,(h i).2.1,(h i).2.2.1⟩,
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle i) (ha i)).trans hb⟩
  · rintro ⟨h,hb⟩
    have hr : ∀ i, 0 ≤ r i := fun i =>
      div_nonneg (mul_nonneg (div_nonneg (ht i) (hc i).le) (hk i).le)
        (sub_nonneg.mpr (h i).2.2.le)
    refine ⟨r, hr, hb, fun i => ?_⟩
    exact (marketable_target_iff (w i) (n i) (t i) (hp i) (hk i) (hr i) (hc i)).mpr
      ⟨(h i).1,(h i).2.1,(h i).2.2,le_rfl⟩

end AgriLib.Yield
