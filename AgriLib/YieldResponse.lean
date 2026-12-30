-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.Yield
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Yield targets and a shared fertilizer budget

The response to fertilizer and the water and nutrient ceilings describe separate
constraints. Each parcel can use a distinct response curve. Inputs are divisible,
the common budget is additive and no parcel can offset another parcel's shortfall.
The model supplies no empirical dose recommendation.
-/

@[expose] public section

namespace AgriLib.Yield

open scoped BigOperators

/-- A061. Meeting a target is equivalent to meeting it under every constraint. -/
theorem limitingFactorYield_target (p w n y : ℝ) :
    y ≤ limitingFactorYield p w n ↔ y ≤ p ∧ y ≤ w ∧ y ≤ n := by
  rw [limitingFactorYield, le_min_iff, le_min_iff]

/-- A061. Nonnegative capacities give nonnegative yield below all three ceilings. -/
theorem limitingFactorYield_bounds {p w n : ℝ} (hp : 0 ≤ p) (hw : 0 ≤ w) (hn : 0 ≤ n) :
    0 ≤ limitingFactorYield p w n ∧ limitingFactorYield p w n ≤ p ∧
    limitingFactorYield p w n ≤ w ∧ limitingFactorYield p w n ≤ n :=
  ⟨(limitingFactorYield_target p w n 0).mpr ⟨hp, hw, hn⟩,
   (limitingFactorYield_target p w n _).mp le_rfl⟩

/-- A062. The response lies between zero and potential, including zero potential. -/
theorem saturatingFertilizerYield_bounds {p f k : ℝ} (hp : 0 ≤ p) (hf : 0 ≤ f) (hk : 0 < k) :
    0 ≤ saturatingFertilizerYield p f k ∧ saturatingFertilizerYield p f k ≤ p := by
  have hd := add_pos_of_pos_of_nonneg hk hf
  refine ⟨div_nonneg (mul_nonneg hp hf) hd.le, (div_le_iff₀ hd).mpr ?_⟩
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hk.le) hp

/-- A062. Positive potential is a strict ceiling at every finite nonnegative input. -/
theorem saturatingFertilizerYield_lt {p f k : ℝ} (hp : 0 < p) (hf : 0 ≤ f) (hk : 0 < k) :
    saturatingFertilizerYield p f k < p := by
  apply (div_lt_iff₀ (add_pos_of_pos_of_nonneg hk hf)).mpr
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_left _ hk) hp

/-- A062. More fertilizer weakly increases modeled output. -/
theorem saturatingFertilizerYield_mono {p f g k : ℝ} (hp : 0 ≤ p) (hf : 0 ≤ f)
    (hfg : f ≤ g) (hk : 0 < k) :
    saturatingFertilizerYield p f k ≤ saturatingFertilizerYield p g k := by
  apply (div_le_div_iff₀ (add_pos_of_pos_of_nonneg hk hf)
    (add_pos_of_pos_of_nonneg hk (hf.trans hfg))).mpr
  calc
    p * f * (k + g) = p * k * f + p * f * g := by ring
    _ ≤ p * k * g + p * f * g :=
      add_le_add (mul_le_mul_of_nonneg_left hfg (mul_nonneg hp hk.le)) le_rfl
    _ = p * g * (k + f) := by ring

/-- A062. Applying the half-saturation input produces exactly half the potential. -/
theorem saturatingFertilizerYield_half (p : ℝ) {k : ℝ} (hk : 0 < k) :
    saturatingFertilizerYield p k k = p / 2 := by
  unfold saturatingFertilizerYield
  rw [div_eq_iff (add_pos hk hk).ne']
  ring

/-- A061, A062. A target below potential has an exact inverse input threshold. -/
theorem fertilizer_threshold {p f k y : ℝ} (hf : 0 ≤ f) (hk : 0 < k) (hy : y < p) :
    y ≤ saturatingFertilizerYield p f k ↔ y * k / (p - y) ≤ f := by
  rw [saturatingFertilizerYield, le_div_iff₀ (add_pos_of_pos_of_nonneg hk hf),
    div_le_iff₀ (sub_pos.mpr hy), mul_add, mul_sub, mul_comm f p, mul_comm f y,
    le_sub_iff_add_le]

/-- A061, A062. The target must clear both external ceilings and lie strictly
below potential. Only then is the threshold denominator positive. -/
theorem capped_target_iff {p f k : ℝ} (w n y : ℝ) (hp : 0 < p) (hf : 0 ≤ f) (hk : 0 < k) :
    y ≤ limitingFactorYield (saturatingFertilizerYield p f k) w n ↔
    y ≤ w ∧ y ≤ n ∧ y < p ∧ y * k / (p - y) ≤ f := by
  rw [limitingFactorYield_target]
  constructor
  · rintro ⟨hr, hw, hn⟩
    have hy := hr.trans_lt (saturatingFertilizerYield_lt hp hf hk)
    exact ⟨hw, hn, hy, (fertilizer_threshold hf hk hy).mp hr⟩
  · rintro ⟨hw, hn, hy, h⟩
    exact ⟨(fertilizer_threshold hf hk hy).mpr h, hw, hn⟩

/-- A061, A062. The least shared fertilizer budget is the sum of the parcel
thresholds. Any failed ceiling test precludes every finite budget. -/
theorem fertilizer_budget_iff {C : Type*} [Fintype C] (p w n k y : C → ℝ) (budget : ℝ)
    (hp : ∀ i, 0 < p i) (hk : ∀ i, 0 < k i) (hy : ∀ i, 0 ≤ y i) :
    (∃ f : C → ℝ, (∀ i, 0 ≤ f i) ∧ (∑ i, f i) ≤ budget ∧
      ∀ i, y i ≤ limitingFactorYield (saturatingFertilizerYield (p i) (f i) (k i)) (w i) (n i)) ↔
    (∀ i, y i ≤ w i ∧ y i ≤ n i ∧ y i < p i) ∧
      (∑ i, y i * k i / (p i - y i)) ≤ budget := by
  constructor
  · rintro ⟨f, hf, hb, ht⟩
    have h := fun i => (capped_target_iff (w i) (n i) (y i) (hp i) (hf i) (hk i)).mp (ht i)
    exact ⟨fun i => ⟨(h i).1, (h i).2.1, (h i).2.2.1⟩,
      (Finset.sum_le_sum (fun i _ => (h i).2.2.2)).trans hb⟩
  · rintro ⟨h, hb⟩
    have hf : ∀ i, 0 ≤ y i * k i / (p i - y i) := fun i =>
      div_nonneg (mul_nonneg (hy i) (hk i).le) (sub_nonneg.mpr (h i).2.2.le)
    refine ⟨fun i => y i * k i / (p i - y i), hf, hb, fun i => ?_⟩
    exact (capped_target_iff (w i) (n i) (y i) (hp i) (hf i) (hk i)).mpr
      ⟨(h i).1, (h i).2.1, (h i).2.2, le_rfl⟩

/-- A063. The nonnegative gain at fixed area equals the change in total output. -/
theorem incrementalYieldGain_accounting {a b area : ℝ} (hab : a ≤ b) (ha : 0 ≤ area) :
    0 ≤ incrementalYieldGain a b area ∧ incrementalYieldGain a b area = b * area - a * area :=
  ⟨mul_nonneg (sub_nonneg.mpr hab) ha, sub_mul b a area⟩

/-- A064. The harvested fraction lies in the unit interval for positive biomass. -/
theorem harvestIndex_bounds {y b : ℝ} (hy : 0 ≤ y) (hb : 0 < b) (h : y ≤ b) :
    0 ≤ harvestIndex y b ∧ harvestIndex y b ≤ 1 :=
  ⟨div_nonneg hy hb.le, div_le_one_of_le₀ h hb.le⟩

/-- A065. Grading and subsequent losses cannot increase gross production. -/
theorem marketableOutput_bounds {y a g l : ℝ} (hy : 0 ≤ y) (ha : 0 ≤ a)
    (hg : 0 ≤ g) (hgu : g ≤ 1) (hl : 0 ≤ l) (hlu : l ≤ 1) :
    0 ≤ marketableOutput y a g l ∧ marketableOutput y a g l ≤ y * a := by
  have h := mul_nonneg hy ha
  have hgraded := mul_nonneg h hg
  exact ⟨mul_nonneg hgraded (sub_nonneg.mpr hlu),
    (mul_le_of_le_one_right hgraded (sub_le_self 1 hl)).trans (mul_le_of_le_one_right h hgu)⟩

/-- A066. Closing the gap is equivalent to meeting or exceeding the target. -/
theorem yieldGap_zero_iff (t a : ℝ) : yieldGap t a = 0 ↔ t ≤ a := by
  unfold yieldGap
  exact ⟨fun h => sub_nonpos.mp ((le_max_right _ _).trans h.le),
    fun h => max_eq_left (sub_nonpos.mpr h)⟩

/-- A066. Higher actual output cannot widen the gap. -/
theorem yieldGap_antitone (t : ℝ) {a b : ℝ} (h : a ≤ b) : yieldGap t b ≤ yieldGap t a :=
  max_le (le_max_left _ _) ((sub_le_sub_left h t).trans (le_max_right _ _))

/-- A067. Stand yield is bounded by output at full survival. -/
theorem standYield_bounds {d s y : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s) (hu : s ≤ 1) (hy : 0 ≤ y) :
    0 ≤ standYield d s y ∧ standYield d s y ≤ d * y :=
  ⟨mul_nonneg (mul_nonneg hd hs) hy,
   mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hd hu) hy⟩

/-- A068. Compare response ratios at two positive input increments. -/
theorem yieldResponseRatio_le_iff (x y : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    yieldResponseRatio x u ≤ yieldResponseRatio y v ↔ x * v ≤ y * u :=
  div_le_div_iff₀ hu hv

/-- A068. The direct net return test is valid even at zero price. -/
theorem input_pays_iff (p y c u : ℝ) : 0 ≤ p * y - c * u ↔ c * u ≤ p * y :=
  sub_nonneg

/-- A068. A positive crop price allows the return test in units of output per input. -/
theorem response_pays_iff (y c : ℝ) {p u : ℝ} (hp : 0 < p) (hu : 0 < u) :
    0 ≤ p * y - c * u ↔ c / p ≤ yieldResponseRatio y u := by
  rw [input_pays_iff, yieldResponseRatio, div_le_div_iff₀ hp hu, mul_comm y p]

/-- A068. No positive-cost increment pays when the crop price is zero. -/
theorem input_loss_at_zero_price (y : ℝ) {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    0 * y - c * u < 0 := by
  rw [zero_mul, sub_neg]
  exact mul_pos hc hu

/-- A069. Common positive scaling preserves productivity and positive labor hours. -/
theorem laborProductivity_scale (m : ℝ) {h s : ℝ} (hh : 0 < h) (hs : 0 < s) :
    0 < s * h ∧ laborProductivity (s * m) (s * h) = laborProductivity m h := by
  refine ⟨mul_pos hs hh, ?_⟩
  unfold laborProductivity
  rw [div_eq_iff (mul_pos hs hh).ne', mul_left_comm (m / h) s h, div_mul_cancel₀ _ hh.ne']

/-- A070. With nonnegative areas and positive total area, common bounds transfer. -/
theorem rotationAverageYield_bounds {C : Type*} [Fintype C] (a y : C → ℝ) (l u : ℝ)
    (ha : ∀ i, 0 ≤ a i) (ht : 0 < ∑ i, a i) (hl : ∀ i, l ≤ y i) (hu : ∀ i, y i ≤ u) :
    l ≤ rotationAverageYield a y ∧ rotationAverageYield a y ≤ u := by
  unfold rotationAverageYield
  rw [le_div_iff₀ ht, div_le_iff₀ ht, mul_comm l, mul_comm u, Finset.sum_mul, Finset.sum_mul]
  exact ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hl i) (ha i),
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i) (ha i)⟩

/-- A070. Uniform crop yields survive any weighting with positive total area. -/
theorem rotationAverageYield_const {C : Type*} [Fintype C] (a : C → ℝ) (y : ℝ)
    (ht : 0 < ∑ i, a i) : rotationAverageYield a (fun _ => y) = y := by
  unfold rotationAverageYield
  rw [← Finset.sum_mul, div_eq_iff ht.ne', mul_comm]

end AgriLib.Yield
