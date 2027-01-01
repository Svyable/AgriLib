-- SPDX-License-Identifier: 0BSD
module

public import Bridges.ResourceCertificate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A021–A030 · When does an irrigation wear quote expire?

Raise the common half-marginal wear price from μ to ν. Keep stations
already saturated at μ fixed and raise each free diversion to ν / ηᵢ,
without checking its cap again. Quote the sum of these diversions and
their quadratic wear. A station hitting its limit exactly is harmless.
Going beyond even one limit makes the quote too low for the promised
volume, including when the district can still supply it by rerouting.
-/

@[expose] public noncomputable section
namespace AgriLib.WaterIrrigation.Station

open Drought QuadraticKnapsack

variable {I : Type*}

/-- Extrapolate the current free set without reclipping the new diversions. -/
def priceForecast (η c : I → ℝ) (μ ν : ℝ) (i : I) : ℝ :=
  if μ / η i < c i then ν / η i else c i

variable [Fintype I] (p : I → Data) (ds : I → List Day) (b : I → ℕ)

/-- One can price the whole volume change at the average of the two
marginal prices, even when the resulting quote later fails the cap test. -/
theorem price_forecast_change (η c : I → ℝ) (hη : ∀ i, 0 < η i) (μ ν : ℝ) :
    let u := clipped η c μ
    let r := priceForecast η c μ ν
    cost η r - cost η u = (μ + ν) * ((∑ i, r i) - ∑ i, u i) := by
  intro u r
  unfold cost
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change η i * r i ^ 2 - η i * u i ^ 2 = (μ + ν) * (r i - u i)
  by_cases hf : μ / η i < c i
  · have hu : u i = μ / η i := min_eq_right hf.le
    have hr : r i = ν / η i := by simp [r, priceForecast, hf]
    have hm : η i * u i = μ := by rw [hu, mul_div_assoc', mul_div_cancel_left₀ μ (hη i).ne']
    have hn : η i * r i = ν := by rw [hr, mul_div_assoc', mul_div_cancel_left₀ ν (hη i).ne']
    linarith only [congrArg (fun z : ℝ => z * (r i - u i)) hm,
      congrArg (fun z : ℝ => z * (r i - u i)) hn]
  · have hu : u i = c i := min_eq_left (le_of_not_gt hf)
    have hr : r i = c i := by simp [r, priceForecast, hf]
    rw [hr, hu]
    ring

/-- The quoted wear plus three charges is a lower bound for every plan.
The first charge prices the squared overflows of the quote, the second
the squared diversions from the re-clipped schedule, the last any surplus. -/
theorem price_forecast_gap (hp : ∀ i, Positive (p i)) {η : I → ℝ} (hη : ∀ i, 0 < η i)
    {μ ν : ℝ} (h : μ ≤ ν) :
    let c := stationCaps p ds b
    let r := priceForecast η c μ ν
    let v := clipped η c ν
    ∀ q, DistrictPlan p ds b (∑ i, r i) q →
      cost η r + cost η (fun i => r i - v i) + cost η (fun i => q i - v i) +
        2 * ν * ((∑ i, q i) - ∑ i, r i) ≤ cost η q := by
  intro c r v q hq
  have hv : DistrictPlan p ds b (∑ i, v i) q := by
    refine ⟨hq.1, le_trans (Finset.sum_le_sum ?_) hq.2⟩
    intro i _
    change min (c i) (ν / η i) ≤ priceForecast η c μ ν i
    unfold priceForecast
    split
    · exact min_le_right _ _
    · exact min_le_left _ _
  have hid : cost η r + cost η (fun i => r i - v i) - cost η v =
      2 * ν * ((∑ i, r i) - ∑ i, v i) := by
    unfold cost
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change η i * r i ^ 2 + η i * (r i - v i) ^ 2 - η i * v i ^ 2 = 2 * ν * (r i - v i)
    by_cases hf : μ / η i < c i
    · have hr : r i = ν / η i := by simp [r, priceForecast, hf]
      have hm : η i * r i = ν := by rw [hr, mul_div_assoc', mul_div_cancel_left₀ ν (hη i).ne']
      linarith only [congrArg (fun z : ℝ => z * (r i - v i)) hm]
    · have hl := (le_of_not_gt hf).trans (div_le_div_of_nonneg_right h (hη i).le)
      have hr : r i = v i := by simp [r, priceForecast, hf, v, clipped_apply, min_eq_left hl]
      rw [hr]
      ring
  have hg : cost η (fun i => q i - v i) + 2 * ν * ((∑ i, q i) - ∑ i, v i) ≤
      cost η q - cost η v :=
    dispatch_wear_gap p ds b hp hη (μ := ν) rfl hv
  linarith only [hg, hid]

/-- For every deliverable quoted volume, a least budget exists. The
forecast is exact through the first new cap and strictly low thereafter.
The overflow charge alone gives a computable lower bound on the premium. -/
theorem price_forecast_certificate (hp : ∀ i, Positive (p i)) {η : I → ℝ}
    (hη : ∀ i, 0 < η i) {μ ν : ℝ} (h : μ ≤ ν) (hν : 0 ≤ ν) :
    let c := stationCaps p ds b
    let r := priceForecast η c μ ν
    let v := clipped η c ν
    (∃ q, DistrictPlan p ds b (∑ i, r i) q) →
    ∃ B : ℝ, (∀ W, (∃ q, DistrictPlan p ds b (∑ i, r i) q ∧ cost η q ≤ W) ↔ B ≤ W) ∧
      cost η r + cost η (fun i => r i - v i) ≤ B ∧
      (B = cost η r ↔ ∀ i, μ / η i < c i → ν / η i ≤ c i) := by
  intro c r v hd
  obtain ⟨w, hw⟩ := hd
  have hc : ∀ i, 0 ≤ c i := by
    intro i
    have hi := (canRun_iff _ _ _ (hp i) _).mp (hw.1 i)
    exact hi.1.trans hi.2.1
  have hr : ∀ i, 0 ≤ r i := by
    intro i
    change 0 ≤ priceForecast η c μ ν i
    unfold priceForecast
    split
    · exact div_nonneg hν (hη i).le
    · exact hc i
  have hx : 0 ≤ ∑ i, r i := Finset.sum_nonneg fun i _ => hr i
  obtain ⟨ρ, _, _, hbudget, _⟩ := dispatch_certificate p ds b hp hη hx ⟨w, hw⟩
  let B := cost η (clipped η c ρ)
  obtain ⟨q, hq, hcost⟩ := (hbudget B).mpr le_rfl
  have hn : ∀ f : I → ℝ, 0 ≤ cost η f :=
    fun f => Finset.sum_nonneg fun i _ => mul_nonneg (hη i).le (sq_nonneg (f i))
  have hgap : cost η r + cost η (fun i => r i - v i) ≤ B := by
    have he := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hν) (sub_nonneg.mpr hq.2)
    have hg := price_forecast_gap p ds b hp hη h q hq
    exact le_trans (le_add_of_nonneg_right (hn (fun i => q i - v i)))
      ((le_add_of_nonneg_right he).trans (hg.trans hcost))
  refine ⟨B, hbudget, hgap, ?_⟩
  constructor
  · intro heq i hi
    by_contra hnle
    have hbad := lt_of_not_ge hnle
    have hlt : v i < r i := by
      have hcap : v i ≤ c i := clipped_le_cap _ _ _ _
      have hri : r i = ν / η i := by simp [r, priceForecast, hi]
      rw [hri]
      exact hcap.trans_lt hbad
    have hpos : 0 < cost η (fun j => r j - v j) :=
      (mul_pos (hη i) (pow_pos (sub_pos.mpr hlt) 2)).trans_le
        (Finset.single_le_sum (f := fun j => η j * (r j - v j) ^ 2)
          (fun j _ => mul_nonneg (hη j).le (sq_nonneg _)) (Finset.mem_univ i))
    linarith only [heq, hgap, hpos]
  · intro hs
    have hplan : DistrictPlan p ds b (∑ i, r i) r := by
      refine ⟨fun i => (canRun_iff _ _ _ (hp i) _).mpr ⟨hr i, ?_, ?_⟩, le_rfl⟩
      · change priceForecast η c μ ν i ≤ c i
        unfold priceForecast
        split
        · exact hs i ‹_›
        · exact le_rfl
      · exact ((canRun_iff _ _ _ (hp i) _).mp (hw.1 i)).2.2
    exact le_antisymm ((hbudget _).mp ⟨r, hplan, le_rfl⟩)
      ((le_add_of_nonneg_right (hn _)).trans hgap)

/-- With unit weights and caps 1 and 4, moving from 0 to 3/2 quotes
three units at 9/2. They are deliverable, but their least budget is 5. -/
theorem two_station_repricing (a : Fin 2 → Data) (d : Fin 2 → List Day) (k : Fin 2 → ℕ)
    (ha : ∀ i, Positive (a i)) (ht : ∀ i, tank (d i) (k i) ≤ (a i).capacity)
    (h₀ : stationCaps a d k 0 = 1) (h₁ : stationCaps a d k 1 = 4) :
    let r := priceForecast (fun _ => 1) (stationCaps a d k) 0 (3 / 2)
    (∑ i, r i) = 3 ∧ cost (fun _ => 1) r = 9 / 2 ∧
      ∀ W : ℝ, (∃ q, DistrictPlan a d k 3 q ∧ cost (fun _ => 1) q ≤ W) ↔ 5 ≤ W := by
  intro r
  refine ⟨?_, ?_, two_station_threshold a d k ha ht h₀ h₁⟩
  · norm_num [r, Fin.sum_univ_two, priceForecast, h₀, h₁]
  · norm_num [r, cost, Fin.sum_univ_two, priceForecast, h₀, h₁]

end AgriLib.WaterIrrigation.Station
