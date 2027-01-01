-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.WaterPlan
public import MathEconLib.ForMathlib.Optimization.QuadraticKnapsack
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A021–A030 · Pooling diversions from independent pumping stations

Each station faces its own physical limit, electricity and water bills, and
future drought reserve. A district pools today's gross diversions without
transfer losses. It needs at least X and pays a separate quadratic wear cost
with positive station weights. The clipped schedule meets X exactly. The
extra cost of any competing schedule covers both its squared distance
from this schedule and a charge for excess diversion.
-/

@[expose] public noncomputable section
namespace AgriLib.WaterIrrigation.Station

open Drought QuadraticKnapsack

variable {I : Type*} [Fintype I] (p : I → Data) (ds : I → List Day) (b : I → ℕ)

/-- One signed limit per station, computed after reserving future service. -/
def stationCaps (i : I) : ℝ := limit (p i) (ds i) (b i)

/-- The district may overdeliver. Every station owes its fixed charges
even if its diversion vanishes. -/
def DistrictPlan (X : ℝ) (q : I → ℝ) : Prop :=
  (∀ i, CanRun (p i) (ds i) (b i) (q i)) ∧ X ≤ ∑ i, q i

/-- Feasibility separates the tank vetoes, idle viability and pool size. -/
theorem districtPlan_iff (hp : ∀ i, Positive (p i)) {X : ℝ} (hX : 0 ≤ X) :
    (∃ q, DistrictPlan p ds b X q) ↔
      (∀ i, tank (ds i) (b i) ≤ (p i).capacity) ∧
      (∀ i, 0 ≤ stationCaps p ds b i) ∧ X ≤ ∑ i, stationCaps p ds b i := by
  constructor
  · rintro ⟨q, hq, hsum⟩
    have h := fun i => (canRun_iff _ _ _ (hp i) _).mp (hq i)
    exact ⟨fun i => (h i).2.2, fun i => (h i).1.trans (h i).2.1,
      hsum.trans (Finset.sum_le_sum fun i _ => (h i).2.1)⟩
  · rintro ⟨ht, hc, hs⟩
    obtain ⟨q, hq, hle, he⟩ := exists_isFeasible_iff.mpr ⟨hc, hX, hs⟩
    exact ⟨q, fun i => (canRun_iff _ _ _ (hp i) _).mpr ⟨hq i, hle i, ht i⟩, he.ge⟩

/-- A metered excess is charged at twice the common half-marginal cost.
This bound also applies to schedules with a different total. -/
theorem dispatch_wear_gap (hp : ∀ i, Positive (p i)) {η : I → ℝ} (hη : ∀ i, 0 < η i)
    {X μ : ℝ} (hμX : ∑ i, clipped η (stationCaps p ds b) μ i = X)
    {q : I → ℝ} (hq : DistrictPlan p ds b X q) :
    (∑ i, η i * (q i - clipped η (stationCaps p ds b) μ i) ^ 2) +
      2 * μ * ((∑ i, q i) - X) ≤ cost η q - cost η (clipped η (stationCaps p ds b) μ) := by
  rw [← hμX, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib,
    cost, cost, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hcap : q i ≤ stationCaps p ds b i :=
    ((canRun_iff _ _ _ (hp i) _).mp (hq.1 i)).2.1
  have h := multiplier_term_nonneg (μ := μ) (hη i) hcap
  rw [clipped_apply]
  linarith only [h]

/-- Exact shared wear budget. A supplied nonnegative multiplier can be
checked by summing its clipped diversions, without searching over plans. -/
theorem dispatch_budget_iff (hp : ∀ i, Positive (p i)) {η : I → ℝ} (hη : ∀ i, 0 < η i)
    (ht : ∀ i, tank (ds i) (b i) ≤ (p i).capacity)
    (hc : ∀ i, 0 ≤ stationCaps p ds b i) {X μ : ℝ}
    (hμ : 0 ≤ μ) (hμX : ∑ i, clipped η (stationCaps p ds b) μ i = X) (B : ℝ) :
    (∃ q, DistrictPlan p ds b X q ∧ cost η q ≤ B) ↔
      cost η (clipped η (stationCaps p ds b) μ) ≤ B := by
  constructor
  · rintro ⟨q, hq, hB⟩
    have hn : 0 ≤ ∑ i, η i * (q i - clipped η (stationCaps p ds b) μ i) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hη i).le (sq_nonneg _)
    have he := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hμ) (sub_nonneg.mpr hq.2)
    exact (sub_nonneg.mp ((add_nonneg hn he).trans
      (dispatch_wear_gap p ds b hp hη hμX hq))).trans hB
  · intro hB
    have hf := isFeasible_clipped hη hc hμ hμX
    exact ⟨_, ⟨fun i => (canRun_iff _ _ _ (hp i) _).mpr
      ⟨hf.1 i, hf.2.1 i, ht i⟩, hμX.ge⟩, hB⟩

/-- The certificate always exists for a physically feasible district.
All clearing multipliers give the same dispatch, including at full capacity. -/
theorem dispatch_certificate (hp : ∀ i, Positive (p i)) {η : I → ℝ} (hη : ∀ i, 0 < η i)
    {X : ℝ} (hX : 0 ≤ X) (h : ∃ q, DistrictPlan p ds b X q) :
    ∃ μ : ℝ, 0 ≤ μ ∧ (∑ i, clipped η (stationCaps p ds b) μ i) = X ∧
      (∀ B : ℝ, (∃ q, DistrictPlan p ds b X q ∧ cost η q ≤ B) ↔
        cost η (clipped η (stationCaps p ds b) μ) ≤ B) ∧
      ∀ ν : ℝ, 0 ≤ ν → (∑ i, clipped η (stationCaps p ds b) ν i) = X →
        clipped η (stationCaps p ds b) ν = clipped η (stationCaps p ds b) μ := by
  obtain ⟨ht, hc, hs⟩ := (districtPlan_iff p ds b hp hX).mp h
  obtain ⟨v, hv, hu⟩ := QuadraticKnapsack.existsUnique_isOptimal hη hc hX hs
  obtain ⟨μ, hμ, hμX, hvμ⟩ := (QuadraticKnapsack.isOptimal_iff hη hc).mp hv
  exact ⟨μ, hμ, hμX, dispatch_budget_iff p ds b hp hη ht hc hμ hμX,
    fun ν hν hνX => (hu _ (isOptimal_clipped hη hc hν hνX)).trans hvμ⟩

/-- Two viable stations with limits 1 and 4 and unit wear weights must
spend at least 5 for three units. Diversions (1,2) attain that budget. -/
theorem two_station_threshold (a : Fin 2 → Data) (d : Fin 2 → List Day) (k : Fin 2 → ℕ)
    (ha : ∀ i, Positive (a i)) (ht : ∀ i, tank (d i) (k i) ≤ (a i).capacity)
    (h₀ : stationCaps a d k 0 = 1) (h₁ : stationCaps a d k 1 = 4) (B : ℝ) :
    (∃ q, DistrictPlan a d k 3 q ∧ cost (fun _ => 1) q ≤ B) ↔ 5 ≤ B := by
  have hc : ∀ i, 0 ≤ stationCaps a d k i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [h₀]; norm_num
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change 0 ≤ stationCaps a d k 1
      rw [h₁]; norm_num
  have hsum : (∑ i, clipped (fun _ => 1) (stationCaps a d k) 2 i) = 3 := by
    norm_num [Fin.sum_univ_two, clipped_apply, h₀, h₁, min_def]
  rw [dispatch_budget_iff a d k ha (fun _ => one_pos) ht hc (by norm_num) hsum]
  norm_num [cost, Fin.sum_univ_two, clipped_apply, h₀, h₁, min_def]

end AgriLib.WaterIrrigation.Station
