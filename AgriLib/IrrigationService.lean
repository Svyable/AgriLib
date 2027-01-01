-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.WaterIrrigation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fair irrigation with field-specific losses and diversion caps

Water is divisible. A field receiving diversion x gets e*x usable water.
A common service fraction is measured against net crop needs after rain.
Surplus at a field cannot compensate for a shortfall elsewhere.
-/

@[expose] public section
namespace AgriLib.WaterIrrigation

variable {F : Type*} [Fintype F] (n e cap : F → ℝ)

/-- Feasibility reduces to the gross district budget and each local gate.
The proportional gross allocation witnesses sufficiency, including dry fields. -/
theorem service_iff (hn : ∀ i, 0 ≤ n i) (he : ∀ i, 0 < e i)
    {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    (∃ x : F → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ cap i) ∧ (∑ i, x i) ≤ s ∧
      allocationDeficit (fun i => r * n i) (fun i => e i * x i) = 0) ↔
    r * (∑ i, grossIrrigationDemand (n i) (e i)) ≤ s ∧
      ∀ i, r * grossIrrigationDemand (n i) (e i) ≤ cap i := by
  have eq (i : F) : r * grossIrrigationDemand (n i) (e i) = r * n i / e i :=
    (mul_div_assoc _ _ _).symm
  constructor
  · rintro ⟨x, hx, hs, hz⟩
    have each := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (f := fun i => max 0 (r * n i - e i * x i))
      (fun i _ => le_max_left _ _)).mp hz
    have lower (i : F) : r * grossIrrigationDemand (n i) (e i) ≤ x i := by
      rw [eq, div_le_iff₀ (he i), mul_comm (x i)]
      exact sub_nonpos.mp ((le_max_right _ _).trans (each i (Finset.mem_univ i)).le)
    rw [Finset.mul_sum]
    exact ⟨(Finset.sum_le_sum fun i _ => lower i).trans hs,
      fun i => (lower i).trans (hx i).2⟩
  · rintro ⟨hs, hc⟩
    refine ⟨fun i => r * grossIrrigationDemand (n i) (e i), fun i =>
      ⟨mul_nonneg hr (div_nonneg (hn i) (he i).le), hc i⟩, ?_, ?_⟩
    · rwa [← Finset.mul_sum]
    · apply Finset.sum_eq_zero
      intro i _
      dsimp only
      rw [eq, mul_comm (e i), div_mul_cancel₀ _ (he i).ne', sub_self, max_self]

/-- The most restrictive of the district budget and all gate ratios is attainable.
Positive need is required only for this ratio form of the certificate. -/
theorem best_service [Nonempty F] (hn : ∀ i, 0 < n i) (he : ∀ i, 0 < e i)
    (hc : ∀ i, 0 ≤ cap i) {s : ℝ} (hs : 0 ≤ s) :
    let g := fun i => grossIrrigationDemand (n i) (e i)
    IsGreatest {r : ℝ | 0 ≤ r ∧ r ≤ 1 ∧ ∃ x : F → ℝ,
      (∀ i, 0 ≤ x i ∧ x i ≤ cap i) ∧ (∑ i, x i) ≤ s ∧
        allocationDeficit (fun i => r * n i) (fun i => e i * x i) = 0}
      (min 1 (min (s / ∑ i, g i) (Finset.univ.inf' Finset.univ_nonempty
        (fun i => cap i / g i)))) := by
  intro g
  have hg (i : F) : 0 < g i := div_pos (hn i) (he i)
  have ht : 0 < ∑ i, g i := Finset.sum_pos (fun i _ => hg i) Finset.univ_nonempty
  have bound (r : ℝ) :
      r ≤ min 1 (min (s / ∑ i, g i)
        (Finset.univ.inf' Finset.univ_nonempty (fun i => cap i / g i))) ↔
      r ≤ 1 ∧ r * (∑ i, g i) ≤ s ∧ ∀ i, r * g i ≤ cap i := by
    simp only [le_min_iff, Finset.le_inf'_iff, Finset.mem_univ, forall_const,
      le_div_iff₀ ht, le_div_iff₀ (hg _)]
  have h0 := (bound 0).mpr ⟨zero_le_one, by simpa using hs, fun i => by simpa using hc i⟩
  have h := (bound _).mp le_rfl
  refine ⟨⟨h0, h.1, (service_iff n e cap (fun i => (hn i).le) he h0 s).mpr h.2⟩, ?_⟩
  rintro r ⟨hr, hr1, hx⟩
  exact (bound r).mpr ⟨hr1, (service_iff n e cap (fun i => (hn i).le) he hr s).mp hx⟩

end AgriLib.WaterIrrigation
