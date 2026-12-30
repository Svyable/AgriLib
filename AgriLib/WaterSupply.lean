-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.WaterIrrigation
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A021–A026 · Irrigation from rainfall to the electric bill

The pump head, conversion, energy tariff and delivery efficiency are constant over
a single planning interval. The fixed fee is owed even at zero use. The final
certificate inverts three simultaneous limits, with no discretization of volume.
All quantities are model inputs. Use consistent units for demand, rain and delivery.
-/

@[expose] public section

namespace AgriLib.WaterIrrigation

theorem netIrrigationDemand_antitone (d : ℝ) {r s : ℝ} (h : r ≤ s) :
    netIrrigationDemand d s ≤ netIrrigationDemand d r := by
  unfold netIrrigationDemand
  have hs : d - s ≤ d - r := by linarith
  exact max_le (le_max_left _ _) (hs.trans (le_max_right _ _))

theorem netIrrigationDemand_zero_iff (d r : ℝ) :
    netIrrigationDemand d r = 0 ↔ d ≤ r := by
  unfold netIrrigationDemand
  constructor
  · intro h
    exact sub_nonpos.mp ((le_max_right _ _).trans h.le)
  · intro h
    exact max_eq_left (sub_nonpos.mpr h)

theorem net_le_grossIrrigationDemand {n e : ℝ} (hn : 0 ≤ n) (he : 0 < e) (hu : e ≤ 1) :
    n ≤ grossIrrigationDemand n e := by
  unfold grossIrrigationDemand
  apply (le_div_iff₀ he).mpr
  exact (mul_le_mul_of_nonneg_left hu hn).trans (mul_one n).le

theorem grossIrrigationDemand_delivers (n : ℝ) {e : ℝ} (he : 0 < e) :
    e * grossIrrigationDemand n e = n := by
  unfold grossIrrigationDemand
  rw [mul_comm, div_mul_cancel₀ _ he.ne']

theorem waterBalance_extra_release (o i r v a s δ : ℝ) :
    waterBalance o i r (v + δ) a s = waterBalance o i r v a s - δ := by
  unfold waterBalance
  ring

theorem waterBalance_nonneg_iff (o i r v a s : ℝ) :
    0 ≤ waterBalance o i r v a s ↔ v + a + s ≤ o + i + r := by
  unfold waterBalance
  constructor <;> intro h <;> linarith

theorem work_le_pumpEnergy {ρ g v h e : ℝ} (hρ : 0 ≤ ρ) (hg : 0 ≤ g)
    (hv : 0 ≤ v) (hh : 0 ≤ h) (he : 0 < e) (hu : e ≤ 1) :
    ρ * g * v * h ≤ pumpEnergy ρ g v h e :=
  net_le_grossIrrigationDemand (mul_nonneg (mul_nonneg (mul_nonneg hρ hg) hv) hh) he hu

/-- The coefficient is the input energy per unit diverted. -/
theorem pumpEnergy_eq_volume_mul (ρ g v h e : ℝ) :
    pumpEnergy ρ g v h e = v * pumpEnergy ρ g 1 h e := by
  unfold pumpEnergy
  ring

theorem pumpEnergy_add (ρ g u v h e : ℝ) :
    pumpEnergy ρ g (u + v) h e = pumpEnergy ρ g u h e + pumpEnergy ρ g v h e := by
  unfold pumpEnergy
  ring

theorem pumpingCost_mono {u v c t : ℝ} (f : ℝ) (hc : 0 < c) (ht : 0 ≤ t) (huv : u ≤ v) :
    pumpingCost u c t f ≤ pumpingCost v c t f := by
  unfold pumpingCost
  have divBound := (div_le_div_iff₀ hc hc).mpr (mul_le_mul_of_nonneg_right huv hc.le)
  have h := mul_le_mul_of_nonneg_right divBound ht
  linarith

theorem pumpingCost_zero (c t f : ℝ) : pumpingCost 0 c t f = f := by
  simp [pumpingCost]

theorem waterUseProductivity_le_iff (x y : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    waterUseProductivity x u ≤ waterUseProductivity y v ↔ x * v ≤ y * u :=
  div_le_div_iff₀ hu hv

theorem waterUseProductivity_eq_iff (x y : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    waterUseProductivity x u = waterUseProductivity y v ↔ x * v = y * u := by
  rw [le_antisymm_iff, waterUseProductivity_le_iff x y hu hv,
    waterUseProductivity_le_iff y x hv hu, le_antisymm_iff]

/-- The raw limit may be negative, certifying infeasibility even at zero pumping. -/
noncomputable def diversionLimit (water energy budget unitEnergy conversion tariff fee : ℝ) : ℝ :=
  min water (min (energy / unitEnergy) ((budget - fee) / (unitEnergy / conversion * tariff)))

/-- Exact simultaneous cap from a water allotment, an energy quota and a bill budget.
A positive energy intensity and positive marginal price are needed for this inverse. -/
theorem pump_caps_iff {ρ g h e c t : ℝ} (water energy budget f v : ℝ)
    (hp : 0 < pumpEnergy ρ g 1 h e) (hc : 0 < c) (ht : 0 < t) :
    (v ≤ water ∧ pumpEnergy ρ g v h e ≤ energy ∧
      pumpingCost (pumpEnergy ρ g v h e) c t f ≤ budget) ↔
    v ≤ diversionLimit water energy budget (pumpEnergy ρ g 1 h e) c t f := by
  have rate := mul_pos (div_pos hp hc) ht
  have bill : pumpingCost (pumpEnergy ρ g v h e) c t f =
      f + v * (pumpEnergy ρ g 1 h e / c * t) := by
    rw [pumpEnergy_eq_volume_mul ρ g v h e]
    unfold pumpingCost
    ring
  have charge : ∀ z : ℝ, f + z ≤ budget ↔ z ≤ budget - f := by
    intro z
    constructor <;> intro hz <;> linarith
  rw [bill, charge, pumpEnergy_eq_volume_mul ρ g v h e, diversionLimit, le_min_iff, le_min_iff,
    le_div_iff₀ hp, le_div_iff₀ rate]

/-- The upper endpoint itself works whenever it is nonnegative. A single comparison
also detects the impossible case in which even zero volume breaches a cap. -/
theorem irrigation_feasible_iff {ρ g h e c t : ℝ} (water energy budget f demand rain delivery : ℝ)
    (hp : 0 < pumpEnergy ρ g 1 h e) (hc : 0 < c) (ht : 0 < t) (hd : 0 < delivery) :
    (∃ v, 0 ≤ v ∧ netIrrigationDemand demand rain ≤ v * delivery ∧
      v ≤ water ∧ pumpEnergy ρ g v h e ≤ energy ∧
      pumpingCost (pumpEnergy ρ g v h e) c t f ≤ budget) ↔
    grossIrrigationDemand (netIrrigationDemand demand rain) delivery ≤
      diversionLimit water energy budget (pumpEnergy ρ g 1 h e) c t f := by
  unfold grossIrrigationDemand
  rw [div_le_iff₀ hd]
  constructor
  · rintro ⟨v, _, hneed, hcaps⟩
    have bound := (pump_caps_iff water energy budget f v hp hc ht).mp hcaps
    exact hneed.trans (mul_le_mul_of_nonneg_right bound hd.le)
  · intro hneed
    have hnet : 0 ≤ netIrrigationDemand demand rain := le_max_left _ _
    have hn := (div_le_iff₀ hd).mpr (hnet.trans hneed)
    rw [zero_div] at hn
    exact ⟨_, hn, hneed, (pump_caps_iff water energy budget f _ hp hc ht).mpr le_rfl⟩

end AgriLib.WaterIrrigation
