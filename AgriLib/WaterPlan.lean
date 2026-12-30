-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.WaterSupply
public import AgriLib.WaterTariff
public import AgriLib.WaterDistribution
public import AgriLib.Reservoir
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Irrigating today without sacrificing the future

The district takes a single diversion today, before any future weather.
Today's available volume includes new inflows. It can go directly to fields
or be spilled before enforcing capacity on the carry. The two bills have
separate budgets and both fixed fees are owed. Future net draws are fixed
by the calendar. Water delivered to the farms is freely divisible.
-/

@[expose] public noncomputable section
namespace AgriLib.WaterIrrigation.Station
open AgriLib.WaterIrrigation.Drought

/-- Physical and financial constraints of today's pumping station. -/
structure Data where
  available : ℝ
  capacity : ℝ
  allotment : ℝ
  density : ℝ
  gravity : ℝ
  head : ℝ
  efficiency : ℝ
  energy : ℝ
  conversion : ℝ
  powerRate : ℝ
  powerFee : ℝ
  powerBudget : ℝ
  blockSize : ℝ
  firstRate : ℝ
  nextRate : ℝ
  waterFee : ℝ
  waterBudget : ℝ

variable (p : Data) (ds : List Day) (b : ℕ)

def energyFor (q : ℝ) : ℝ := pumpEnergy p.density p.gravity q p.head p.efficiency

def Positive : Prop :=
  0 < energyFor p 1 ∧ 0 < p.conversion ∧ 0 < p.powerRate ∧
  0 < p.firstRate ∧ 0 < p.nextRate

/-- The physical, economic and future service constraints before inversion. -/
def CanRun (q : ℝ) : Prop :=
  0 ≤ q ∧ q ≤ p.allotment ∧ energyFor p q ≤ p.energy ∧
  pumpingCost (energyFor p q) p.conversion p.powerRate p.powerFee ≤ p.powerBudget ∧
  tieredWaterBill q p.blockSize p.firstRate p.nextRate p.waterFee ≤ p.waterBudget ∧
  ∃ t, t ≤ p.available - q ∧ Serves p.capacity ds b t

/-- A negative signed cap rules out even an idle, fee-paying station. -/
def limit : ℝ :=
  min (diversionLimit p.allotment p.energy p.powerBudget (energyFor p 1)
      p.conversion p.powerRate p.powerFee)
    (min (waterVolumeAtBudget p.waterBudget p.blockSize p.firstRate p.nextRate p.waterFee)
      (p.available - need ds b))

/-- Money and today's stock affect the cap. Future tank size is an independent veto. -/
theorem canRun_iff (hp : Positive p) (q : ℝ) :
    CanRun p ds b q ↔ 0 ≤ q ∧ q ≤ limit p ds b ∧ tank ds b ≤ p.capacity := by
  obtain ⟨he,hc,hr,hf,hn⟩ := hp
  have pump := pump_caps_iff p.allotment p.energy p.powerBudget p.powerFee q
    (show 0 < pumpEnergy p.density p.gravity 1 p.head p.efficiency from he) hc hr
  have bill := waterBill_le_iff hf hn q p.waterBudget p.blockSize p.waterFee
  rw [CanRun, limit, le_min_iff, le_min_iff]
  constructor
  · rintro ⟨h0,ha,hu,hpwr,hw,t,ht,hs⟩
    obtain ⟨hl,_,hk⟩ := (serves_iff _ _ _ _).1 hs
    exact ⟨h0, ⟨pump.mp ⟨ha,hu,hpwr⟩, bill.mp hw, by linarith⟩, hk⟩
  · rintro ⟨h0,⟨hm,hw,hl⟩,hk⟩
    obtain ⟨ha,hu,hpwr⟩ := pump.mpr hm
    exact ⟨h0, ha, hu, hpwr, bill.mpr hw, need ds b, by linarith,
      (least_opening ds b p.capacity hk).1⟩

theorem feasible_iff (hp : Positive p) :
    (∃ q, CanRun p ds b q) ↔ 0 ≤ limit p ds b ∧ tank ds b ≤ p.capacity := by
  constructor
  · rintro ⟨q,hq⟩
    obtain ⟨h0,hl,hc⟩ := (canRun_iff p ds b hp q).mp hq
    exact ⟨h0.trans hl,hc⟩
  · rintro ⟨hl,hc⟩
    exact ⟨_, (canRun_iff p ds b hp _).mpr ⟨hl,le_rfl,hc⟩⟩

variable {F : Type*} [Fintype F] (n : F → ℝ) (e : ℝ)

/-- Achievable farm-level shortfalls after one common delivery loss. -/
def Shortfalls : Set ℝ :=
  {d | ∃ q, ∃ x : F → ℝ, CanRun p ds b q ∧ (∀ i, 0 ≤ x i) ∧
    (∑ i, x i) = q * e ∧ allocationDeficit n x = d}

/-- Exact minimum aggregate deficit over all diversions and all farm deliveries,
with an attaining plan even if all needs vanish or the cap is exactly zero. -/
theorem least_shortfall [Nonempty F] (hp : Positive p) (hn : ∀ i, 0 ≤ n i)
    (he : 0 ≤ e) (h : ∃ q, CanRun p ds b q) :
    IsLeast (Shortfalls p ds b n e) (max 0 ((∑ i, n i) - limit p ds b * e)) := by
  obtain ⟨h0,hC⟩ := (feasible_iff p ds b hp).mp h
  constructor
  · obtain ⟨y,hy,hs,hd⟩ := allocationDeficit_optimum n hn _ (mul_nonneg h0 he)
    exact ⟨_, y, (canRun_iff p ds b hp _).mpr ⟨h0,le_rfl,hC⟩, hy, hs, hd⟩
  · rintro d ⟨q,x,hq,_,hs,rfl⟩
    have hv := mul_le_mul_of_nonneg_right ((canRun_iff p ds b hp q).mp hq).2.1 he
    refine le_trans ?_ (allocationDeficit_ge_gap n x)
    rw [hs]
    exact max_le_max le_rfl (by linarith)

/-- The three distinct reasons full service can fail are too little future
storage, too little available water, or a binding contract or pump limit. -/
theorem full_service_iff [Nonempty F] (hp : Positive p) (hn : ∀ i, 0 ≤ n i)
    (he : 0 < e) :
    0 ∈ Shortfalls p ds b n e ↔ tank ds b ≤ p.capacity ∧
      grossIrrigationDemand (∑ i, n i) e ≤ limit p ds b := by
  rw [grossIrrigationDemand, div_le_iff₀ he]
  constructor
  · rintro ⟨q,x,hq,_,hs,hd⟩
    have ht := allocationDeficit_ge_gap n x
    rw [hs,hd] at ht
    obtain ⟨_,hl,hc⟩ := (canRun_iff p ds b hp q).mp hq
    exact ⟨hc, (sub_nonpos.mp ((le_max_right _ _).trans ht)).trans
      (mul_le_mul_of_nonneg_right hl he.le)⟩
  · rintro ⟨hc,hl⟩
    have ht : 0 ≤ ∑ i, n i := Finset.sum_nonneg fun i _ => hn i
    have hm := (div_le_iff₀ he).mpr (ht.trans hl)
    rw [zero_div] at hm
    have h := (least_shortfall p ds b n e hp hn he.le
      ((feasible_iff p ds b hp).2 ⟨hm,hc⟩)).1
    rwa [max_eq_left (sub_nonpos.mpr hl)] at h

end AgriLib.WaterIrrigation.Station
