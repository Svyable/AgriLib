-- SPDX-License-Identifier: 0BSD
module

public import FreightOnly
public import SharingExample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Distinguish physically attainable emergency transport from replacement
grain purchases in the unchanged two-farm example. -/

public section
namespace AgriLibTest.Sharing
open AgriLib.Cooperative.Sharing AgriLib.Logistics AgriLib.SeasonsStorage

theorem road_freight (x : ℝ) :
    freight (fun _ _ => 1) (fun _ _ => 3) (road x) = 3 * x := by
  simp [freight, routeCost, road] <;> ring

/-- With four tonnes of required transfer and nonnegative freight, $12 is
the exact cheapest physically feasible plan at every adequate road capacity. -/
theorem road_minimum_freight {C : ℝ} (hC : 4 ≤ C) :
    IsLeast {b | ∃ f ∈ Set.Icc 0 (road C),
      (∀ i, survives (farms i) (receipt f i)) ∧
      b = freight (fun _ _ => 1) (fun _ _ => 3) f} 12 := by
  constructor
  · refine ⟨road 4, routes (by norm_num) hC,
      fun i => (survives_iff _ (rates i) _).mpr ⟨fits i, ?_⟩, ?_⟩
    · cases i
      · rw [needs.1, (balances _).1]
        norm_num
      · rw [needs.2, (balances _).2]
    · rw [road_freight]
      norm_num
  · rintro _ ⟨f, hf, hs, rfl⟩
    have h := ((survives_iff _ (rates true) _).mp (hs true)).2
    rw [needs.2, one_way hf, (balances _).2] at h
    rw [one_way hf, road_freight]
    linarith

/-- Abundant money cannot substitute for a missing route in the no-purchase
model. Allowing replacement grain instead attains a $40 bill on the very
same zero-capacity network. -/
theorem zero_road_money :
    (¬ shares farms (road 0)) ∧
      ∃ (f : Bool → Bool → ℝ) (z : Bool → ℝ), proposal farms (road 0) f z ∧
        expense (fun _ => 10) (fun _ _ => 1) (fun _ _ => 3) f z = 40 := by
  constructor
  · intro h
    have hh := (sharing_threshold 0).mp h
    norm_num at hh
  · have hL : ∀ i j, 0 ≤ road 0 i j := (routes (by norm_num : 0 ≤ (0 : ℝ)) le_rfl).1
    have h := optimal_expense farms (road 0) (fun _ => 10) (fun _ _ => 1)
      (fun _ _ => 3) rates fits hL (fun _ => by norm_num)
    rw [paid_road (by norm_num : 0 ≤ (0 : ℝ))] at h
    obtain ⟨f, z, hp, he⟩ := h.1
    refine ⟨f, z, hp, ?_⟩
    norm_num at he
    exact he.symm

end AgriLibTest.Sharing
