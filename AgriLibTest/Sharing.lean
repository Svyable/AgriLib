-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.Sharing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.BigOperators

/-! The receiving farm can meet today's order alone. Four tonnes must arrive
now to protect the next order, since only half the carried grain survives. -/
@[expose] public noncomputable section
namespace AgriLibTest.Sharing
open AgriLib.Cooperative.Sharing AgriLib.SeasonsStorage AgriLib.Logistics

def farms : Bool → Farm
  | false => ⟨8,3/4,1,2,8,[]⟩
  | true => ⟨4,1/2,0,0,6,[(1/2,0,3)]⟩

def road (x : ℝ) (i j : Bool) : ℝ := if !i && j then x else 0

theorem rates (i : Bool) : ∀ t ∈ (farms i).future, 0 < t.1 := by
  cases i <;> simp [farms]

theorem fits (i : Bool) : room (farms i) := by
  cases i <;> norm_num [room,farms,removalCapacity,openingReserve,stockShortfall,max_def]

theorem needs : need (farms false) = -5 ∧ need (farms true) = 4 := by
  norm_num [farms,need,openingReserve,balance,stockAfterFlow,retainedStock,stockShortfall,max_def]

theorem routes {x C : ℝ} (hx : 0 ≤ x) (hc : x ≤ C) : road x ∈ Set.Icc 0 (road C) := by
  constructor <;> intro i j <;> cases i <;> cases j <;> simp [road,hx,hc]

theorem one_way {C : ℝ} {f : Bool → Bool → ℝ} (hf : f ∈ Set.Icc 0 (road C)) :
    f = road (f false true) := by
  funext i j
  have hu := hf.2 i j
  have hl : 0 ≤ f i j := hf.1 i j
  cases i <;> cases j <;> simp [road] at hu ⊢ <;> linarith

theorem balances (x : ℝ) : receipt (road x) false = -x ∧ receipt (road x) true = x := by
  simp [receipt,hubBalance,road]

theorem sharing_threshold (C : ℝ) : shares farms (road C) ↔ 4 ≤ C := by
  constructor
  · rintro ⟨f,hf,ha⟩
    have h := ((survives_iff _ (rates true) _).mp (ha true)).2
    rw [needs.2,one_way hf,(balances _).2] at h
    exact h.trans (hf.2 false true)
  · intro h
    refine ⟨road 4,routes (by norm_num) h,fun i => (survives_iff _ (rates i) _).mpr ⟨fits i,?_⟩⟩
    cases i
    · rw [needs.1,(balances _).1]; norm_num
    · rw [needs.2,(balances _).2]

theorem room_obstruction : ∀ x, ¬ survives { farms true with capacity := 5 } x := by
  intro x
  rw [survives_iff _ (by simp [farms])]
  norm_num [room,farms,removalCapacity,openingReserve,stockShortfall,max_def]

end AgriLibTest.Sharing
