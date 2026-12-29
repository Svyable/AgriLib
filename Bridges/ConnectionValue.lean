-- SPDX-License-Identifier: 0BSD
module

public import SharingCuts
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Economic value of access to a transport network relative to isolation.
Local replacement grain is unlimited at the given nonnegative prices.
Freight is linear, and the connection fee is paid once for the whole plan. -/

@[expose] public noncomputable section
namespace AgriLib.Cooperative.Sharing
open AgriLib.SeasonsStorage AgriLib.Logistics
variable {I : Type*} [Fintype I]
variable (a : I → Farm) (L : I → I → ℝ) (p : I → ℝ) (km rate : I → I → ℝ)

/-- A proposal includes routes and actual replacement purchases. -/
def proposal (f : I → I → ℝ) (z : I → ℝ) : Prop :=
  f ∈ Set.Icc 0 L ∧ ∀ i, 0 ≤ z i ∧ survives (a i) (receipt f i + z i)

def expense (f : I → I → ℝ) (z : I → ℝ) : ℝ :=
  ∑ i, (p i * z i + ∑ j, routeCost (f i j) (km i j) (rate i j) 0)

def bestBill : ℝ := sInf (bill a p km rate '' Set.Icc 0 L)

theorem bestBill_least (hL : ∀ i j, 0 ≤ L i j) :
    IsLeast (bill a p km rate '' Set.Icc 0 L) (bestBill a L p km rate) := by
  have cont : Continuous (bill a p km rate) := by
    unfold bill purchase stockShortfall receipt hubBalance routeCost
    fun_prop
  obtain ⟨f,hf,hm⟩ := (isCompact_Icc (a := 0) (b := L)).exists_isMinOn
    ⟨0,le_rfl,hL⟩ cont.continuousOn
  have h : IsLeast (bill a p km rate '' Set.Icc 0 L) (bill a p km rate f) := by
    refine ⟨⟨f,hf,rfl⟩,?_⟩
    rintro _ ⟨g,hg,rfl⟩
    exact hm hg
  rw [bestBill,h.csInf_eq]
  exact h

theorem optimal_expense (hr : ∀ i, ∀ t ∈ (a i).future, 0 < t.1)
    (hc : ∀ i, room (a i)) (hL : ∀ i j, 0 ≤ L i j) (hp : ∀ i, 0 ≤ p i) :
    IsLeast {b | ∃ f z, proposal a L f z ∧ b = expense p km rate f z}
      (bestBill a L p km rate) := by
  have opt := bestBill_least a L p km rate hL
  constructor
  · obtain ⟨f,hf,he⟩ := opt.1
    exact ⟨f,purchase a f,⟨hf,fun i => (purchase_le_iff a f i (hr i) (hc i) _).mp le_rfl⟩,he.symm⟩
  · rintro b ⟨f,z,⟨hf,hz⟩,rfl⟩
    have h : bestBill a L p km rate ≤ bill a p km rate f := opt.2 ⟨f,hf,rfl⟩
    exact h.trans (Finset.sum_le_sum fun i _ => add_le_add
      (mul_le_mul_of_nonneg_left ((purchase_le_iff a f i (hr i) (hc i) _).mpr (hz i)) (hp i)) le_rfl)

theorem isolation :
    bestBill a 0 p km rate = ∑ i, p i * max 0 (need (a i)) := by
  obtain ⟨f,hf,he⟩ := (bestBill_least a 0 p km rate (fun _ _ => le_rfl)).1
  have hz : f = 0 := le_antisymm hf.2 hf.1
  rw [← he,hz]
  simp [bill,purchase,receipt,stockShortfall,hubBalance,routeCost]

theorem extra_links_save {M : I → I → ℝ} (hL : ∀ i j, 0 ≤ L i j) (h : L ≤ M) :
    bestBill a M p km rate ≤ bestBill a L p km rate := by
  obtain ⟨f,hf,he⟩ := (bestBill_least a L p km rate hL).1
  exact (bestBill_least a M p km rate (fun i j => (hL i j).trans (h i j))).2
    ⟨f,⟨hf.1,hf.2.trans h⟩,he⟩

/-- The exact largest fee that can be paid without raising the isolated bill. -/
theorem connection_fee (hr : ∀ i, ∀ t ∈ (a i).future, 0 < t.1)
    (hc : ∀ i, room (a i)) (hL : ∀ i j, 0 ≤ L i j) (hp : ∀ i, 0 ≤ p i) :
    IsGreatest {k | ∃ f z, proposal a L f z ∧
      k + expense p km rate f z ≤ ∑ i, p i * max 0 (need (a i))}
      (bestBill a 0 p km rate - bestBill a L p km rate) := by
  have h := optimal_expense a L p km rate hr hc hL hp
  rw [isolation]
  constructor
  · obtain ⟨f,z,hf,he⟩ := h.1
    exact ⟨f,z,hf,by rw [← he,sub_add_cancel]⟩
  · rintro k ⟨f,z,hf,hb⟩
    have he : bestBill a L p km rate ≤ expense p km rate f z := h.2 ⟨f,z,hf,rfl⟩
    linarith

/-- At a common price and zero freight, one worst cut determines the bill. -/
theorem free_freight [DecidableEq I] (hr : ∀ i, ∀ t ∈ (a i).future, 0 < t.1)
    (hc : ∀ i, room (a i)) (hL : ∀ i j, 0 ≤ L i j) {u : ℝ} (hu : 0 ≤ u) :
    bestBill a L (fun _ => u) km 0 =
      u * MathEconLib.Examples.AidEntry.price L (fun i => need (a i)) := by
  have h := optimal_expense a L (fun _ => u) km 0 hr hc hL (fun _ => hu)
  have vol := least_external a L hr hL hc
  have he (f : I → I → ℝ) (z : I → ℝ) :
      expense (fun _ => u) km 0 f z = u * ∑ i, z i := by
    simp [expense,routeCost,Finset.mul_sum]
  apply le_antisymm
  · obtain ⟨f,hf,z,hz,hs,hb⟩ := vol.1
    exact h.2 ⟨f,z,⟨hf,fun i => ⟨hz i,hs i⟩⟩,by rw [hb,he]⟩
  · obtain ⟨f,z,⟨hf,hz⟩,hb⟩ := h.1
    rw [hb,he]
    exact mul_le_mul_of_nonneg_left
      (vol.2 ⟨f,hf,z,fun i => (hz i).1,fun i => (hz i).2,rfl⟩) hu

end AgriLib.Cooperative.Sharing
