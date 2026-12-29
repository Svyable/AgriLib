-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.Sharing
public import MathEconLibExamples.Choice.AidEntry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact cooperative transport for a single lossless settlement before
independent seasonal continuations. Cut capacity is oriented *into* a group. -/
@[expose] public noncomputable section
namespace AgriLib.Cooperative.Sharing

open MathEconLib.Examples.AidEntry AgriLib.SeasonsStorage AgriLib.Logistics
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (a : I → Farm) (L W : I → I → ℝ)

theorem sharing_iff (hr : ∀ i, ∀ t ∈ (a i).future, 0 < t.1)
    (hL : ∀ i j, 0 ≤ L i j) :
    shares a L ↔ (∀ i, room (a i)) ∧
      ∀ S : Finset I, ∑ i ∈ S, need (a i) ≤ incoming L S := by
  rw [← route_iff L (fun i => need (a i)) hL]
  have eq (f : I → I → ℝ) (i : I) :
      need (a i) ≤ receipt f i ↔ residual (fun j => need (a j)) f i ≤ 0 := by
    unfold MathEconLib.Examples.AidEntry.residual receipt hubBalance
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨f,hf,h⟩
    have b (i : I) := (survives_iff _ (hr i) _).mp (h i)
    exact ⟨fun i => (b i).1, f,hf,fun i => (eq f i).mp (b i).2⟩
  · rintro ⟨hc,f,hf,h⟩
    exact ⟨f,hf,fun i => (survives_iff _ (hr i) _).mpr ⟨hc i,(eq f i).mpr (h i)⟩⟩

/-- Additional capacity t times a prescribed directed road plan. -/
def expanded (t : ℝ) (i j : I) : ℝ := L i j + t * W i j

def deficit (S : Finset I) : ℝ := (∑ i ∈ S, need (a i)) - incoming L S

/-- Closed cuts are checked separately, so division by zero contributes no threshold. -/
def requiredScale : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun S : Finset I => max 0 (deficit a L S / incoming W S))

theorem incoming_expanded (t : ℝ) (S : Finset I) :
    incoming (expanded L W t) S = incoming L S + t * incoming W S := by
  simp only [incoming, expanded, Finset.sum_add_distrib, Finset.mul_sum]

theorem transport_iff (hr : ∀ i, ∀ z ∈ (a i).future, 0 < z.1)
    (hL : ∀ i j, 0 ≤ L i j) (hW : ∀ i j, 0 ≤ W i j) (t : ℝ) :
    (0 ≤ t ∧ shares a (expanded L W t)) ↔
      (∀ i, room (a i)) ∧ (∀ S, incoming W S = 0 → deficit a L S ≤ 0) ∧
      requiredScale a L W ≤ t := by
  have nn (S : Finset I) : 0 ≤ incoming W S :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hW _ _
  have he (ht : 0 ≤ t) := sharing_iff a (expanded L W t) hr
    (fun i j => add_nonneg (hL i j) (mul_nonneg ht (hW i j)))
  rw [requiredScale,Finset.sup'_le_iff]
  constructor
  · rintro ⟨ht,hs⟩
    obtain ⟨hc,hcut⟩ := (he ht).mp hs
    have hb (S : Finset I) : deficit a L S ≤ t * incoming W S := by
      have h := hcut S
      rw [incoming_expanded] at h
      unfold deficit
      linarith
    refine ⟨hc,fun S h => by simpa [h] using hb S,fun S _ => max_le ht ?_⟩
    rcases (nn S).eq_or_lt with hz | hp
    · simpa [← hz] using ht
    · exact (div_le_iff₀ hp).mpr (hb S)
  · rintro ⟨hc,hz,hmax⟩
    have ht := (max_le_iff.mp (hmax ∅ (Finset.mem_univ _))).1
    refine ⟨ht,(he ht).mpr ⟨hc,fun S => ?_⟩⟩
    rw [incoming_expanded]
    have hb : deficit a L S ≤ t * incoming W S := by
      rcases (nn S).eq_or_lt with h | h
      · simpa [← h] using hz S h.symm
      · exact (div_le_iff₀ h).mp (max_le_iff.mp (hmax S (Finset.mem_univ _))).2
    unfold deficit at hb
    linarith

theorem least_transport (hr : ∀ i, ∀ z ∈ (a i).future, 0 < z.1)
    (hL : ∀ i j, 0 ≤ L i j) (hW : ∀ i j, 0 ≤ W i j)
    (hc : ∀ i, room (a i)) (hz : ∀ S, incoming W S = 0 → deficit a L S ≤ 0) :
    IsLeast {t | 0 ≤ t ∧ shares a (expanded L W t)} (requiredScale a L W) :=
  ⟨(transport_iff a L W hr hL hW _).mpr ⟨hc,hz,le_rfl⟩,
    fun t ht => ((transport_iff a L W hr hL hW t).mp ht).2.2⟩

/-- External grain can be bought at each site. Price here is a volume in tonnes. -/
theorem least_external (hr : ∀ i, ∀ z ∈ (a i).future, 0 < z.1)
    (hL : ∀ i j, 0 ≤ L i j) (hc : ∀ i, room (a i)) :
    IsLeast {b | ∃ f ∈ Set.Icc 0 L, ∃ z : I → ℝ, (∀ i, 0 ≤ z i) ∧
      (∀ i, survives (a i) (receipt f i + z i)) ∧ b = ∑ i, z i}
      (price L (fun i => need (a i))) := by
  let d := fun i => need (a i)
  have eq (f : I → I → ℝ) (i : I) (x : ℝ) :
      survives (a i) (receipt f i + x) ↔ residual d f i ≤ x := by
    rw [survives_iff _ (hr i),and_iff_right (hc i)]
    unfold receipt hubBalance MathEconLib.Examples.AidEntry.residual d
    constructor <;> intro h <;> linarith
  have lower (z : I → ℝ) (f : I → I → ℝ) (hz : ∀ i, 0 ≤ z i)
      (hf : f ∈ Set.Icc 0 L) (h : ∀ i, residual d f i ≤ z i) :
      price L d ≤ ∑ i, z i := by
    have ht : delivers L d z (∑ i, z i) := ⟨z,f,⟨hz,le_rfl⟩,hf,le_rfl,h⟩
    exact (price_le L d _).mpr fun S =>
      (le_min_iff.mp ((delivers_iff L d z _ hL hz).mp ht S)).1
  constructor
  · let port := fun i => max 0 (d i)
    have hn (i : I) : 0 ≤ port i := le_max_left _ _
    have hd : delivers L d port (price L d) := by
      apply (delivers_iff L d port _ hL hn).mpr
      intro S
      exact le_min ((price_le L d _).mp le_rfl S)
        ((sub_le_self _ (show 0 ≤ incoming L S from
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hL _ _)).trans
          (Finset.sum_le_sum fun _ _ => le_max_right _ _))
    obtain ⟨z,f,hz,hf,hb,h⟩ := hd
    exact ⟨f,hf,z,hz.1,fun i => (eq f i _).mpr (h i),le_antisymm (lower z f hz.1 hf h) hb⟩
  · rintro b ⟨f,hf,z,hz,h,rfl⟩
    exact lower z f hz hf fun i => (eq f i _).mp (h i)

end AgriLib.Cooperative.Sharing
