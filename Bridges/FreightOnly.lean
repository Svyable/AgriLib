-- SPDX-License-Identifier: 0BSD
module

public import SharingCuts
import Mathlib.Tactic.FunProp

/-! # Minimum freight without replacement grain

A single lossless settlement uses the existing AgriLib farm, receipt and
survival definitions. Unlike ConnectionValue, no external purchases are
allowed. Capacity infeasibility and freight affordability are separate.
Attainment is compactness of the closed finite flow box with linear net
receipt constraints; the cut characterization is the existing SharingCuts
result (which reuses MathEconLib's directed AidEntry theorem).
-/

@[expose] public noncomputable section
namespace AgriLib.Cooperative.Sharing
open AgriLib.SeasonsStorage AgriLib.Logistics
open MathEconLib.Examples.AidEntry

variable {I : Type*} [Fintype I]

/-- Variable freight bill with zero fixed charges and no grain purchases. -/
def freight (km rate f : I → I → ℝ) : ℝ :=
  ∑ i, ∑ j, routeCost (f i j) (km i j) (rate i j) 0

theorem freight_nonneg {km rate f : I → I → ℝ}
    (hf : 0 ≤ f) (hk : 0 ≤ km) (hr : 0 ≤ rate) : 0 ≤ freight km rate f := by
  unfold freight
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  simpa [routeCost] using mul_nonneg (mul_nonneg (hf i j) (hk i j)) (hr i j)

variable (a : I → Farm) (L km rate : I → I → ℝ)

/-- The minimum exists exactly on a physically feasible network.
The value set contains no emergency purchases. -/
theorem minimum_freight (hr : ∀ i, ∀ t ∈ (a i).future, 0 < t.1)
    (hs : shares a L) (hk : 0 ≤ km) (hcost : 0 ≤ rate) :
    ∃ c, 0 ≤ c ∧ IsLeast
      {b | ∃ f ∈ Set.Icc 0 L, (∀ i, survives (a i) (receipt f i)) ∧
        b = freight km rate f} c := by
  obtain ⟨g, hg, hgS⟩ := hs
  have hc (i : I) : room (a i) := ((survives_iff _ (hr i) _).mp (hgS i)).1
  let F : Set (I → I → ℝ) := Set.Icc 0 L ∩
    ⋂ i, {f | need (a i) ≤ receipt f i}
  have mem (f : I → I → ℝ) :
      f ∈ F ↔ f ∈ Set.Icc 0 L ∧ ∀ i, survives (a i) (receipt f i) := by
    change f ∈ Set.Icc 0 L ∩ (⋂ i, {f | need (a i) ≤ receipt f i}) ↔ _
    rw [Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hbox, hneed⟩
      exact ⟨hbox, fun i => (survives_iff _ (hr i) _).mpr ⟨hc i, hneed i⟩⟩
    · rintro ⟨hbox, hsurv⟩
      exact ⟨hbox, fun i => ((survives_iff _ (hr i) _).mp (hsurv i)).2⟩
  have hclosed : IsClosed (⋂ i : I, {f : I → I → ℝ | need (a i) ≤ receipt f i}) := by
    apply isClosed_iInter
    intro i
    have hcont : Continuous (fun f : I → I → ℝ => receipt f i) := by
      unfold receipt hubBalance
      fun_prop
    exact isClosed_le continuous_const hcont
  have hcompact : IsCompact F := isCompact_Icc.inter_right hclosed
  have hcont : Continuous (freight km rate) := by
    unfold freight routeCost
    fun_prop
  obtain ⟨f, hf, hm⟩ := hcompact.exists_isMinOn
    ⟨g, (mem g).mpr ⟨hg, hgS⟩⟩ hcont.continuousOn
  obtain ⟨hfbox, hfS⟩ := (mem f).mp hf
  refine ⟨freight km rate f, freight_nonneg hfbox.1 hk hcost,
    ⟨⟨f, hfbox, hfS, rfl⟩, ?_⟩⟩
  rintro _ ⟨u, hubox, huS, rfl⟩
  exact hm ((mem u).mpr ⟨hubox, huS⟩)

variable [DecidableEq I]

/-- Every cut must pass before a freight budget can have a minimum.
No amount of money makes a strictly deficient cut physically feasible. -/
theorem minimum_freight_iff_cuts (hr : ∀ i, ∀ t ∈ (a i).future, 0 < t.1)
    (hL : 0 ≤ L) (hk : 0 ≤ km) (hcost : 0 ≤ rate) :
    (∃ c, 0 ≤ c ∧ IsLeast
      {b | ∃ f ∈ Set.Icc 0 L, (∀ i, survives (a i) (receipt f i)) ∧
        b = freight km rate f} c) ↔
    (∀ i, room (a i)) ∧ ∀ S : Finset I, ∑ i ∈ S, need (a i) ≤ incoming L S := by
  rw [← sharing_iff a L hr hL]
  constructor
  · rintro ⟨c, _, ⟨⟨f, hf, hfS, _⟩, _⟩⟩
    exact ⟨f, hf, hfS⟩
  · exact fun hs => minimum_freight a L km rate hr hs hk hcost

end AgriLib.Cooperative.Sharing
