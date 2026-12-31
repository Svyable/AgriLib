-- SPDX-License-Identifier: 0BSD
module
public import AgriLib.GrainReserve
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! A warning is received before dispatch. It can be noisy. There is no
redistribution after dispatch. All opening grain comes from one depot.
Run lake build AgriLib.Warning at the AgriLib root. -/
open AgriLib.SeasonsStorage
@[expose] public section
namespace GrainWarning
abbrev Rows := List (ℝ × ℝ × ℝ)
variable {S I M : Type} [Fintype I]

/-- One load vector per message. Unreachable messages incur no obligation. -/
def Safe (d : S → I → Rows) (possible : M → S → Prop) (B : ℝ) : Prop :=
  ∃ x : M → I → ℝ, ∀ m s, possible m s →
    (∑ i, x m i) ≤ B ∧ ∀ i, coversSchedule (d s i) (x m i)

/-- Each district can name a different adverse scenario consistent with m. -/
theorem safe_iff [Fintype S] (d : S → I → Rows)
    (hr : ∀ s i, ∀ t ∈ d s i, 0 < t.1) (possible : M → S → Prop) (B : ℝ) :
    Safe d possible B ↔ ∀ m, (∃ s, possible m s) →
      ∀ f : I → S, (∀ i, possible m (f i)) →
      (∑ i, openingReserve (d (f i) i)) ≤ B := by
  classical
  constructor
  · rintro ⟨x,hx⟩ m ⟨s,hs⟩ f hf
    exact le_trans (Finset.sum_le_sum fun i _ =>
      (coversSchedule_iff _ (hr (f i) i) _).mp ((hx m _ (hf i)).2 i)) (hx m s hs).1
  · intro h
    suffices ∀ m, ∃ y : I → ℝ, ∀ s, possible m s →
        (∑ i, y i) ≤ B ∧ ∀ i, coversSchedule (d s i) (y i) by
      choose y hy using this
      exact ⟨y,hy⟩
    intro m
    by_cases hm : ∃ s, possible m s
    · let c := Finset.univ.filter (possible m)
      have mem : ∀ s, s ∈ c ↔ possible m s := by simp [c]
      have hc : c.Nonempty := ⟨hm.choose,(mem _).mpr hm.choose_spec⟩
      choose f hf hmax using fun i : I =>
        Finset.exists_max_image c (fun s => openingReserve (d s i)) hc
      refine ⟨fun i => openingReserve (d (f i) i), fun s hs =>
        ⟨h m hm f (fun i => (mem _).mp (hf i)),fun i => ?_⟩⟩
      exact (coversSchedule_iff _ (hr s i) _).mpr (hmax i s ((mem s).mpr hs))
    · exact ⟨fun _ => 0,fun s hs => (hm ⟨s,hs⟩).elim⟩

/-- One tonne due where the shock hits. Half the opening stock survives. -/
noncomputable def shock (s i : Fin 3) : Rows := [(1/2,0,if i = s then 1 else 0)]

theorem shock_cost (s i : Fin 3) :
    openingReserve (shock s i) = if i = s then 2 else 0 := by
  by_cases h : i = s <;> norm_num [shock, openingReserve, stockShortfall, h]

theorem retained (s i : Fin 3) : ∀ t ∈ shock s i, 0 < t.1 := by
  simp [shock]

/-- At four tonnes a warning must rule out at least one district. -/
theorem four_iff (p : M → Fin 3 → Prop) :
    Safe shock p 4 ↔ ∀ m, ∃ i, ¬ p m i := by
  classical
  rw [safe_iff shock retained]
  constructor
  · intro h m
    by_contra! hall
    have bad := h m ⟨0,hall 0⟩ id hall
    norm_num [Fin.sum_univ_three,shock_cost] at bad
  · intro h m _ f hf
    obtain ⟨i,hi⟩ := h m
    have ne : i ≠ f i := fun e => hi (e.symm ▸ hf i : p m i)
    have bound (j : Fin 3) : openingReserve (shock (f j) j) ≤ 2 := by
      rw [shock_cost]
      split <;> norm_num
    have zero : openingReserve (shock (f i) i) = 0 := by rw [shock_cost,ite_eq_right ne]
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp at zero <;> linarith [bound 0,bound 1,bound 2]

theorem pairs : Safe shock (fun ab : Fin 3 × Fin 3 => fun s => s = ab.1 ∨ s = ab.2) 4 := by
  rw [four_iff]
  decide

theorem blind (B : ℝ) : Safe shock (fun _ : Unit => fun _ => True) B ↔ 6 ≤ B := by
  rw [safe_iff shock retained]
  constructor
  · intro h
    have hb := h () ⟨0,trivial⟩ id (fun _ => trivial)
    norm_num [Fin.sum_univ_three,shock_cost] at hb
    exact hb
  · intro hb _ _ f _
    have bound (j : Fin 3) : openingReserve (shock (f j) j) ≤ 2 := by
      rw [shock_cost]
      split <;> norm_num
    rw [Fin.sum_univ_three]
    linarith [bound 0,bound 1,bound 2]

theorem oneBit : Safe shock (fun b : Bool => fun s => decide (s = 0) = b) 4 := by
  rw [four_iff]
  decide

#print axioms safe_iff
#print axioms shock_cost
#print axioms retained
#print axioms four_iff
#print axioms pairs
#print axioms blind
#print axioms oneBit
/-- Encoder design with uncertain reception. Every over-budget tuple must
have no common possible received symbol. Repetitions are essential. -/
theorem encoder_iff [Fintype S] [Nonempty I] {C : Type} (d : S → I → Rows)
    (hr : ∀ s i, ∀ t ∈ d s i, 0 < t.1) (channel : C → M → Prop) (B : ℝ) :
    (∃ code : S → C, Safe d (fun m s => channel (code s) m) B) ↔
    ∃ code : S → C, ∀ f : I → S, B < (∑ i, openingReserve (d (f i) i)) →
      ¬ ∃ m, ∀ i, channel (code (f i)) m := by
  apply exists_congr
  intro code
  rw [safe_iff d hr]
  constructor
  · rintro h f bad ⟨m,hm⟩
    obtain ⟨i⟩ := ‹Nonempty I›
    exact bad.not_ge (h m ⟨f i,hm i⟩ f hm)
  · intro h m _ f hf
    exact le_of_not_gt fun bad => h f bad ⟨m,hf⟩

/-- Any possible erasure that is common to all sent symbols forces
the full blind reserve, even if the sender knows the exact shock. -/
theorem erasure {C : Type} (code : Fin 3 → C) (channel : C → M → Prop)
    (e : M) (he : ∀ c, channel c e) (B : ℝ) :
    Safe shock (fun m s => channel (code s) m) B ↔ 6 ≤ B := by
  rw [← blind]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨fun _ => x e, fun _ s _ => h e s (he _)⟩
  · rintro ⟨x,h⟩
    exact ⟨fun _ => x (), fun _ s _ => h () s trivial⟩

#print axioms encoder_iff
#print axioms erasure
end GrainWarning
