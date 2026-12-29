-- SPDX-License-Identifier: 0BSD
-- Exact three-district thresholds for the Bandwidth Desk. Run bash Bridges/bandwidth.sh.
module
public import AgriLib.Bandwidth
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open GrainWarning AgriLib.SeasonsStorage
@[expose] public section
namespace Three

abbrev Works (k : ℕ) (B : ℝ) := reliable shock (fun _ => True) k B

theorem one (B : ℝ) : Works 1 B ↔ 6 ≤ B := by
  rw [← blind]
  constructor
  · rintro ⟨e,x,h⟩
    exact ⟨fun _ => x 0, fun _ s _ => ⟨(h 0).2.1,(h 0).2.2 s (Subsingleton.elim _ _)⟩⟩
  · rintro ⟨x,h⟩
    exact ⟨fun _ => 0,fun _ => x (),fun _ => ⟨trivial,(h () 0 trivial).1,
      fun s _ => (h () s trivial).2⟩⟩

theorem floorTwo (k : ℕ) (B : ℝ) (h : Works k B) : 2 ≤ B := by
  obtain ⟨e,x,hx⟩ := h
  have ha (i : Fin 3) := (coversSchedule_iff _ (retained 0 i) _).mp ((hx (e 0)).2.2 0 rfl i)
  have hb := (hx (e 0)).2.1
  rw [Fin.sum_univ_three] at hb
  have a := ha 0
  have b := ha 1
  have c := ha 2
  norm_num [shock_cost] at a b c
  linarith

theorem two (B : ℝ) : Works 2 B ↔ 4 ≤ B := by
  constructor
  · rintro ⟨e,x,h⟩
    have no : ¬ Function.Injective e := by
      intro he
      have hc := Fintype.card_le_of_injective e he
      simp at hc
    unfold Function.Injective at no
    push Not at no
    obtain ⟨a,b,eq,ne⟩ := no
    have lower (i : Fin 3) : (if i = a then 2 else 0 : ℝ) +
        (if i = b then 2 else 0 : ℝ) ≤ x (e b) i := by
      have ha := (coversSchedule_iff _ (retained a i) _).mp ((h (e b)).2.2 a eq i)
      have hb := (coversSchedule_iff _ (retained b i) _).mp ((h (e b)).2.2 b rfl i)
      rw [shock_cost] at ha hb
      by_cases hi : i = a
      · subst i
        simpa [ne] using ha
      · simpa [hi] using hb
    have hl := (Finset.sum_le_sum (s := Finset.univ) fun i _ => lower i).trans (h (e b)).2.1
    simpa [Finset.sum_add_distrib,show (2:ℝ)+2=4 by norm_num] using hl
  · intro hb
    let e : Fin 3 → Fin 2 := fun i => if i = 0 then 0 else 1
    let x : Fin 2 → Fin 3 → ℝ := fun m i => if e i = m then 2 else 0
    refine ⟨e,x,fun m => ⟨trivial,?_,?_⟩⟩
    · fin_cases m <;> norm_num [Fin.sum_univ_three,x,e] <;> linarith
    · rintro s rfl i
      rw [coversSchedule_iff _ (retained s i),shock_cost]
      by_cases hi : i = s
      · simp [x,hi]
      · simp only [x,hi,↓reduceIte]
        split <;> norm_num

theorem enough {k : ℕ} (hk : 3 ≤ k) (B : ℝ) : Works k B ↔ 2 ≤ B := by
  refine ⟨floorTwo k B,fun hb => more shock (fun _ => True) (by decide : 0 < 3) hk B ?_⟩
  refine ⟨id,fun m i => if i = m then 2 else 0,fun m => ⟨trivial,by simpa using hb,?_⟩⟩
  intro s hs i
  change s = m at hs
  subst m
  rw [coversSchedule_iff _ (retained s i),shock_cost]

theorem curve (k : ℕ) (hk : 0 < k) (B : ℝ) :
    Works k B ↔ (if k = 1 then 6 else if k = 2 then 4 else 2 : ℝ) ≤ B := by
  by_cases a : k = 1
  · subst k; exact one B
  by_cases b : k = 2
  · subst k; exact two B
  simpa [a,b] using enough (k:=k) (by omega) B

theorem fourTonnes (b : ℕ) : Works (2^b) 4 ↔ 1 ≤ b := by
  cases b with
  | zero => norm_num [one]
  | succ b =>
    have hp : 0 < 2^b := Nat.pow_pos (by decide)
    have hl : 2 ≤ 2^(b+1) := by rw [pow_succ]; omega
    exact iff_of_true (more shock (fun _ => True) (by decide : 0 < 2) hl 4
      ((two 4).mpr le_rfl)) (by omega)

#print axioms one
#print axioms floorTwo
#print axioms two
#print axioms enough
#print axioms curve
#print axioms fourTonnes

/-- The three cutoffs include equality. No finite word works below two tonnes. -/
theorem bits (b : ℕ) (B : ℝ) :
    Works (2^b) B ↔ 2 ≤ B ∧ (B < 4 → 2 ≤ b) ∧ (B < 6 → 1 ≤ b) := by
  rcases b with _ | _ | b
  · rw [pow_zero,one]
    constructor
    · intro h
      exact ⟨by linarith,fun a => by linarith,fun a => by linarith⟩
    · rintro ⟨_,_,h⟩
      exact le_of_not_gt fun h' => (by omega : ¬1 ≤ 0) (h h')
  · rw [pow_one,two]
    constructor
    · intro h
      exact ⟨by linarith,fun a => by linarith,fun _ => le_rfl⟩
    · rintro ⟨_,h,_⟩
      exact le_of_not_gt fun h' => (by omega : ¬2 ≤ 1) (h h')
  · have hp : 0 < 2^b := Nat.pow_pos (by decide)
    have hl : 3 ≤ 2^(b+2) := by rw [pow_succ,pow_succ]; omega
    rw [enough hl]
    exact ⟨fun h => ⟨h,fun _ => by omega,fun _ => by omega⟩,fun h => h.1⟩

#print axioms bits
end Three
