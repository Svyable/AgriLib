-- SPDX-License-Identifier: 0BSD
module
public import AgriLib.Warning
import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log

/-! Finite, zero-error design. A channel lists possible received labels.
A downward-closed loading constraint can include shared truck and depot cuts.
An empty admissible set means infeasibility, even with unlimited grain. -/
open AgriLib.SeasonsStorage
@[expose] public section
namespace GrainWarning
noncomputable section
open scoped Classical
variable {S I M : Type} [Fintype S] [Fintype I] [Fintype M] [Nonempty M]
variable (d : S → I → Rows) (route : (I → ℝ) → Prop)
variable {k : ℕ} (ch : Fin k → M → Prop)

def cell (e : S → Fin k) (m : M) := Finset.univ.filter fun s => ch (e s) m

def load (e : S → Fin k) (m : M) (i : I) : ℝ :=
  if h : (cell ch e m).Nonempty then
    (cell ch e m).sup' h fun s => openingReserve (d s i)
  else 0

def peak (e : S → Fin k) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun m => ∑ i, load d ch e m i

def codes : Finset (S → Fin k) :=
  Finset.univ.filter fun e => ∀ m, route (load d ch e m)

/-- Unused outputs may be assigned the zero plan. All routes must accept it. -/
def design (B : ℝ) : Prop :=
  ∃ (e : S → Fin k) (x : M → I → ℝ), ∀ m,
    route (x m) ∧ (∑ i, x m i) ≤ B ∧
      ∀ s, ch (e s) m → ∀ i, coversSchedule (d s i) (x m i)

theorem design_iff (hr : ∀ s i, ∀ t ∈ d s i, 0 < t.1)
    (hz : route 0) (down : ∀ x y, x ≤ y → route y → route x) (B : ℝ) (hb : 0 ≤ B) :
    design d route ch B ↔ ∃ e ∈ codes d route ch, peak d ch e ≤ B := by
  constructor
  · rintro ⟨e,x,h⟩
    have aux (m : M) : route (load d ch e m) ∧ (∑ i, load d ch e m i) ≤ B := by
      by_cases hc : (cell ch e m).Nonempty
      · have le : load d ch e m ≤ x m := by
          intro i
          simp only [load, dite_eq_left hc, Finset.sup'_le_iff]
          intro s hs
          exact (coversSchedule_iff _ (hr s i) _).mp
            ((h m).2.2 s (Finset.mem_filter.mp hs).2 i)
        exact ⟨down _ _ le (h m).1,(Finset.sum_le_sum fun i _ => le i).trans (h m).2.1⟩
      · have he : load d ch e m = 0 := by funext i; simp [load,hc]
        rw [he]
        exact ⟨hz,by simpa using hb⟩
    exact ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun m => (aux m).1⟩,
      (Finset.sup'_le_iff _ _).mpr fun m _ => (aux m).2⟩
  · rintro ⟨e,he,hp⟩
    refine ⟨e,load d ch e,fun m => ⟨(Finset.mem_filter.mp he).2 m,
      (Finset.sup'_le_iff _ _).mp hp m (Finset.mem_univ _),?_⟩⟩
    intro s hs i
    have hm : s ∈ cell ch e m := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩
    rw [coversSchedule_iff _ (hr s i),load,dite_eq_left (show (cell ch e m).Nonempty from ⟨s,hm⟩)]
    exact Finset.le_sup' (fun t => openingReserve (d t i)) hm

def curve (h : (codes d route ch).Nonempty) : ℝ :=
  (codes d route ch).inf' h (peak d ch)

theorem curve_iff (hr : ∀ s i, ∀ t ∈ d s i, 0 < t.1)
    (hz : route 0) (down : ∀ x y, x ≤ y → route y → route x)
    (h : (codes d route ch).Nonempty) (B : ℝ) (hb : 0 ≤ B) :
    design d route ch B ↔ curve d route ch h ≤ B := by
  rw [design_iff d route ch hr hz down B hb]
  obtain ⟨e,he,hle⟩ := Finset.exists_min_image _ (peak d ch) h
  constructor
  · rintro ⟨f,hf,hb'⟩
    exact (Finset.inf'_le (peak d ch) hf).trans hb'
  · intro hB
    exact ⟨e,he,((Finset.le_inf'_iff _ _).mpr hle).trans hB⟩

def reliable (n : ℕ) (B : ℝ) := design d route (fun a b : Fin n => a = b) B

omit [Fintype S] in
theorem more {n l : ℕ} (hn : 0 < n) (hl : n ≤ l) (B : ℝ)
    (h : reliable d route n B) : reliable d route l B := by
  obtain ⟨e,x,hx⟩ := h
  let g : Fin l → Fin n := fun j => if a : j.val < n then ⟨j.val,a⟩ else ⟨0,hn⟩
  refine ⟨fun s => Fin.castLE hl (e s),fun j => x (g j),fun j =>
    ⟨(hx _).1,(hx _).2.1,fun s hs => (hx _).2.2 s ?_⟩⟩
  subst j
  simp [g]

def symbols (B : ℝ) (h : ∃ n, 0 < n ∧ reliable d route n B) := Nat.find h

omit [Fintype S] in
theorem bits_iff (B : ℝ) (h : ∃ n, 0 < n ∧ reliable d route n B) (b : ℕ) :
    reliable d route (2^b) B ↔ Nat.clog 2 (symbols d route B h) ≤ b := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  exact ⟨fun h' => Nat.find_min' h ⟨Nat.pow_pos (by decide),h'⟩,
    fun le => more d route (Nat.find_spec h).1 le B (Nat.find_spec h).2⟩

/-- Detect the impossible case before taking a logarithm. -/
theorem finite_iff [Nonempty S] (B : ℝ) :
    (∃ n, 0 < n ∧ reliable d route n B) ↔
      ∀ s, ∃ y, route y ∧ (∑ i, y i) ≤ B ∧ ∀ i, coversSchedule (d s i) (y i) := by
  constructor
  · rintro ⟨_,_,e,x,h⟩ s
    exact ⟨_,(h (e s)).1,(h (e s)).2.1,(h (e s)).2.2 s rfl⟩
  · intro h
    choose y hy using h
    let e := Fintype.equivFin S
    refine ⟨_,Fintype.card_pos,e,fun j => y (e.symm j),fun j =>
      ⟨(hy _).1,(hy _).2.1,?_⟩⟩
    rintro s rfl
    simp only [e.symm_apply_apply]
    exact (hy s).2.2

end
end GrainWarning
