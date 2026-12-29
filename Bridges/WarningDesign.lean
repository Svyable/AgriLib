-- SPDX-License-Identifier: 0BSD
import WarningGrain
import Mathlib.Tactic.Ring

/-! A deterministic warning is a code. Each used label selects one dispatch.
A stocked depot can send up to t tonnes down each dedicated spoke.
Each recipient can also buy emergency grain. Only local disposal and future
storage respond after dispatch. All comparisons are in tonnes, before costs. -/
noncomputable section
namespace WarningDesign
open WarningGrain AgriLib.Cooperative.Sharing AgriLib.SeasonsStorage
open MathEconLib.Examples.AidEntry
variable {n m : ℕ}

def cell (e : Fin n → Fin m) (j : Fin m) := Finset.univ.filter (fun i => e i = j)

/-- General network feasibility for a given message alphabet. Empty labels cost nothing. -/
theorem designCuts {I : Type} [Fintype I] [DecidableEq I]
    (a : Fin n → I → Farm) (L : Fin n → I → I → ℝ) (p : I → ℝ) (b : ℝ)
    (hr : ∀ w i, ∀ u ∈ (a w i).future, 0 < u.1)
    (hl : ∀ w i j, 0 ≤ L w i j) (hp : ∀ i, 0 ≤ p i) :
    (∃ e : Fin n → Fin m, ∀ j, (cell e j).Nonempty →
      committed (cell e j) a L p b) ↔
    ∃ e : Fin n → Fin m, ∀ j, ∀ h : (cell e j).Nonempty,
      (∀ w ∈ cell e j, ∀ i, room (a w i)) ∧
      ∀ S : Finset I, (∑ i ∈ S, worst (cell e j) h a i) -
        incoming (roads (cell e j) h L) S ≤ min b (∑ i ∈ S, p i) := by
  exact exists_congr fun e => forall_congr' fun j => forall_congr' fun h =>
    warningCuts _ h a L p b (fun w _ => hr w) (fun w _ => hl w) hp

/-- n counts farms beyond the first. For m positive this is ceil((n+1)/m). -/
def width (n m : ℕ) := n / m + 1

def cyclic (n : ℕ) (hm : 0 < m) (i : Fin (n+1)) : Fin m :=
  ⟨i.val % m, Nat.mod_lt _ hm⟩

theorem balanced (hm : 0 < m) (j : Fin m) :
    (cell (cyclic n hm) j).card ≤ width n m := by
  let q : Fin (n+1) → Fin (width n m) := fun i =>
    ⟨i.val / m, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ i.isLt))⟩
  have h : Set.InjOn q ↑(cell (cyclic n hm) j) := by
    intro x hx y hy he
    have hh := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
    have hr : x.val % m = y.val % m := congrArg Fin.val hh
    have hd : x.val / m = y.val / m := congrArg Fin.val he
    apply Fin.ext
    calc
      _ = x.val % m + m * (x.val / m) := (Nat.mod_add_div _ _).symm
      _ = y.val := by rw [hr, hd, Nat.mod_add_div]
  simpa using Finset.card_le_card_of_injOn (t := Finset.univ) q
    (fun _ _ => Finset.mem_univ _) h

theorem unavoidable (e : Fin (n+1) → Fin m) :
    ∃ j, width n m ≤ (cell e j).card := by
  by_contra! h
  have u := Finset.card_le_mul_card_image (f := e) Finset.univ (n / m)
    (fun j _ => Nat.le_of_lt_succ (h j))
  have v := u.trans (Nat.mul_le_mul_left _ (Finset.card_le_univ _))
  rw [Finset.card_fin, Fintype.card_fin] at v
  exact Nat.not_succ_le_self n (v.trans (Nat.div_mul_le_self n m))

def dispatch (C : Finset (Fin n)) (s t b : ℝ) : Prop :=
  ∃ x z : Fin n → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ t ∧ 0 ≤ z i) ∧
    (∑ i, x i) ≤ s ∧ (∑ i, z i) ≤ b ∧
    ∀ w ∈ C, ∀ i, survives (shock w i) (x i + z i)

def bill (k : ℕ) (s t : ℝ) : ℝ := max (k - s) (k * (1 - t))

theorem dispatch_iff (C : Finset (Fin n)) (s t b : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : t ≤ 1) :
    dispatch C s t b ↔ bill C.card s t ≤ b := by
  have ok (w i : Fin n) (r : ℝ) :
      survives (shock w i) r ↔ (if i = w then (1:ℝ) else 0) ≤ r := by
    rw [survives_iff _ (by simp [shock])]
    by_cases h : i = w <;>
      simp [shock,room,need,balance,removalCapacity,openingReserve,stockShortfall,
        stockAfterFlow,retainedStock,h]
  constructor
  · rintro ⟨x,z,h,hx,hz,hd⟩
    have a : (C.card : ℝ) ≤ (∑ i ∈ C, x i) + ∑ i ∈ C, z i := by
      rw [← Finset.sum_add_distrib]
      simpa using Finset.sum_le_sum (s := C) (f := fun _ => (1:ℝ))
        (g := fun i => x i + z i) (fun i hi => by simpa using (ok i i _).mp (hd i hi i))
    have u := (Finset.sum_le_univ_sum_of_nonneg (s := C) (fun i => (h i).1)).trans hx
    have v := (Finset.sum_le_univ_sum_of_nonneg (s := C) (fun i => (h i).2.2)).trans hz
    have w := C.sum_le_card_nsmul x t (fun i _ => (h i).2.1)
    rw [nsmul_eq_mul] at w
    exact max_le (by linarith) (by linarith)
  · intro h
    let r := min t (s / C.card)
    have hr : 0 ≤ r := le_min ht (div_nonneg hs (Nat.cast_nonneg _))
    have rt : r ≤ t := min_le_left _ _
    have rs : (C.card : ℝ) * r ≤ s := by
      by_cases hc : C.card = 0
      · simpa [hc] using hs
      have hp : (0:ℝ) < C.card := by exact_mod_cast Nat.pos_of_ne_zero hc
      rw [mul_comm]
      exact (le_div_iff₀ hp).mp (min_le_right _ _)
    have rb : (C.card : ℝ) * (1 - r) ≤ b := by
      rcases le_total t (s / C.card) with h1|h1
      · rw [show r = t from min_eq_left h1]
        exact (le_max_right _ _).trans h
      · by_cases hc : C.card = 0
        · simpa [hc] using (le_max_right _ _).trans h
        have hp : (0:ℝ) < C.card := by exact_mod_cast Nat.pos_of_ne_zero hc
        rw [show r = s / C.card from min_eq_right h1, mul_sub, mul_one, mul_div_cancel₀ _ hp.ne']
        exact (le_max_left _ _).trans h
    refine ⟨fun i => if i ∈ C then r else 0, fun i => if i ∈ C then 1-r else 0, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only; split
      · exact ⟨hr,rt,sub_nonneg.mpr (rt.trans hu)⟩
      · exact ⟨le_rfl,ht,le_rfl⟩
    · rw [← Finset.sum_filter]
      simpa using rs
    · rw [← Finset.sum_filter]
      simp; linarith
    · intro w hw i
      rw [ok]
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte]; split <;> linarith
      · have hn : i ≠ w := fun he => hi (he.symm ▸ hw)
        simp [hi,hn]

def feasible (n m : ℕ) (s t b : ℝ) : Prop :=
  ∃ e : Fin (n+1) → Fin m, ∀ j, dispatch (cell e j) s t b

theorem bill_mono {k l : ℕ} (h : k ≤ l) (s t : ℝ) (hu : t ≤ 1) :
    bill k s t ≤ bill l s t := by
  have hc : (k : ℝ) ≤ l := Nat.cast_le.mpr h
  exact max_le_max (by linarith) (mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hu))

theorem optimum (n : ℕ) (hm : 0 < m) (s t b : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : t ≤ 1) :
    feasible n m s t b ↔ bill (width n m) s t ≤ b := by
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨j,hj⟩ := unavoidable e
    exact (bill_mono hj s t hu).trans ((dispatch_iff _ s t b hs ht hu).mp (he j))
  · intro h
    exact ⟨cyclic n hm,fun j => (dispatch_iff _ s t b hs ht hu).mpr
      ((bill_mono (balanced hm j) s t hu).trans h)⟩

/-- Strictly beat both specified upgrades. S and T are the post-upgrade levels.
Equality is a tie. Apply optimum at the three feasible parameter settings. -/
theorem beats_both (n m : ℕ) (s t S T : ℝ) :
    let k : ℝ := width n m
    let v := bill (width n (m+1)) s t
    (v < bill (width n m) S t ∧ v < bill (width n m) s T) ↔
      ((v < k - S ∨ v < k * (1-t)) ∧ (v < k-s ∨ v < k * (1-T))) := by
  simp only [bill, lt_max_iff]

/-- The best storage-only option can fill all k requests. The best road-only
option allows a full tonne per spoke. The remaining two bounds are exact. -/
theorem beats_every_upgrade (n m : ℕ) (s t : ℝ) (ht : t ≤ 1) :
    let k : ℝ := width n m
    let v := bill (width n (m+1)) s t
    ((∀ S : ℝ, s ≤ S → v < bill (width n m) S t) ∧
      (∀ T : ℝ, t ≤ T → T ≤ 1 → v < bill (width n m) s T)) ↔
      v < min (k * (1-t)) (k-s) := by
  intro k v
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hv : 0 ≤ v := (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ht)).trans
    (le_max_right _ _)
  constructor
  · rintro ⟨hS,hT⟩
    have a := hS (max s k) (le_max_left _ _)
    have b := hT 1 ht le_rfl
    change v < max (k - max s k) (k * (1-t)) at a
    change v < max (k-s) (k * (1-1)) at b
    rw [max_eq_right ((sub_nonpos.mpr (le_max_right s k)).trans
      (mul_nonneg hk (sub_nonneg.mpr ht)))] at a
    rw [sub_self,mul_zero,lt_max_iff] at b
    exact lt_min a (b.resolve_right (not_lt.mpr hv))
  · intro h
    exact ⟨fun _ _ => (lt_min_iff.mp h).1.trans_le (le_max_right _ _),
      fun _ _ _ => (lt_min_iff.mp h).2.trans_le (le_max_left _ _)⟩

/-- Seven possible recipients. One extra label saves half a tonne even
against arbitrarily large single-axis investments. -/
theorem seven :
    bill (width 6 3) 2 (1/2) = 3/2 ∧
    (∀ S : ℝ, 2 ≤ S → 3/2 < bill (width 6 2) S (1/2)) ∧
    (∀ T : ℝ, 1/2 ≤ T → T ≤ 1 → 3/2 < bill (width 6 2) 2 T) := by
  have h : bill (width 6 3) 2 (1/2) = 3/2 := by norm_num [bill,width,max_def]
  refine ⟨h,?_⟩
  rw [← h]
  apply (beats_every_upgrade 6 2 2 (1/2) (by norm_num)).mpr
  norm_num [bill,width,max_def,min_def]

/-- With three stocked tonnes the same message loses to a road upgrade. -/
theorem reversal :
    bill (width 6 3) 3 (1/2) = 3/2 ∧
    bill (width 6 2) 3 (5/8) = 3/2 ∧
    bill (width 6 2) 3 (3/4) = 1 := by
  norm_num [bill,width,max_def]

end WarningDesign
