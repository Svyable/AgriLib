-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.OddsPrice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sharpness by repeated amplification of a rare hazard -/
@[expose] public noncomputable section
namespace AgriLib.Risk.StopTree.Odds
abbrev State := Bool × Bool
def alarm (i : State) := i.1
def hazard (i : State) : ℝ := if i.1 && i.2 then 1 else 0
def weight (K : ℝ) (i : State) : ℝ := if i.1 && i.2 then K else 1

def tilt (K : ℝ) (p : State → ℝ) (b : State → Bool) (a : Bool) : State → ℝ :=
  let v := fun i => (if b i = a then p i else 0) * weight K i
  let m := ∑ i, v i
  if 0 < m then fun i => v i / m else p

theorem bounded (K : ℝ) (hk : 1 ≤ K) : OddsBound K (tilt K) := by
  intro p hp hs b a
  let w := fun i => if b i = a then p i else 0
  let v := fun i => w i * weight K i
  let m := ∑ i, v i
  have hw (i) : 0 ≤ w i := by unfold w; split; exact hp i; exact le_rfl
  have hv (i) : w i ≤ v i ∧ v i ≤ K * w i := by
    unfold v weight
    rw [mul_comm (w i)]
    split
    · exact ⟨le_mul_of_one_le_left (hw i) hk, le_rfl⟩
    · rw [one_mul]
      exact ⟨le_rfl, le_mul_of_one_le_left (hw i) hk⟩
  have hn (i) := (hw i).trans (hv i).1
  have he : tilt K p b a = if 0 < m then (fun i => v i / m) else p := rfl
  rw [he]
  split
  · rename_i h
    refine ⟨fun i => div_nonneg (hn i) h.le, ?_, m, h.le, ?_⟩
    · rw [← Finset.sum_div, div_self h.ne']
    · intro i
      dsimp only
      rw [mul_div_cancel₀ _ h.ne']
      exact hv i
  · rename_i h
    refine ⟨hp, hs, 0, le_rfl, ?_⟩
    intro i
    have hz : w i ≤ 0 := (hv i).1.trans ((Finset.single_le_sum (f := v)
      (fun j _ => hn j) (Finset.mem_univ i)).trans (le_of_not_gt h))
    change w i ≤ 0 * p i ∧ 0 * p i ≤ K * w i
    rw [zero_mul]
    exact ⟨hz, mul_nonneg (zero_le_one.trans hk) (hw i)⟩

/-- Each stage can tilt again after the same warning. -/
def chain (a : ℝ) : ℕ → StopTree State
  | 0 => choose (stop (fun _ => a)) (stop hazard)
  | n+1 => observe alarm (chain a n) (stop (fun _ => 0))

def insured (a : ℝ) (i : State) : ℝ := if alarm i then a else 0

private theorem cases_chain (a : ℝ) (n : ℕ) :
    ∀ x, (chain a (n+1)).Allows x ↔ x = insured a ∨ x = hazard := by
  have hh : (fun i => if alarm i then hazard i else 0) = hazard := by
    funext i
    cases h : i.1 <;> simp [alarm, hazard, h]
  have hy : (fun i => if alarm i then insured a i else 0) = insured a := by
    funext i
    simp [insured]
  induction n with
  | zero =>
    intro x
    rw [chain, Allows, chain, Allows, Allows, Allows, Allows]
    constructor
    · rintro ⟨u,v,h,rfl,rfl⟩
      rcases h with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr hh
    · rintro (rfl | rfl)
      · exact ⟨_, _, Or.inl rfl, rfl, rfl⟩
      · exact ⟨_, _, Or.inr rfl, rfl, hh.symm⟩
  | succ n ih =>
    intro x
    rw [chain, Allows]
    simp only [ih, Allows]
    constructor
    · rintro ⟨u,v,h,rfl,rfl⟩
      rcases h with rfl | rfl
      · exact Or.inl hy
      · exact Or.inr hh
    · rintro (rfl | rfl)
      · exact ⟨_, _, Or.inl rfl, rfl, hy.symm⟩
      · exact ⟨_, _, Or.inr rfl, rfl, hh.symm⟩

private theorem expensive (p : State → ℝ) (τ a : ℝ) (ht : 0 < τ) (ha : a ≤ 1)
    (hn : ∀ i, 0 ≤ p i)
    (h : τ * a ≤ p (true,true)) : a ≤ tailMean p hazard τ := by
  let t := tailCut p hazard τ
  have low : 0 ≤ t := by
    unfold t tailCut
    dsimp only
    split
    · rename_i ne
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.max'_mem _ ne)).1
      rw [← hi]
      unfold hazard
      split <;> simp
    · exact le_rfl
  have he : p (true,true) * (1 - t) ≤ excess p t hazard := by
    apply le_trans _ (Finset.single_le_sum
      (f := fun i => p i * max 0 (hazard i - t))
      (fun i _ => mul_nonneg (hn i) (le_max_left _ _)) (Finset.mem_univ (true,true)))
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hn _)
  change a ≤ t + excess p t hazard / τ
  rw [← sub_le_iff_le_add', le_div_iff₀ ht]
  by_cases h1 : 1 ≤ t
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ha.trans h1)) ht.le).trans
      (Finset.sum_nonneg fun i _ => mul_nonneg (hn i) (le_max_left _ _))
  · linarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (le_of_not_gt h1)),
      mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr ha)) low]

private theorem take (K τ a : ℝ) (hk : 1 ≤ K) (ht : 0 < τ) (hu : τ ≤ 1)
    (ha : a ≤ 1) (n : ℕ) (p : State → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (hpos : 0 < p (true,true))
    (odds : τ*a*p (true,false) ≤ (1-τ*a)*K^(n+1)*p (true,true)) :
    insured a ∈ restart (tilt K) τ (chain a (n+1)) p := by
  induction n generalizing p
  all_goals
    let q := tilt K p alarm true
    let m := p (true,true)*K + p (true,false)
    have mp : 0 < m := add_pos_of_pos_of_nonneg (mul_pos hpos (zero_lt_one.trans_le hk)) (hp _)
    have e : q = fun i => (if alarm i then p i else 0) * weight K i / m := by
      have em : (∑ i, (if alarm i then p i else 0) * weight K i) = m := by
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp [m, alarm, weight]
      unfold q tilt
      dsimp only
      rw [em, ite_eq_left mp]
    have et : q (true,true) = p (true,true)*K / m := by rw [e]; rfl
    have ef : q (true,false) = p (true,false) / m := by simp [e, weight, alarm]
    have qt : 0 < q (true,true) := et.symm ▸ div_pos (mul_pos hpos (zero_lt_one.trans_le hk)) mp
    obtain ⟨hn, hm, _⟩ := bounded K hk p hp hs alarm true
    rw [chain, restart]
    apply Finset.mem_image.mpr
    first
    | have h : τ*a ≤ q (true,true) := by
        rw [et, le_div_iff₀ mp]
        unfold m
        rw [pow_one] at odds
        linarith
      have cq := hu.trans_eq hm.symm
      have sv : (stop (fun _ : State => a)).value q τ = a := by
        have r := tail_range q (fun _ => a) τ a a hn ht cq (fun _ => ⟨le_rfl,le_rfl⟩)
        exact (delivery_value τ q (fun _ => a) 0 hn ht cq).trans (le_antisymm r.2 r.1)
      have rv : a ≤ (stop hazard).value q τ :=
        (expensive q τ a ht ha hn h).trans_eq (delivery_value τ q hazard 0 hn ht cq).symm
      refine ⟨(fun _ => a, fun _ => 0), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
      · change (fun _ => a) ∈ restart (tilt K) τ (chain a 0) q
        rw [chain, restart, sv, ite_eq_right (not_lt.mpr rv)]
        split <;> simp [restart]
      · simp [restart]
    | rename_i n ih
      have h : τ*a*q (true,false) ≤ (1-τ*a)*K^(n+1)*q (true,true) := by
        rw [ef, et, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right mp]
        rw [pow_succ K (n+1)] at odds
        linarith
      refine ⟨(insured a, fun _ => 0), Finset.mem_product.mpr ⟨ih q hn hm qt h, ?_⟩, ?_⟩
      · simp [restart]
      · funext i
        simp [insured]


end AgriLib.Risk.StopTree.Odds
