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
    unfold insured; cases alarm i <;> rfl
  induction n with
  | zero =>
    intro x
    simp only [chain, Allows]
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
  · linarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (lt_of_not_ge h1).le),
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
    have et : q (true,true) = p (true,true)*K / m := by simp [e, weight, alarm]
    have ef : q (true,false) = p (true,false) / m := by simp [e, weight, alarm]
    have qt : 0 < q (true,true) := by rw [et]; exact div_pos (mul_pos hpos (zero_lt_one.trans_le hk)) mp
    obtain ⟨hn, hm, _scale⟩ := bounded K hk p hp hs alarm true
    rw [chain, restart]
    apply Finset.mem_image.mpr
  · have h : τ*a ≤ q (true,true) := by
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
  · rename_i n ih
    have h : τ*a*q (true,false) ≤ (1-τ*a)*K^(n+1)*q (true,true) := by
      rw [ef, et, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right mp]
      rw [pow_succ K (n+1)] at odds
      linarith
    refine ⟨(insured a, fun _ => 0), Finset.mem_product.mpr ⟨ih q hn hm qt h, ?_⟩, ?_⟩
    · simp [restart]
    · funext i
      change (if alarm i then insured a i else 0) = insured a i
      unfold insured; cases alarm i <;> rfl



private theorem shape (a : ℝ) (ha : 0 ≤ a) (d : ℕ) :
    (chain a d).observations = d ∧ (chain a d).PositiveLeaves := by
  induction d with
  | zero =>
    have hh (i : State) : 0 ≤ hazard i := by unfold hazard; split <;> simp
    simp [chain, observations, PositiveLeaves, ha, hh]
  | succ d ih => simp [chain, observations, PositiveLeaves, ih.1, ih.2]

/-- For every positive depth and every target B in [1,K^depth/τ),
a unit-loss tree has positive commitment cost and a restart exactly B
times as expensive. The claim is sharpness as a supremum. -/
theorem sharp_chain (K τ B : ℝ) (d : ℕ) (hk : 1 ≤ K) (ht : 0 < τ) (hu : τ ≤ 1)
    (hb : 1 ≤ B) (h : B * τ < K^(d+1)) :
    ∃ p : State → ℝ, ∃ a : ℝ, 0 ≤ a ∧ let W := chain a (d+1);
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ W.observations = d+1 ∧ W.PositiveLeaves ∧
      (∀ y, W.Allows y → ∀ i, y i ≤ 1) ∧ 0 < W.value p τ ∧
      insured a ∈ restart (tilt K) τ W p ∧ tailMean p (insured a) τ = B * W.value p τ := by
  let P := K^(d+1)
  have bp := zero_lt_one.trans_le hb
  have pp : 0 < P := pow_pos (zero_lt_one.trans_le hk) _
  obtain ⟨e, he, ee⟩ := exists_between (lt_min (div_pos zero_lt_one bp)
    (div_pos (sub_pos.mpr h) (mul_pos (mul_pos bp ht) pp)))
  let a := B * e
  have ae : e ≤ a := le_mul_of_one_le_left he.le hb
  have al : a ≤ 1 := by
    unfold a
    rw [mul_comm]
    exact ((lt_div_iff₀ bp).mp (lt_min_iff.mp ee).1).le
  have el := ae.trans al
  have small : τ * B ≤ (1-τ*a)*P := by
    have c := (lt_div_iff₀ (mul_pos (mul_pos bp ht) pp)).mp (lt_min_iff.mp ee).2
    change e * (B * τ * P) < P - B * τ at c
    unfold a
    linarith
  let p := fun i : State => if i.1 then
    (if i.2 then τ * e else τ * (1-e)) else (if i.2 then 1-τ else 0)
  let w := fun i : State => if alarm i then p i else 0
  have hp : ∀ i, 0 ≤ p i := by
    rintro ⟨i,j⟩
    cases i <;> cases j <;> simp [p, sub_nonneg.mpr hu, mul_nonneg ht.le he.le,
      mul_nonneg ht.le (sub_nonneg.mpr el)]
  have hs : ∑ i, p i = 1 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [p]; ring
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    unfold w
    split
    · exact hp i
    · exact le_rfl
  have bw : ∀ i, w i ≤ p i := by
    intro i
    unfold w
    split
    · exact le_rfl
    · exact hp i
  have mw : ∑ i, w i = τ := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [w, alarm, p]; ring
  have hr (i : State) : 0 ≤ hazard i := by unfold hazard; split <;> simp
  have hy (i : State) : 0 ≤ insured a i := by
    unfold insured
    split
    · exact he.le.trans ae
    · exact le_rfl
  have er : tailMean p hazard τ = e := by
    rw [sparse τ p w hazard ht hp hw bw mw hr (by
      simp [meanReturn, Fintype.sum_prod_type, w, alarm, p, hazard])]
    simp [meanReturn, Fintype.sum_prod_type, w, alarm, p, hazard, ht.ne']
  have ey : tailMean p (insured a) τ = a := by
    rw [sparse τ p w (insured a) ht hp hw bw mw hy (by
      simp [meanReturn, Fintype.sum_prod_type, w, alarm, p, insured])]
    rw [div_eq_iff ht.ne']
    simp [meanReturn, Fintype.sum_prod_type, w, alarm, p, insured]; ring
  let W := chain a (d+1)
  have val : W.value p τ = e := by
    refine le_antisymm ((W.value_le p τ ht hazard
      ((cases_chain a d hazard).mpr (Or.inr rfl))).trans_eq er) ?_
    obtain ⟨_, _, x, hx, _, _, ex⟩ := W.attain p τ hp ht (hu.trans_eq hs.symm)
    rw [← ex]
    rcases (cases_chain a d x).mp hx with rfl | rfl
    · exact ae.trans_eq ey.symm
    · exact er.ge
  have odds : τ*a*p (true,false) ≤ (1-τ*a)*K^(d+1)*p (true,true) := by
    change τ*a*(τ*(1-e)) ≤ (1-τ*a)*P*(τ*e)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right small (mul_nonneg ht.le he.le))
    unfold a
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg ht.le ht.le) bp.le) (mul_self_nonneg e)]
  obtain ⟨hd, hl⟩ := shape a (he.le.trans ae) (d+1)
  refine ⟨p, a, he.le.trans ae, hp, hs, hd, hl, ?_, he.trans_eq val.symm,
    take K τ a hk ht hu al d p hp hs (mul_pos ht he) odds, ?_⟩
  · intro y hy' i
    rcases (cases_chain a d y).mp hy' with rfl | rfl
    · unfold insured; split <;> simp [al]
    · unfold hazard; split <;> simp
  · rw [val, ey]


theorem sharp (K τ B : ℝ) (d : ℕ) (hk : 1 ≤ K) (ht : 0 < τ) (hu : τ ≤ 1)
    (hb : 1 ≤ B) (h : B * τ < K^(d+1)) :
    ∃ p : State → ℝ, ∃ W : StopTree State,
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ W.observations = d+1 ∧ W.PositiveLeaves ∧
      (∀ y, W.Allows y → ∀ i, y i ≤ 1) ∧ 0 < W.value p τ ∧
      ∃ x ∈ restart (tilt K) τ W p, tailMean p x τ = B * W.value p τ := by
  obtain ⟨p, a, _, hp, hs, hd, hl, h1, h2, h3, h4⟩ := sharp_chain K τ B d hk ht hu hb h
  exact ⟨p, chain a (d+1), hp, hs, hd, hl, h1, h2, insured a, h3, h4⟩

/-- Exact test for a proposed approximation factor C ≥ 1. The lower
direction needs only four states, two actions and a repeated binary signal. -/
theorem factor_iff (K τ C : ℝ) (d : ℕ) (hk : 1 ≤ K) (ht : 0 < τ) (hu : τ ≤ 1)
    (hc : 1 ≤ C) :
    (∀ (S : Type) [Fintype S] (p : S → ℝ) (T : StopTree S)
      (u : (S → ℝ) → (S → Bool) → Bool → S → ℝ), OddsBound K u →
      (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → T.observations = d+1 → T.PositiveLeaves →
      ∀ x ∈ restart u τ T p, tailMean p x τ ≤ C * T.value p τ) ↔
    K^(d+1) ≤ C * τ := by
  constructor
  · intro h
    by_contra hbad
    have hv := lt_of_not_ge hbad
    obtain ⟨B, lo, hi⟩ := exists_between ((lt_div_iff₀ ht).mpr hv)
    obtain ⟨p, W, hp, hs, hd, hl, _, pos, x, hx, he⟩ :=
      sharp K τ B d hk ht hu (hc.trans lo.le) ((lt_div_iff₀ ht).mp hi)
    have e := h State p W (tilt K) (bounded K hk) hp hs hd hl x hx
    rw [he] at e
    exact (mul_lt_mul_of_pos_right lo pos).not_ge e
  · intro h S inst p T u ho hp hs hd hl x hx
    have v := odds_price u K τ T p hk ho hp hs ht hu hl x hx
    rw [hd] at v
    obtain ⟨_, _, y, hy, _, _, ey⟩ := T.attain p τ hp ht (hu.trans_eq hs.symm)
    have pos : 0 ≤ T.value p τ := by
      rw [← ey]
      exact (show 0 ≤ meanReturn p y from Finset.sum_nonneg fun i _ =>
        mul_nonneg (hp i) (leaf_bound T hl y hy i)).trans (mean_le_tail y _ ht hu hp hs)
    apply le_of_mul_le_mul_left _ ht
    apply v.trans
    rw [mul_left_comm τ C, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h pos


/-- The exact uniform factor under a pathwise product cap M, over trees
of arbitrary finite depth. A single observation already forces the bound. -/
theorem budget_factor_iff (M τ C : ℝ) (hk : 1 ≤ M) (ht : 0 < τ) (hu : τ ≤ 1)
    (hc : 1 ≤ C) :
    (∀ (S : Type) [Fintype S] (p : S → ℝ) (T : StopTree S)
      (u : (S → ℝ) → (S → Bool) → Bool → S → ℝ), PathBudget u T p M →
      (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → T.PositiveLeaves →
      ∀ x ∈ restart u τ T p, tailMean p x τ ≤ C * T.value p τ) ↔
    M ≤ C * τ := by
  constructor
  · intro h
    have one := (factor_iff M τ C 0 hk ht hu hc).mp
    rw [Nat.zero_add, pow_one] at one
    apply one
    intro S inst p T u ho hp hs hd hl
    have hb := uniform_budget u M T p hk ho hp hs 1 hd.le
    rw [pow_one] at hb
    exact h S p T u hb hp hs hl
  · intro h S inst p T u ho hp hs hl x hx
    have v := budget_price u M τ T p hk ho hp hs ht hu hl x hx
    obtain ⟨_, _, y, hy, _, _, ey⟩ := T.attain p τ hp ht (hu.trans_eq hs.symm)
    have pos : 0 ≤ T.value p τ := by
      rw [← ey]
      exact (show 0 ≤ meanReturn p y from Finset.sum_nonneg fun i _ =>
        mul_nonneg (hp i) (leaf_bound T hl y hy i)).trans (mean_le_tail y _ ht hu hp hs)
    apply le_of_mul_le_mul_left _ ht
    apply v.trans
    rw [mul_left_comm τ C, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h pos

end AgriLib.Risk.StopTree.Odds
