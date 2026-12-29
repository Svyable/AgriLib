-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.UniversalPrice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-prior price of reoptimization

A normalized root law turns normalizeCell into Bayesian conditioning at
every live history. Restarted expected loss is bounded by the original
tail optimum, without any factor per observation. Only the final passage
from mean to tail costs a factor. All ties are included.
-/
@[expose] public noncomputable section
namespace AgriLib.Risk.StopTree
variable {S : Type*} [Fintype S] (τ : ℝ) (T : StopTree S) (p : S → ℝ)

private theorem cell (b : S → Bool) (a : Bool) (x y : S → ℝ) (t : ℝ)
    (hp : ∀ i, 0 ≤ p i) (ht : 0 < τ) (hu : τ ≤ 1)
    (ih : ∀ q : S → ℝ, (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 →
      x ∈ restart normalizeCell τ T q → meanReturn q x ≤ T.value q τ)
    (hx : x ∈ restart normalizeCell τ T (normalizeCell p b a)) (hy : T.Allows y) :
    ∑ i, (if b i = a then p i else 0) * (x i - (t + max 0 (y i - t) / τ)) ≤ 0 := by
  let w := fun i => if b i = a then p i else 0
  let m := ∑ i, w i
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    unfold w
    split
    · exact hp i
    · exact le_rfl
  by_cases hm : 0 < m
  · let q := fun i => w i / m
    have he : normalizeCell p b a = q := by
      change (if 0 < m then q else p) = q
      exact ite_eq_left hm
    rw [he] at hx
    have hn : ∀ i, 0 ≤ q i := fun i => div_nonneg (hw i) hm.le
    have hs : ∑ i, q i = 1 := by
      unfold q
      rw [← Finset.sum_div, div_self hm.ne']
    obtain ⟨_, _, _, _, hmin, _⟩ := tail_duality q y τ hn ht (hu.trans_eq hs.symm)
    have h := (ih q hn hs hx).trans ((T.value_le q τ ht y hy).trans (hmin t))
    change ∑ i, w i * (x i - (t + max 0 (y i - t) / τ)) ≤ 0
    have eq (i : S) (z : ℝ) : w i * z / m = q i * z := by
      unfold q
      ring
    rw [← div_le_div_iff_of_pos_right hm, zero_div, Finset.sum_div]
    simp only [eq, mul_sub, mul_add, ← mul_div_assoc, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul, ← Finset.sum_div]
    exact sub_nonpos.mpr h
  · have hz : ∀ i, w i = 0 := by
      intro i
      exact le_antisymm ((Finset.single_le_sum (f := w) (fun j _ => hw j)
        (Finset.mem_univ i)).trans (le_of_not_gt hm)) (hw i)
    change ∑ i, w i * (x i - (t + max 0 (y i - t) / τ)) ≤ 0
    simp [hz]

theorem restart_mean_le (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (ht : 0 < τ) (hu : τ ≤ 1) (x : S → ℝ) (hx : x ∈ restart normalizeCell τ T p) :
    meanReturn p x ≤ T.value p τ := by
  induction T generalizing p x with
  | stop y =>
    obtain ⟨_, _, z, hz, _, _, e⟩ := (stop y).attain p τ hp ht (hu.trans_eq hs.symm)
    rw [Allows] at hz
    simp only [restart, Finset.mem_singleton] at hx
    rw [← e, hz, hx]
    exact mean_le_tail y _ ht hu hp hs
  | choose l r il ir =>
    rw [choose_value l p τ r hp ht (hu.trans_eq hs.symm)]
    rw [restart] at hx
    split at hx
    · rename_i h
      exact (il p hp hs x hx).trans_eq (min_eq_left h.le).symm
    · rename_i h
      split at hx
      · rename_i h'
        exact (ir p hp hs x hx).trans_eq (min_eq_right h'.le).symm
      · rename_i h'
        rcases Finset.mem_union.mp hx with a | a
        · exact (il p hp hs x a).trans_eq (min_eq_left (le_of_not_gt h')).symm
        · exact (ir p hp hs x a).trans_eq (min_eq_right (le_of_not_gt h)).symm
  | observe b l r il ir =>
    obtain ⟨_, _, y, hy, _, _, e⟩ := (observe b l r).attain p τ hp ht (hu.trans_eq hs.symm)
    rw [← e]
    rw [Allows] at hy
    obtain ⟨u, v, hu', hv, rfl⟩ := hy
    rw [restart] at hx
    obtain ⟨⟨f, g⟩, h, rfl⟩ := Finset.mem_image.mp hx
    let t := tailCut p (fun i => if b i then u i else v i) τ
    have h1 := cell τ l p b true f u t hp ht hu (fun q hn hm => il q hn hm f)
      (Finset.mem_product.mp h).1 hu'
    have h2 := cell τ r p b false g v t hp ht hu (fun q hn hm => ir q hn hm g)
      (Finset.mem_product.mp h).2 hv
    have H := add_nonpos h1 h2
    rw [← Finset.sum_add_distrib] at H
    apply sub_nonpos.mp
    refine le_trans (le_of_eq ?_) H
    unfold meanReturn tailMean tailRiskAtThreshold
    change (∑ i, p i * (if b i then f i else g i)) -
      (t + (∑ i, p i * max 0 ((if b i then u i else v i) - t)) / τ) = _
    conv_lhs =>
      rhs
      lhs
      rw [← one_mul t, ← hs, Finset.sum_mul]
    rw [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases hb : b i <;> simp [hb, mul_sub, mul_add, mul_div_assoc]

/-- Centering at any common lower endpoint handles signed losses. -/
theorem bayes_price (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (ht : 0 < τ) (hu : τ ≤ 1) (x : S → ℝ) (hx : x ∈ restart normalizeCell τ T p)
    (L : ℝ) (hl : ∀ i, L ≤ x i) :
    τ * (tailMean p x τ - L) ≤ T.value p τ - L := by
  obtain ⟨_, _, _, _, hm, _⟩ := tail_duality p x τ hp ht (hu.trans_eq hs.symm)
  have he (i : S) : max 0 (x i - L) = x i - L := max_eq_right (sub_nonneg.mpr (hl i))
  have h := hm L
  simp only [tailRiskAtThreshold, he, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hs, one_mul] at h
  apply le_trans _ (sub_le_sub (restart_mean_le τ T p hp hs ht hu x hx) (le_refl L))
  rw [mul_comm, ← le_div_iff₀ ht]
  unfold meanReturn tailMean tailRiskAtThreshold
  linarith

theorem bayes_damage (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (ht : 0 < τ) (hu : τ ≤ 1) (L H : ℝ)
    (h : ∀ x, T.Allows x → ∀ i, L ≤ x i ∧ x i ≤ H) :
    damage normalizeCell τ T p ≤ (1 - τ) * (H - L) := by
  obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_sup' (restart_nonempty normalizeCell τ T p)
    (fun y => tailMean p y τ - T.value p τ)
  have hr := h x (restart_allows normalizeCell τ T p x hx)
  have ha := bayes_price τ T p hp hs ht hu x hx L (fun i => (hr i).1)
  have hb := (tail_range p x τ L H hp ht (hu.trans_eq hs.symm) hr).2
  unfold damage
  rw [he]
  linarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hb)]

private theorem sparse (q x : S → ℝ) (ht : 0 < τ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (hb : ∀ i, q i ≤ p i) (hm : ∑ i, q i = τ)
    (hx : ∀ i, 0 ≤ x i) (e : meanReturn p x = meanReturn q x) :
    tailMean p x τ = meanReturn q x / τ := by
  have hc := hm.symm.le.trans (Finset.sum_le_sum fun i _ => hb i)
  obtain ⟨_, _, _, _, hmin, _⟩ := tail_duality p x τ hp ht hc
  apply le_antisymm _ (tail_certificate x _ ht hq hb hm).1
  apply (hmin 0).trans
  have z (i : S) : max 0 (x i) = x i := max_eq_right (hx i)
  simp only [tailRiskAtThreshold, sub_zero, z, zero_add]
  exact (congrArg (fun v => v / τ) e).le

/-- A warning has probability τ. Given the warning, a hazard also has
probability τ. Insurance costs a on the warning cell. At a = 1 the
conditional tie attains both bounds. For τ < a < 1 insurance is strictly
preferred locally and strictly worse ex ante. -/
theorem bayes_family (d : ℕ) (a : ℝ) (ht : 0 < τ) (hu : τ ≤ 1)
    (ha : τ ≤ a) (hb : a ≤ 1) :
    ∃ p : Bool × Bool → ℝ, ∃ W : StopTree (Bool × Bool),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ W.observations = d + 1 ∧
      (∀ x, W.Allows x → ∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      W.value p τ = τ ∧ damage normalizeCell τ W p = a - τ ∧
      (a < 1 → ∀ x ∈ restart normalizeCell τ W p, tailMean p x τ = a) := by
  let b : Bool × Bool → Bool := Prod.fst
  let p := fun i : Bool × Bool => if i.1 then
    (if i.2 then τ * τ else τ * (1 - τ)) else (if i.2 then 1 - τ else 0)
  let w := fun i : Bool × Bool => if b i then p i else 0
  let q := fun i : Bool × Bool => if i.1 then (if i.2 then τ else 1 - τ) else 0
  let z := fun i : Bool × Bool => if i.1 && i.2 then τ else 0
  let r := fun i : Bool × Bool => if i.1 && i.2 then (1 : ℝ) else 0
  let s := fun _ : Bool × Bool => a
  let f := fun _ : Bool × Bool => (0 : ℝ)
  let y := fun i => if b i then a else (0 : ℝ)
  have h0 := sub_nonneg.mpr hu
  have ha0 := ht.le.trans ha
  have hp : ∀ i, 0 ≤ p i := by
    rintro ⟨i,j⟩
    cases i <;> cases j <;> simp [p, h0, mul_nonneg ht.le h0, mul_nonneg ht.le ht.le]
  have hs : ∑ i, p i = 1 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [p, Fintype.sum_bool] <;> ring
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
    simp [w, b, p, Fintype.sum_bool] <;> ring
  have eq : normalizeCell p b true = q := by
    funext i
    change (if 0 < ∑ k, w k then (fun k => w k / ∑ j, w j) else p) i = q i
    rw [mw, ite_eq_left ht]
    rcases i with ⟨i,j⟩
    cases i <;> cases j <;> simp [w, q, b, p, ht.ne']
  have hq : ∀ i, 0 ≤ q i := by
    rintro ⟨i,j⟩
    cases i <;> cases j <;> simp [q, ht.le, h0]
  have mq : ∑ i, q i = 1 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [q, Fintype.sum_bool] <;> ring
  have hz : ∀ i, 0 ≤ z i := by intro i; unfold z; split <;> simp [ht.le]
  have bz : ∀ i, z i ≤ q i := by
    rintro ⟨i,j⟩
    cases i <;> cases j <;> simp [q, z, h0]
  have mz : ∑ i, z i = τ := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [z, Fintype.sum_bool]
  have hr : ∀ i, 0 ≤ r i := by intro i; unfold r; split <;> simp
  have hy : ∀ i, 0 ≤ y i := by intro i; unfold y; split <;> simp [ha0]
  have er : tailMean p r τ = τ := by
    rw [sparse τ p w r ht hp hw bw mw hr (by
      simp [meanReturn, Fintype.sum_prod_type, Fintype.sum_bool, w, b, p, r])]
    simp [meanReturn, Fintype.sum_prod_type, Fintype.sum_bool, w, b, p, r, ht.ne']
  have ey : tailMean p y τ = a := by
    rw [sparse τ p w y ht hp hw bw mw hy (by
      simp [meanReturn, Fintype.sum_prod_type, Fintype.sum_bool, w, b, p, y])]
    rw [div_eq_iff ht.ne']
    simp [meanReturn, Fintype.sum_prod_type, Fintype.sum_bool, w, b, p, y] <;> ring
  have ec : tailMean q r τ = 1 := by
    rw [sparse τ q z r ht hq hz bz mz hr (by
      simp [meanReturn, Fintype.sum_prod_type, Fintype.sum_bool, q, z, r])]
    simp [meanReturn, Fintype.sum_prod_type, Fintype.sum_bool, z, r, ht.ne']
  have cq := hu.trans_eq mq.symm
  have es : tailMean q s τ = a := by
    have h := tail_range q s τ a a hq ht cq (fun _ => ⟨le_rfl, le_rfl⟩)
    exact le_antisymm h.2 h.1
  let W := observe b (choose (deliver s d) (deliver r d)) (stop f)
  have sy : (fun i => if b i then s i else f i) = y := rfl
  have rr : (fun i => if b i then r i else f i) = r := by
    funext i
    cases h : i.1 <;> simp [b, r, f, h]
  have all : ∀ x, W.Allows x ↔ x = y ∨ x = r := by
    intro x
    simp only [W, Allows, (delivery s d).2, (delivery r d).2]
    constructor
    · rintro ⟨u, v, h, rfl, rfl⟩
      rcases h with rfl | rfl
      · exact Or.inl sy
      · exact Or.inr rr
    · rintro (rfl | rfl)
      · exact ⟨s, f, Or.inl rfl, rfl, sy.symm⟩
      · exact ⟨r, f, Or.inr rfl, rfl, rr.symm⟩
  have val : W.value p τ = τ := by
    refine le_antisymm ((W.value_le p τ ht r ((all r).mpr (Or.inr rfl))).trans_eq er) ?_
    obtain ⟨_, _, x, hx, _, _, e⟩ := W.attain p τ hp ht (hu.trans_eq hs.symm)
    rw [← e]
    rcases (all x).mp hx with rfl | rfl
    · exact ha.trans_eq ey.symm
    · exact er.ge
  have mem : s ∈ restart normalizeCell τ (deliver s d) q := by
    obtain ⟨x, hx⟩ := restart_nonempty normalizeCell τ (deliver s d) q
    have ex := ((delivery s d).2 x).mp (restart_allows normalizeCell τ _ q x hx)
    exact ex ▸ hx
  have vs := (delivery_value τ q s d hq ht cq).trans es
  have vr := (delivery_value τ q r d hq ht cq).trans ec
  have my : y ∈ restart normalizeCell τ W p := by
    unfold W
    rw [restart, eq]
    apply Finset.mem_image.mpr
    refine ⟨(s, f), Finset.mem_product.mpr ⟨?_, ?_⟩, sy⟩
    · change s ∈ restart normalizeCell τ (choose (deliver s d) (deliver r d)) q
      rw [restart, vs, vr, ite_eq_right (not_lt.mpr hb)]
      split
      · exact mem
      · exact Finset.mem_union_left _ mem
    · simp [restart]
  refine ⟨p, W, hp, hs, ?_, ?_, val, ?_, ?_⟩
  · simp [W, observations, (delivery r d).1, (delivery s d).1]
  · intro x hx i
    rcases (all x).mp hx with rfl | rfl
    · exact ⟨hy i, by unfold y; split <;> simp [hb]⟩
    · exact ⟨hr i, by unfold r; split <;> simp⟩
  · obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_sup' (restart_nonempty normalizeCell τ W p)
      (fun u => tailMean p u τ - W.value p τ)
    apply le_antisymm
    · unfold damage
      rw [he, val]
      rcases (all x).mp (restart_allows normalizeCell τ W p x hx) with rfl | rfl
      · exact le_of_eq (congrArg (fun v => v - τ) ey)
      · exact sub_le_sub (er.le.trans ha) le_rfl
    · have h : tailMean p y τ - W.value p τ ≤ damage normalizeCell τ W p :=
        Finset.le_sup' (fun u => tailMean p u τ - W.value p τ) my
      rwa [ey, val] at h
  · intro lt x hx
    unfold W at hx
    rw [restart, eq] at hx
    obtain ⟨⟨u, v⟩, h, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hu', hv⟩ := Finset.mem_product.mp h
    change u ∈ restart normalizeCell τ (choose (deliver s d) (deliver r d)) q at hu'
    rw [restart, vs, vr, ite_eq_left lt] at hu'
    have eu := ((delivery s d).2 u).mp (restart_allows normalizeCell τ _ q u hu')
    have ev : v = f := by simpa [restart] using hv
    subst u v
    exact ey

end AgriLib.Risk.StopTree
