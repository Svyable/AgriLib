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

end AgriLib.Risk.StopTree
