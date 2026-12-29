-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.TimeConsistency
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Universal price of restarting under probability ceilings

The number of scenarios and total cap mass are unrestricted. Normalizing
the caps on a signal cell is a model choice, not conditioning a fixed prior.
The example has two live signals, unit caps and a strict local preference.
Extra observations after commitment demonstrate sharpness at exact depth.
-/
@[expose] public noncomputable section
namespace AgriLib.Risk.StopTree
open scoped Classical
variable {S : Type*} [Fintype S]

def observations : StopTree S → ℕ
  | .stop _ => 0
  | .choose l r => max l.observations r.observations
  | .observe _ l r => max l.observations r.observations + 1

theorem tail_range (c x : S → ℝ) (τ L H : ℝ) (hn : ∀ i, 0 ≤ c i)
    (ht : 0 < τ) (hc : τ ≤ ∑ i, c i) (h : ∀ i, L ≤ x i ∧ x i ≤ H) :
    L ≤ tailMean c x τ ∧ tailMean c x τ ≤ H := by
  obtain ⟨hp, _, hm, he, _, _⟩ := tail_duality c x τ hn ht hc
  unfold tailMean
  rw [← he, le_div_iff₀ ht, div_le_iff₀ ht, mul_comm L, mul_comm H]
  unfold meanReturn
  constructor
  · conv_lhs => rw [← hm, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).1 (hp i)
  · conv_rhs => rw [← hm, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).2 (hp i)

variable (u : (S → ℝ) → (S → Bool) → Bool → S → ℝ)
    (τ : ℝ) (T : StopTree S) (c : S → ℝ)

theorem universal_bound (L H : ℝ) (hn : ∀ i, 0 ≤ c i)
    (ht : 0 < τ) (hc : τ ≤ ∑ i, c i)
    (h : ∀ x, T.Allows x → ∀ i, L ≤ x i ∧ x i ≤ H) :
    0 ≤ damage u τ T c ∧ damage u τ T c ≤ H - L := by
  obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_sup' (restart_nonempty u τ T c)
    (fun y => tailMean c y τ - T.value c τ)
  obtain ⟨_, _, y, hy, _, _, ey⟩ := T.attain c τ hn ht hc
  have ha := restart_allows u τ T c x hx
  unfold damage
  rw [he]
  exact ⟨sub_nonneg.mpr (T.value_le c τ ht x ha), sub_le_sub
    (tail_range c x τ L H hn ht hc (h x ha)).2
    ((tail_range c y τ L H hn ht hc (h y hy)).1.trans_eq ey)⟩

theorem no_signal (hn : ∀ i, 0 ≤ c i) (ht : 0 < τ) (hc : τ ≤ ∑ i, c i)
    (hz : T.observations = 0) : damage u τ T c = 0 := by
  apply (consistent_iff u τ T c hn ht hc).mpr
  intro x hx
  apply (aligned_iff τ T c hn ht hc x (restart_allows u τ T c x hx)).mpr
  induction T with
  | stop y =>
    obtain ⟨_, _, z, h, _, _, e⟩ := (stop y).attain c τ hn ht hc
    rw [Allows] at h
    simp only [restart, Finset.mem_singleton] at hx
    rw [h] at e
    rw [hx]
    exact e
  | observe b l r _ _ => simp [observations] at hz
  | choose l r il ir =>
    have hl : l.observations = 0 := Nat.eq_zero_of_le_zero
      ((le_max_left _ r.observations).trans hz.le)
    have hr : r.observations = 0 := Nat.eq_zero_of_le_zero
      ((le_max_right l.observations _).trans hz.le)
    rw [choose_value l c τ r hn ht hc]
    rw [restart] at hx
    split at hx
    · rename_i h
      exact (il hl hx).trans (min_eq_left h.le).symm
    · rename_i h
      split at hx
      · rename_i h'
        exact (ir hr hx).trans (min_eq_right h'.le).symm
      · rename_i h'
        rcases Finset.mem_union.mp hx with a | a
        · exact (il hl a).trans (min_eq_left (le_of_not_gt h')).symm
        · exact (ir hr a).trans (min_eq_right (le_of_not_gt h)).symm

/-- Delay the delivery of a committed loss vector. -/
def deliver (x : S → ℝ) : ℕ → StopTree S
  | 0 => stop x
  | n + 1 => observe (fun _ => true) (deliver x n) (stop x)

omit [Fintype S] in
theorem delivery (x : S → ℝ) (n : ℕ) :
    (deliver x n).observations = n ∧ ∀ y, (deliver x n).Allows y ↔ y = x := by
  induction n with
  | zero => simp [deliver, observations, Allows]
  | succ n ih => simp [deliver, observations, Allows, ih.1, ih.2]

theorem delivery_value (x : S → ℝ) (n : ℕ) (hn : ∀ i, 0 ≤ c i)
    (ht : 0 < τ) (hc : τ ≤ ∑ i, c i) :
    (deliver x n).value c τ = tailMean c x τ := by
  obtain ⟨_, _, y, hy, _, _, he⟩ := (deliver x n).attain c τ hn ht hc
  rw [(delivery x n).2 y] at hy
  exact he.symm.trans (congrArg (fun z => tailMean c z τ) hy)

private theorem peak (x : S → ℝ) (a : S) (ht : 0 < τ) (hu : τ ≤ 1)
    (h : ∀ i, x i ≤ x a) : tailMean (fun _ => 1) x τ = x a := by
  let q : S → ℝ := fun i => if i = a then τ else 0
  have hm : ∑ i, q i = τ := by simp [q]
  have hn : ∀ i, 0 ≤ q i := by intro i; unfold q; split <;> simp [ht.le]
  have hb : ∀ i, q i ≤ 1 := by intro i; unfold q; split <;> simp [hu]
  have hc : τ ≤ ∑ _i : S, (1 : ℝ) := hm.symm.le.trans (Finset.sum_le_sum fun i _ => hb i)
  apply le_antisymm
  · obtain ⟨_, _, _, _, he, _⟩ := tail_duality (fun _ => 1) x τ (fun _ => zero_le_one) ht hc
    apply (he (x a)).trans
    have z (i : S) : max 0 (x i - x a) = 0 := max_eq_left (sub_nonpos.mpr (h i))
    simp [tailRiskAtThreshold, z]
  · have e := (tail_certificate (w := fun _ => 1) x (tailCut (fun _ => 1) x τ) ht hn hb hm).1
    have eq : meanReturn q x / τ = x a := by
      rw [div_eq_iff ht.ne']
      simp [meanReturn, q, mul_comm]
    rw [eq] at e
    exact e

/-- For every positive depth and every safe price in (0,1), strict
conditional reoptimization sends every restarted rule to unit root risk. -/
theorem price_family (d : ℕ) (a : ℝ) (ht : 0 < τ) (hu : τ ≤ 1)
    (ha : 0 < a) (hb : a < 1) :
    ∃ n : ℕ, ∃ W : StopTree (Bool × Fin (n+1)),
      W.observations = d + 1 ∧
      (∀ x, W.Allows x → ∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      W.value (fun _ => 1) τ = a ∧
      (∀ x ∈ restart normalizeCell τ W (fun _ => 1), tailMean (fun _ => 1) x τ = 1) ∧
      damage normalizeCell τ W (fun _ => 1) = 1 - a := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (a * τ))
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have hsmall : 1 / N / τ < a := by
    rw [div_lt_iff₀ ht, div_lt_iff₀ hN, mul_comm (a * τ)]
    exact (div_lt_iff₀ (mul_pos ha ht)).mp (hn.trans (lt_add_of_pos_right _ zero_lt_one))
  let b : Bool × Fin (n+1) → Bool := Prod.fst
  let j : Bool × Fin (n+1) := (true, 0)
  let r := fun i : Bool × Fin (n+1) => if i = j then (1 : ℝ) else 0
  let s := fun _ : Bool × Fin (n+1) => a
  let p := normalizeCell (fun _ => 1) b true
  have ep : p = fun i => if i.1 then 1 / N else 0 := by
    funext i
    have e : (∑ k : Bool × Fin (n+1), if b k = true then (1:ℝ) else 0) = N := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp [b, N]
    unfold p normalizeCell
    dsimp only
    rw [e, ite_eq_left hN]
    cases hi : i.1 <;> simp [b, hi]
  have hp : ∀ i, 0 ≤ p i := by
    intro i
    simp only [ep]
    split
    · exact div_nonneg zero_le_one hN.le
    · exact le_rfl
  have hm : ∑ i, p i = 1 := by
    rw [ep]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false, Finset.sum_const_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    change N * (1 / N) = 1
    rw [← mul_div_assoc, mul_one, div_self hN.ne']
  have hc := hu.trans_eq hm.symm
  have es : tailMean p s τ = a := by
    exact le_antisymm (tail_range p s τ a a hp ht hc (fun _ => ⟨le_rfl, le_rfl⟩)).2
      (tail_range p s τ a a hp ht hc (fun _ => ⟨le_rfl, le_rfl⟩)).1
  have er : tailMean p r τ < a := by
    obtain ⟨_, _, _, _, he, _⟩ := tail_duality p r τ hp ht hc
    apply (he 0).trans_lt
    have e : tailRiskAtThreshold p r τ 0 = 1 / N / τ := by
      have pos : ∀ i, 0 ≤ r i := by intro i; unfold r; split <;> simp
      have z (i) : max 0 (r i) = r i := max_eq_right (pos i)
      simp only [tailRiskAtThreshold, sub_zero, z, zero_add]
      simp [r, mul_ite, ep, j]
    exact e.trans_lt hsmall
  have pref : (deliver r d).value p τ < (deliver s d).value p τ := by
    rw [delivery_value τ p r d hp ht hc, delivery_value τ p s d hp ht hc, es]
    exact er
  let W := observe b (choose (deliver r d) (deliver s d)) (stop s)
  let z := fun i => if b i then r i else s i
  have ez : tailMean (fun _ => 1) z τ = 1 := by
    have hj : z j = 1 := by simp [z, b, j, r]
    refine (peak τ z j ht hu ?_).trans hj
    intro i
    rw [hj]
    unfold z r s
    split_ifs <;> first | exact le_rfl | exact hb.le | exact zero_le_one
  have all : ∀ x, W.Allows x ↔ x = z ∨ x = s := by
    intro x
    simp only [W, Allows, (delivery r d).2, (delivery s d).2]
    constructor
    · rintro ⟨u, v, h, rfl, rfl⟩
      rcases h with rfl | rfl
      · exact Or.inl rfl
      · right; simp
    · rintro (rfl | rfl)
      · exact ⟨r, s, Or.inl rfl, rfl, rfl⟩
      · exact ⟨s, s, Or.inr rfl, rfl, by simp⟩
  have hs : tailMean (fun _ => 1) s τ = a := peak τ s j ht hu (fun _ => le_rfl)
  have mass : τ ≤ ∑ _i : Bool × Fin (n+1), (1 : ℝ) := by
    exact hc.trans (Finset.sum_le_sum fun i _ => by
      simp only [ep]; split
      · exact (div_le_iff₀ hN).mpr (by rw [one_mul]; exact le_add_of_nonneg_left (Nat.cast_nonneg _))
      · exact zero_le_one)
  have val : W.value (fun _ => 1) τ = a := by
    refine le_antisymm ((W.value_le _ τ ht s ((all s).mpr (Or.inr rfl))).trans_eq hs) ?_
    obtain ⟨_, _, x, hx, _, _, e⟩ := W.attain _ τ (fun _ => zero_le_one) ht mass
    rw [← e]
    rcases (all x).mp hx with rfl | rfl
    · exact hb.le.trans_eq ez.symm
    · exact hs.ge
  have bad : ∀ x ∈ restart normalizeCell τ W (fun _ => 1), tailMean (fun _ => 1) x τ = 1 := by
    intro x hx
    rw [show W = observe b (choose (deliver r d) (deliver s d)) (stop s) from rfl, restart] at hx
    obtain ⟨⟨y, v⟩, h, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hy, hv⟩ := Finset.mem_product.mp h
    change y ∈ restart normalizeCell τ (choose (deliver r d) (deliver s d)) p at hy
    rw [restart, ite_eq_left pref] at hy
    have ey := (delivery r d).2 y |>.mp (restart_allows normalizeCell τ _ p y hy)
    have ev : v = s := by simpa [restart] using hv
    subst y v
    exact ez
  refine ⟨n, W, ?_, ?_, val, bad, ?_⟩
  · simp [W, observations, (delivery r d).1, (delivery s d).1]
  · intro x hx i
    rcases (all x).mp hx with rfl | rfl
    · unfold z r s
      split_ifs <;> simp [ha.le, hb.le]
    · exact ⟨ha.le, hb.le⟩
  · obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_sup' (restart_nonempty normalizeCell τ W (fun _ => 1))
      (fun y => tailMean (fun _ => 1) y τ - W.value (fun _ => 1) τ)
    exact he.trans (congrArg₂ (· - ·) (bad x hx) val)

end AgriLib.Risk.StopTree
