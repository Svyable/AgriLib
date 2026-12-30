-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.BayesPrice
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Per-observation odds distortion

After masking to the signal cell, the next belief is proportional to
the surviving weights times factors in [1,K]. Thus relative likelihoods
move by at most K per observation. This allows new tilts even on repeated
signals. A zero-mass cell may use any probability law.
-/
@[expose] public noncomputable section
namespace AgriLib.Risk.StopTree
variable {S : Type*} [Fintype S]

def OddsBound (K : ℝ) (u : (S → ℝ) → (S → Bool) → Bool → S → ℝ) : Prop :=
  ∀ p, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → ∀ b a,
    (∀ i, 0 ≤ u p b a i) ∧ (∑ i, u p b a i) = 1 ∧
    ∃ m : ℝ, 0 ≤ m ∧ ∀ i, let w := if b i = a then p i else 0;
                          w ≤ m * u p b a i ∧ m * u p b a i ≤ K * w

def PositiveLeaves : StopTree S → Prop
  | .stop x => ∀ i, 0 ≤ x i
  | .choose l r | .observe _ l r => PositiveLeaves l ∧ PositiveLeaves r

omit [Fintype S] in
theorem leaf_bound (T : StopTree S) (h : T.PositiveLeaves) (x : S → ℝ) (hx : T.Allows x) :
    ∀ i, 0 ≤ x i := by
  induction T generalizing x with
  | stop y => rw [Allows] at hx; subst x; exact h
  | choose l r il ir =>
    rw [Allows] at hx
    exact hx.elim (il h.1 x) (ir h.2 x)
  | observe b l r il ir =>
    rw [Allows] at hx
    obtain ⟨y, z, hy, hz, rfl⟩ := hx
    intro i
    dsimp only
    split
    · exact il h.1 y hy i
    · exact ir h.2 z hz i

variable (u : (S → ℝ) → (S → Bool) → Bool → S → ℝ)
  (K τ : ℝ) (T : StopTree S) (p : S → ℝ)


/-- A history-dependent allowance. Each realized answer can spend a
different odds factor k, leaving R with R*k = M. Choices are alternatives,
so each must satisfy the same budget. Unused capacity may expire at leaves. -/
def PathBudget : StopTree S → (S → ℝ) → ℝ → Prop
  | .stop _, _, _ => True
  | .choose l r, q, M => PathBudget l q M ∧ PathBudget r q M
  | .observe b l r, q, M => ∀ a : Bool,
      ∃ k R : ℝ, 1 ≤ k ∧ 1 ≤ R ∧ R*k = M ∧
      (∀ i, 0 ≤ u q b a i) ∧ (∑ i, u q b a i) = 1 ∧
      (∃ m : ℝ, 0 ≤ m ∧ ∀ i, let w := if b i = a then q i else 0;
        w ≤ m * u q b a i ∧ m * u q b a i ≤ k * w) ∧
      (if a then PathBudget l (u q b a) R else PathBudget r (u q b a) R)

theorem uniform_budget (hk : 1 ≤ K) (ho : OddsBound K u) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (n : ℕ) (hd : T.observations ≤ n) :
    PathBudget u T p (K^n) := by
  induction T generalizing p n with
  | stop x => simp [PathBudget]
  | choose l r il ir =>
    rw [observations, max_le_iff] at hd
    rw [PathBudget]
    exact ⟨il p hp hs n hd.1, ir p hp hs n hd.2⟩
  | observe b l r il ir =>
    rw [observations] at hd
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hd)
    | succ n =>
      have dd := max_le_iff.mp (Nat.le_of_succ_le_succ hd)
      rw [PathBudget]
      intro a
      obtain ⟨hn, hm, hw⟩ := ho p hp hs b a
      refine ⟨K, K^n, hk, one_le_pow₀ hk, (pow_succ K n).symm, hn, hm, hw, ?_⟩
      split
      · exact il _ hn hm n dd.1
      · exact ir _ hn hm n dd.2

private theorem transfer (b : S → Bool) (a : Bool) (x y : S → ℝ) (t : ℝ)
    (R : ℝ) (kn : 0 ≤ R) (hn : ∀ i, 0 ≤ u p b a i) (hm : ∑ i, u p b a i = 1)
    (bound : ∃ m : ℝ, 0 ≤ m ∧ ∀ i, let w := if b i = a then p i else 0;
      w ≤ m * u p b a i ∧ m * u p b a i ≤ K * w)
    (ht : 0 < τ) (hu : τ ≤ 1) (ht' : 0 ≤ t)
    (hx : ∀ i, 0 ≤ x i)
    (ih : meanReturn (u p b a) x ≤ R * T.value (u p b a) τ) (hy : T.Allows y) :
    ∑ i, (if b i = a then p i else 0) * (x i - (R*K) * (t + max 0 (y i - t) / τ)) ≤ 0 := by
  let q := u p b a
  let w := fun i => if b i = a then p i else 0
  let f := fun i => t + max 0 (y i - t) / τ
  obtain ⟨m, h0, hw⟩ := bound
  obtain ⟨_, _, _, _, hmin, _⟩ := tail_duality q y τ hn ht (hu.trans_eq hm.symm)
  have e : meanReturn q f = tailRiskAtThreshold q y τ t := by
    simp only [f, meanReturn, mul_add, ← mul_div_assoc, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_div, show ∑ i, q i = 1 from hm, one_mul,
      tailRiskAtThreshold]
  have h := ih.trans (mul_le_mul_of_nonneg_left
    ((T.value_le q τ ht y hy).trans (hmin t)) kn)
  rw [← e] at h
  change ∑ i, w i * (x i - (R*K) * f i) ≤ 0
  simp only [mul_sub, Finset.sum_sub_distrib, sub_nonpos]
  calc
    _ ≤ m * meanReturn q x := by
      rw [meanReturn, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hw i).1 (hx i)
    _ ≤ m * (R * meanReturn q f) := mul_le_mul_of_nonneg_left h h0
    _ ≤ _ := by
      rw [meanReturn, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have hf : 0 ≤ f i := add_nonneg ht' (div_nonneg (le_max_left _ _) ht.le)
      have hi : m * q i ≤ K * w i := (hw i).2
      linarith only [mul_le_mul_of_nonneg_right hi (mul_nonneg kn hf)]

theorem budget_mean (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (ht : 0 < τ) (hu : τ ≤ 1) (hl : T.PositiveLeaves)
    (x : S → ℝ) (hx : x ∈ restart u τ T p) (M : ℝ) (hM : 1 ≤ M) (hd : PathBudget u T p M) :
    meanReturn p x ≤ M * T.value p τ := by
  induction T generalizing p x M with
  | stop y =>
    obtain ⟨_, _, z, hz, _, _, e⟩ := (stop y).attain p τ hp ht (hu.trans_eq hs.symm)
    rw [Allows] at hz
    simp only [restart, Finset.mem_singleton] at hx
    rw [← e, hz, hx]
    have h : 0 ≤ meanReturn p y := Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hl i)
    have hy : meanReturn p y ≤ tailMean p y τ := mean_le_tail y _ ht hu hp hs
    exact hy.trans (le_mul_of_one_le_left (h.trans hy) hM)
  | choose l r il ir =>
    rw [PathBudget] at hd
    have L := il p hp hs hl.1 x
    have R := ir p hp hs hl.2 x
    rw [choose_value l p τ r hp ht (hu.trans_eq hs.symm)]
    rw [restart] at hx
    split at hx
    · rename_i h
      rw [min_eq_left h.le]
      exact L hx M hM hd.1
    · rename_i h
      split at hx
      · rename_i h'
        rw [min_eq_right h'.le]
        exact R hx M hM hd.2
      · rename_i h'
        rcases Finset.mem_union.mp hx with a | a
        · rw [min_eq_left (le_of_not_gt h')]
          exact L a M hM hd.1
        · rw [min_eq_right (le_of_not_gt h)]
          exact R a M hM hd.2
  | observe b l r il ir =>
    rw [PathBudget] at hd
    obtain ⟨k, A, _, ha, ea, na, ma, wa, la⟩ := hd true
    obtain ⟨j, B, _, hb, eb, nb, mb, wb, lb⟩ := hd false
    change PathBudget u l (u p b true) A at la
    change PathBudget u r (u p b false) B at lb
    obtain ⟨_, _, y, hy, _, _, e⟩ := (observe b l r).attain p τ hp ht (hu.trans_eq hs.symm)
    have ny := leaf_bound _ hl y hy
    have ct : 0 ≤ tailCut p y τ := by
      unfold tailCut
      dsimp only
      split
      · rename_i ne
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.max'_mem _ ne)).1
        exact hi ▸ ny i
      · exact le_rfl
    rw [← e]
    rw [Allows] at hy
    obtain ⟨v, w, hv, hw, rfl⟩ := hy
    rw [restart] at hx
    obtain ⟨⟨f, g⟩, h, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hf, hg⟩ := Finset.mem_product.mp h
    let t := tailCut p (fun i => if b i then v i else w i) τ
    have h1 := transfer u k τ l p b true f v t A (zero_le_one.trans ha) na ma wa ht hu ct
      (leaf_bound l hl.1 f (restart_allows u τ _ _ f hf))
      (il _ na ma hl.1 f hf A ha la) hv
    have h2 := transfer u j τ r p b false g w t B (zero_le_one.trans hb) nb mb wb ht hu ct
      (leaf_bound r hl.2 g (restart_allows u τ _ _ g hg))
      (ir _ nb mb hl.2 g hg B hb lb) hw
    rw [ea] at h1
    rw [eb] at h2
    have H := add_nonpos h1 h2
    rw [← Finset.sum_add_distrib] at H
    apply sub_nonpos.mp
    refine le_trans (le_of_eq ?_) H
    change (∑ i, p i * (if b i then f i else g i)) -
      M * (t + (∑ i, p i * max 0 ((if b i then v i else w i) - t)) / τ) = _
    conv_lhs =>
      rhs
      rhs
      lhs
      rw [← one_mul t, ← hs, Finset.sum_mul]
    rw [Finset.sum_div, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases b i <;> simp <;> ring

theorem odds_mean (hk : 1 ≤ K) (ho : OddsBound K u) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (ht : 0 < τ) (hu : τ ≤ 1) (hl : T.PositiveLeaves)
    (x : S → ℝ) (hx : x ∈ restart u τ T p) (n : ℕ) (hd : T.observations ≤ n) :
    meanReturn p x ≤ K^n * T.value p τ :=
  budget_mean u τ T p hp hs ht hu hl x hx _ (one_le_pow₀ hk)
    (uniform_budget u K T p hk ho hp hs n hd)

theorem budget_price (hk : 1 ≤ K) (ho : PathBudget u T p K) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (ht : 0 < τ) (hu : τ ≤ 1) (hl : T.PositiveLeaves)
    (x : S → ℝ) (hx : x ∈ restart u τ T p) :
    τ * tailMean p x τ ≤ K * T.value p τ := by
  have h := budget_mean u τ T p hp hs ht hu hl x hx K hk ho
  have nx := leaf_bound T hl x (restart_allows u τ T p x hx)
  obtain ⟨_, _, _, _, hm, _⟩ := tail_duality p x τ hp ht (hu.trans_eq hs.symm)
  have z (i : S) : max 0 (x i) = x i := max_eq_right (nx i)
  apply le_trans _ h
  rw [mul_comm, ← le_div_iff₀ ht]
  have he := hm 0
  simp only [tailRiskAtThreshold, sub_zero, z, zero_add] at he
  exact he

theorem odds_price (hk : 1 ≤ K) (ho : OddsBound K u) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (ht : 0 < τ) (hu : τ ≤ 1) (hl : T.PositiveLeaves)
    (x : S → ℝ) (hx : x ∈ restart u τ T p) :
    τ * tailMean p x τ ≤ K^T.observations * T.value p τ := by
  exact budget_price u _ τ T p (one_le_pow₀ hk)
    (uniform_budget u K T p hk ho hp hs _ le_rfl) hp hs ht hu hl x hx

end AgriLib.Risk.StopTree
