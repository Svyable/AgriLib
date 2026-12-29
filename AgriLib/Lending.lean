-- SPDX-License-Identifier: 0BSD
module
public import AgriLib.CreditLine
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Competitive uniform fees with endogenous participation -/
@[expose] public noncomputable section
namespace AgriLib.Lending
open Finset
variable {T : Type*} [Fintype T] (w v c : T → ℝ)

/-- Indifferent applicants enter. Each application requests the same facility. -/
def pool (p : ℝ) := univ.filter fun a => p ≤ v a

def demand (p : ℝ) := ∑ a ∈ pool v p, w a

/-- Cost net of interest revenue per accepted application. -/
def quote (p : ℝ) := (∑ a ∈ pool v p, w a * c a) / demand w v p

def profit (p : ℝ) := ∑ a ∈ pool v p, w a * (p - c a)

/-- Positive trade, voluntary participation and no viable strict undercut. -/
def clearingFee (p : ℝ) : Prop :=
  0 ≤ p ∧ 0 < demand w v p ∧ profit w v c p = 0 ∧
    ∀ u : ℝ, 0 ≤ u → u < p → profit w v c u < 0

theorem demand_pos (hw : ∀ a, 0 < w a) {p : ℝ} (h : (pool v p).Nonempty) :
    0 < demand w v p := sum_pos (fun a _ => hw a) h

theorem profit_eq {p : ℝ} (hd : 0 < demand w v p) :
    profit w v c p = demand w v p * (p - quote w v c p) := by
  unfold profit quote
  rw [mul_sub, mul_div_cancel₀ _ hd.ne']
  simp only [demand,mul_sub,sum_sub_distrib,sum_mul]

/-- Round a trading quote up to the cheapest participating valuation.
The pool stays unchanged and the profit gain is exact. -/
theorem round_fee {p : ℝ} (ne : (pool v p).Nonempty) :
    ∃ a, p ≤ v a ∧ pool v (v a) = pool v p ∧
      profit w v c (v a) = profit w v c p + demand w v p * (v a - p) := by
  obtain ⟨a,ha,lo⟩ := exists_min_image _ v ne
  have pa : p ≤ v a := (mem_filter.mp ha).2
  have eq : pool v (v a) = pool v p := by
    ext b
    constructor
    · exact fun h => mem_filter.mpr ⟨mem_univ _,pa.trans (mem_filter.mp h).2⟩
    · exact fun h => mem_filter.mpr ⟨mem_univ _,lo b h⟩
  refine ⟨a,pa,eq,?_⟩
  unfold profit demand
  rw [eq,sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun b _ => by ring

/-- Under adverse selection the first viable valuation identifies the
competitive pool. Its average cost gives the unique lowest viable fee. -/
theorem equilibrium_iff (hw : ∀ a, 0 < w a) (hc : ∀ a, 0 ≤ c a)
    (risk : ∀ a b, v a < v b → c a ≤ c b) :
    (∃ p, clearingFee w v c p) ↔
      ∃ a, 0 ≤ v a ∧ 0 ≤ profit w v c (v a) := by
  classical
  constructor
  · rintro ⟨p,hp,hd,hz,_⟩
    have ne : (pool v p).Nonempty := by
      by_contra! h
      simp [demand,h] at hd
    obtain ⟨a,pa,_,eq⟩ := round_fee w v c ne
    exact ⟨a,hp.trans pa,by rw [eq,hz,zero_add]; exact mul_nonneg hd.le (sub_nonneg.mpr pa)⟩
  · rintro ⟨a,ha,ok⟩
    let U := univ.filter fun b => 0 ≤ v b ∧ 0 ≤ profit w v c (v b)
    have ne : U.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,ha,ok⟩⟩
    obtain ⟨b,hb,first⟩ := exists_min_image _ v ne
    have viable := (mem_filter.mp hb).2.2
    have hd := demand_pos w v hw (p := v b) ⟨b,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
    let p := quote w v c (v b)
    have hp : 0 ≤ p := div_nonneg (sum_nonneg fun j _ => mul_nonneg (hw j).le (hc j)) hd.le
    have pb : p ≤ v b := by
      rw [profit_eq w v c hd] at viable
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right viable hd)
    have earlier (j : T) (hj : 0 ≤ v j) (lt : v j < v b) : profit w v c (v j) < 0 := by
      exact lt_of_not_ge fun h => lt.not_ge (first j (mem_filter.mpr ⟨mem_univ _,hj,h⟩))
    have cheap (j : T) (lt : v j < v b) : c j ≤ p := by
      apply (le_div_iff₀ hd).mpr
      unfold demand
      rw [mul_sum]
      refine sum_le_sum fun k hk => ?_
      rw [mul_comm (c j)]
      exact mul_le_mul_of_nonneg_left (risk j k (lt.trans_le (mem_filter.mp hk).2)) (hw k).le
    have same : pool v p = pool v (v b) := by
      ext j
      constructor
      · intro hj
        have pj : p ≤ v j := (mem_filter.mp hj).2
        refine mem_filter.mpr ⟨mem_univ _,le_of_not_gt fun lt => ?_⟩
        have small : ∀ k, v k < v b → 0 ≤ w k * (v j - c k) :=
          fun k hk => mul_nonneg (hw k).le (sub_nonneg.mpr ((cheap k hk).trans pj))
        have inc : profit w v c (v b) + demand w v (v b) * (v j - v b) ≤ profit w v c (v j) := by
          have sub : pool v (v b) ⊆ pool v (v j) :=
            fun k hk => mem_filter.mpr ⟨mem_univ _,lt.le.trans (mem_filter.mp hk).2⟩
          unfold profit demand
          rw [sum_mul,← sum_add_distrib]
          apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (f := fun k => w k * (v j - c k))
            fun k _ hn => small k (lt_of_not_ge fun he => hn (mem_filter.mpr ⟨mem_univ _,he⟩)))
          exact le_of_eq (sum_congr rfl fun k _ => by ring)
        rw [profit_eq w v c hd] at inc
        have h := mul_nonneg hd.le (sub_nonneg.mpr pj)
        unfold p at h
        linarith only [inc,h,earlier j (hp.trans pj) lt]
      · exact fun hj => mem_filter.mpr ⟨mem_univ _,pb.trans (mem_filter.mp hj).2⟩
    have dp : 0 < demand w v p := by unfold demand; rw [same]; exact hd
    refine ⟨p,hp,dp,?_,?_⟩
    · rw [profit_eq w v c dp]
      have eq : quote w v c p = p := by unfold quote demand; rw [same]; rfl
      rw [eq,sub_self,mul_zero]
    · intro u hu up
      have nu : (pool v u).Nonempty :=
        ⟨b,mem_filter.mpr ⟨mem_univ _,up.le.trans pb⟩⟩
      obtain ⟨j,uj,eq,rnd⟩ := round_fee w v c nu
      by_cases lt : v j < v b
      · have h := mul_nonneg (demand_pos w v hw nu).le (sub_nonneg.mpr uj)
        linarith only [rnd,h,earlier j (hu.trans uj) lt]
      have jb := le_of_not_gt lt
      have pools : pool v u = pool v (v b) := by
        ext k
        constructor
        · intro hk
          rw [← eq] at hk
          exact mem_filter.mpr ⟨mem_univ _,jb.trans (mem_filter.mp hk).2⟩
        · exact fun hk => mem_filter.mpr ⟨mem_univ _,(up.le.trans pb).trans (mem_filter.mp hk).2⟩
      rw [profit_eq w v c (demand_pos w v hw nu)]
      have cost : quote w v c u = p := by unfold quote demand; rw [pools]; rfl
      rw [cost]
      exact mul_neg_of_pos_of_neg (demand_pos w v hw nu) (sub_neg.mpr up)


theorem clearingFee_unique {p q : ℝ} (hp : clearingFee w v c p) (hq : clearingFee w v c q) :
    p = q := by
  exact le_antisymm (le_of_not_gt fun h => (hp.2.2.2 q hq.1 h).ne hq.2.2.1)
    (le_of_not_gt fun h => (hq.2.2.2 p hp.1 h).ne hp.2.2.1)

/-- No posted fee can remove excess demand while retaining positive trade
and covering costs iff the finite threshold test fails at every small pool. -/
theorem rationing_iff (hw : ∀ a, 0 < w a) (Q : ℝ) :
    (∀ p : ℝ, 0 ≤ p → 0 < demand w v p → demand w v p ≤ Q → profit w v c p < 0) ↔
    ∀ a, 0 ≤ v a → demand w v (v a) ≤ Q → profit w v c (v a) < 0 := by
  constructor
  · intro h a ha
    exact h _ ha (demand_pos w v hw ⟨a,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩)
  · intro test p hp hd cap
    have ne : (pool v p).Nonempty := by
      by_contra! h
      simp [demand,h] at hd
    obtain ⟨a,pa,eq,rnd⟩ := round_fee w v c ne
    have lim : demand w v (v a) ≤ Q := by unfold demand; rw [eq]; exact cap
    linarith only [rnd,test a (hp.trans pa) lim,mul_nonneg hd.le (sub_nonneg.mpr pa)]

/-- Random priority independent of type preserves zero profit. At a
binding capacity the common service fraction is uniquely determined. -/
theorem random_priority {p Q : ℝ} (h : clearingFee w v c p)
    (pos : 0 < Q) (scarce : Q < demand w v p) :
    let z := Q / demand w v p
    0 < z ∧ z < 1 ∧ z * demand w v p = Q ∧
      profit (fun a => z * w a) v c p = 0 ∧
      ∀ y : ℝ, y * demand w v p ≤ Q ↔ y ≤ z := by
  intro z
  have hd := h.2.1
  refine ⟨div_pos pos hd,(div_lt_one hd).mpr scarce,div_mul_cancel₀ _ hd.ne',?_,
    fun _ => (le_div_iff₀ hd).symm⟩
  have eq := h.2.2.1
  unfold profit at *
  simp only [mul_assoc,← mul_sum,eq,mul_zero]


/-- Maximum common service probability at applicant mass d and capacity Q.
At zero demand the choice is immaterial. -/
def service (Q d : ℝ) : ℝ := if d ≤ Q then 1 else Q / d

theorem service_spec (Q d : ℝ) (hq : 0 ≤ Q) :
    0 ≤ service Q d ∧ service Q d ≤ 1 ∧ service Q d * d ≤ Q ∧
    ∀ z : ℝ, z ≤ 1 → z * d ≤ Q → z ≤ service Q d := by
  unfold service
  split
  · rename_i hd
    exact ⟨zero_le_one,le_rfl,by simpa using hd,fun _ h _ => h⟩
  · rename_i h
    have lt := lt_of_not_ge h
    have pos := hq.trans_lt lt
    exact ⟨div_nonneg hq pos.le,(div_le_one pos).mpr lt.le,
      (div_mul_cancel₀ _ pos.ne').le,fun _ _ hz => (le_div_iff₀ pos).mpr hz⟩

variable {F : Type*} (value cost : F → T → ℝ) (Q : ℝ)

/-- For a finite menu of facilities the lender chooses one product,
a real fee and a common service probability. Allowing no trade handles
empty menus and unprofitable markets. No risk ordering is required. -/
theorem optimal_offer [Fintype F] (hw : ∀ a, 0 ≤ w a) (hq : 0 ≤ Q) :
    ∃ U : ℝ, 0 ≤ U ∧
      (U = 0 ∨ ∃ f a, 0 ≤ value f a ∧
        U = service Q (demand w (value f) (value f a)) *
          profit w (value f) (cost f) (value f a)) ∧
      ∀ f p z, 0 ≤ p → 0 ≤ z → z ≤ 1 → z * demand w (value f) p ≤ Q →
        z * profit w (value f) (cost f) p ≤ U := by
  classical
  let candidates := univ.filter fun x : F × T => 0 ≤ value x.1 x.2
  let score := fun x : F × T =>
    service Q (demand w (value x.1) (value x.1 x.2)) *
      profit w (value x.1) (cost x.1) (value x.1 x.2)
  let scores := insert 0 (candidates.image score)
  obtain ⟨U,mem,top⟩ := exists_max_image scores id ⟨0,mem_insert_self _ _⟩
  have nn : 0 ≤ U := top 0 (mem_insert_self _ _)
  refine ⟨U,nn,?_,?_⟩
  · rcases mem_insert.mp mem with e | img
    · exact Or.inl e
    obtain ⟨⟨f,a⟩,ha,eq⟩ := mem_image.mp img
    exact Or.inr ⟨f,a,(mem_filter.mp ha).2,eq.symm⟩
  intro f p z hp hz one cap
  by_cases neg : profit w (value f) (cost f) p ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hz neg).trans nn
  have ne : (pool (value f) p).Nonempty := by
    by_contra! h
    simp [profit,h] at neg
  obtain ⟨a,pa,same,eq⟩ := round_fee w (value f) (cost f) ne
  have hd : 0 ≤ demand w (value f) p := sum_nonneg fun j _ => hw j
  have dem : demand w (value f) (value f a) = demand w (value f) p := by
    unfold demand
    rw [same]
  have inc : profit w (value f) (cost f) p ≤ profit w (value f) (cost f) (value f a) := by
    rw [eq]
    exact le_add_of_nonneg_right (mul_nonneg hd (sub_nonneg.mpr pa))
  have sel : (f,a) ∈ candidates := mem_filter.mpr ⟨mem_univ _,hp.trans pa⟩
  have win : score (f,a) ≤ U := top _ (mem_insert_of_mem (mem_image_of_mem score sel))
  have frac := (service_spec Q (demand w (value f) p) hq).2.2.2 z one cap
  rw [← dem] at frac
  exact (mul_le_mul frac inc (le_of_not_ge neg) (hz.trans frac)).trans win

end AgriLib.Lending
