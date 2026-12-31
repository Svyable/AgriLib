-- SPDX-License-Identifier: 0BSD
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A shortage of D or no shortage. Ship x through a road and store in
series before revelation, y by a backup road after a shortage. The remaining
D-x-y is bought locally. Without a signal x is also sent in the good state.
With perfect warning the good state sends zero (nonnegative freight). -/
noncomputable section
namespace AgriLib.Stage

def route (D S R x y : ℝ) := 0 ≤ x ∧ x ≤ S ∧ 0 ≤ y ∧ y ≤ R ∧ x+y ≤ D

def optimum (D S R a b v : ℝ) :=
  (∃ x y, route D S R x y ∧ a*x+b*y = v) ∧
  ∀ x y, route D S R x y → a*x+b*y ≤ v

/-- Savings from the all-local benchmark, with probability q of shortage,
local price p, early charge e, late charge l and good-state dispatch z. -/
theorem account (D q p e l x y z : ℝ) :
    q*p*D - (q*(e*x+l*y+p*(D-x-y)) + (1-q)*e*z) =
      q*(p-e)*x + q*(p-l)*y - (1-q)*e*z := by ring

theorem blind (q p e l x y : ℝ) :
    q*(p-e)*x + q*(p-l)*y - (1-q)*e*x =
    (q*p-e)*x + q*(p-l)*y := by ring

theorem first {D S R a b : ℝ} (s : 0 ≤ S) (sd : S ≤ D) (r : 0 ≤ R)
    (ab : b ≤ a) (hb : 0 ≤ b) :
    optimum D S R a b (a*S + b*min R (D-S)) := by
  refine ⟨⟨S,min R (D-S),⟨s,le_rfl,le_min r (sub_nonneg.mpr sd),
    min_le_left _ _,by linarith [min_le_right R (D-S)]⟩,rfl⟩,?_⟩
  rintro x y ⟨_,hx,_,hy,cap⟩
  have h : x+y ≤ S + min R (D-S) := by
    rw [← sub_le_iff_le_add']
    exact le_min (by linarith) (by linarith)
  linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ab), mul_le_mul_of_nonneg_left h hb]

theorem backup {D S R c b : ℝ} (s : 0 ≤ S) (r : 0 ≤ R) (rd : R ≤ D)
    (cb : c ≤ b) (hb : 0 ≤ b) :
    optimum D S R c b (b*R + max 0 c * min S (D-R)) := by
  rcases le_total 0 c with h|h
  · rw [max_eq_right h]
    obtain ⟨⟨y,x,⟨y0,yr,x0,xs,d⟩,eq⟩,bound⟩ := first r rd s cb h
    refine ⟨⟨x,y,⟨x0,xs,y0,yr,by linarith⟩,by linarith⟩,?_⟩
    rintro i j ⟨i0,is,j0,jr,k⟩
    rw [add_comm]
    exact bound j i ⟨j0,jr,i0,is,by linarith⟩
  · rw [max_eq_left h, zero_mul, add_zero]
    refine ⟨⟨0,R,⟨le_rfl,s,r,le_rfl,by linarith⟩,by ring⟩,?_⟩
    rintro x y ⟨hx,_,_,hy,_⟩
    linarith [mul_nonpos_of_nonpos_of_nonneg h hx, mul_le_mul_of_nonneg_left hy hb]

def premium (D S R a b c : ℝ) := (a-b)*S + (b-max 0 c)*min S (D-R)

theorem exact_price {D S R a b c : ℝ} (s : 0 ≤ S) (sd : S ≤ D)
    (r : 0 ≤ R) (rd : R ≤ D) (ab : b ≤ a) (cb : c ≤ b) (hb : 0 ≤ b) :
    ∃ v w, optimum D S R a b v ∧ optimum D S R c b w ∧ v-w = premium D S R a b c := by
  refine ⟨_,_,first s sd r ab hb,backup s r rd cb hb,?_⟩
  unfold premium
  rcases le_total (S+R) D with h|h
  · rw [min_eq_left (show R ≤ D-S by linarith), min_eq_left (show S ≤ D-R by linarith)]
    ring
  · rw [min_eq_right (show D-S ≤ R by linarith), min_eq_right (show D-R ≤ S by linarith)]
    ring

theorem early {D S T R a b c : ℝ} (st : S ≤ T) (ab : b ≤ a)
    (cb : c ≤ b) (hb : 0 ≤ b) :
    premium D S R a b c ≤ premium D T R a b c := by
  exact add_le_add (mul_le_mul_of_nonneg_left st (sub_nonneg.mpr ab))
    (mul_le_mul_of_nonneg_left (min_le_min_right (D-R) st)
      (sub_nonneg.mpr (max_le hb cb)))

theorem late {D S R T a b c : ℝ} (rt : R ≤ T) (cb : c ≤ b) (hb : 0 ≤ b) :
    premium D S T a b c ≤ premium D S R a b c := by
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (min_le_min_left S (sub_le_sub le_rfl rt)) (sub_nonneg.mpr (max_le hb cb)))

/-- q=1/2, p=16, e=6, l=8, so a=5, b=4, c=2. -/
theorem signs :
    premium 10 6 6 5 4 2 - premium 10 4 6 5 4 2 = 2 ∧
    premium 10 4 8 5 4 2 - premium 10 4 6 5 4 2 = -4 ∧
    premium 10 4 5 5 4 2 - premium 10 4 4 5 4 2 = 0 := by
  norm_num [premium]

/-- If even the blind plan prefers staging, backup capacity drops out. -/
theorem same_order {D S R a b c : ℝ} (s : 0 ≤ S) (sd : S ≤ D)
    (r : 0 ≤ R) (ab : b ≤ a) (bc : b ≤ c) (hb : 0 ≤ b) :
    ∃ v w, optimum D S R a b v ∧ optimum D S R c b w ∧ v-w = (a-c)*S := by
  exact ⟨_,_,first s sd r ab hb,first s sd r bc hb,by ring⟩

/-- Exact substitution threshold. A backup expansion must reach the
portion of demand already coverable by staging. -/
theorem strict_backup {D S R T a b c : ℝ} (rt : R < T) (cb : c ≤ b) (hb : 0 ≤ b) :
    premium D S T a b c < premium D S R a b c ↔ max 0 c < b ∧ D < S+T := by
  unfold premium
  have h := max_le hb cb
  rcases h.eq_or_lt with e|e
  · rw [e, sub_self, zero_mul, zero_mul]
    simp
  · have cancel : ∀ x y z : ℝ, x+y < x+z ↔ y < z := by
      intros
      constructor <;> intro hh <;> linarith
    rw [cancel, mul_lt_mul_iff_right₀ (sub_pos.mpr e)]
    grind

theorem strict_stage {D S T R a b c : ℝ} (st : S < T) (ab : b < a)
    (cb : c ≤ b) (hb : 0 ≤ b) :
    premium D S R a b c < premium D T R a b c := by
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left st (sub_pos.mpr ab))
    (mul_le_mul_of_nonneg_left (min_le_min_right (D-R) st.le)
      (sub_nonneg.mpr (max_le hb cb)))

end AgriLib.Stage
