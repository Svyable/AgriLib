-- SPDX-License-Identifier: 0BSD
module
public import AgriLib.ReportDual
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod

/-! # A mean budget with a hard limit on each purchase -/
@[expose] public noncomputable section
namespace AgriLib.Risk
open Finset
variable {P : Type*} (f g : P → ℝ) (K L : ℝ)

def blend (h : P → ℝ) (a b : P) (q : ℝ) := (1-q) * h a + q * h b

/-- Credit is measured above the mean budget. Unused endpoints can be duplicated. -/
def finances (W : ℝ) (a b : P) : Prop :=
  f a ≤ K + L ∧ f b ≤ K + L ∧
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ blend f a b q ≤ K ∧ W ≤ blend g a b q

/-- A supporting line and an attaining purchase. -/
def clears (V : ℝ) : Prop :=
  (∃ a b, finances f g K L V a b) ∧
  ∃ p : ℝ, 0 ≤ p ∧ ∀ a, f a ≤ K + L → g a ≤ p * f a + (V - p * K)

/-- Maximize over cheap plans and chords crossing the budget. The largest
required slope on the expensive side also works on the cheap side. -/
theorem clears_exists [Fintype P] (hL : 0 ≤ L) (seed : ∃ a, f a ≤ K) :
    ∃ V, clears f g K L V := by
  classical
  let lo := univ.filter fun a => f a ≤ K
  let hi := univ.filter fun a => K < f a ∧ f a ≤ K + L
  have low (a) : a ∈ lo ↔ f a ≤ K := by simp [lo]
  have high (a) : a ∈ hi ↔ K < f a ∧ f a ≤ K + L := by simp [hi]
  obtain ⟨s,hs⟩ := seed
  have ne : lo.Nonempty := ⟨s,(low s).2 hs⟩
  obtain ⟨u,hu,hard⟩ := exists_max_image lo g ne
  have fit := (low u).1 hu
  have cap : f u ≤ K + L := by linarith
  have one : finances f g K L (g u) u u :=
    ⟨cap,cap,0,le_rfl,zero_le_one,by simpa [blend] using fit,by simp [blend]⟩
  by_cases he : hi.Nonempty
  · let chord := fun z : P × P =>
      ((f z.2 - K) * g z.1 + (K - f z.1) * g z.2) / (f z.2 - f z.1)
    obtain ⟨⟨a,b⟩,hab,best⟩ := exists_max_image (lo ×ˢ hi) chord (ne.product he)
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have fa : f a ≤ K := (low a).1 ha
    obtain ⟨fb,cb⟩ := (high b).1 hb
    let V := max (g u) (chord (a,b))
    have H : g u ≤ V := le_max_left _ _
    refine ⟨V,?_,?_⟩
    · by_cases h : chord (a,b) ≤ g u
      · exact ⟨u,u,by simpa only [V,max_eq_left h] using one⟩
      let q := (K - f a) / (f b - f a)
      have pos : 0 < f b - f a := by linarith
      have e : q * (f b - f a) = K - f a := div_mul_cancel₀ _ pos.ne'
      refine ⟨a,b,by linarith,cb,q,div_nonneg (by linarith) pos.le,
        (div_le_iff₀ pos).2 (by linarith),?_,?_⟩
      · unfold blend
        linarith
      · rw [show V = chord (a,b) from max_eq_right (le_of_not_ge h)]
        change ((f b - K) * g a + (K - f a) * g b) / (f b - f a) ≤ _
        apply (div_le_iff₀ pos).2
        unfold blend
        linarith only [congrArg (fun x => x * g a) e, congrArg (fun x => x * g b) e]
    · let slope := fun i => (g i - V) / (f i - K)
      obtain ⟨j,hj,top⟩ := exists_max_image hi slope he
      have fj := ((high j).1 hj).1
      let p := max 0 (slope j)
      refine ⟨p,le_max_left _ _,fun i ci => ?_⟩
      by_cases fi : f i ≤ K
      · have gi := (hard i ((low i).2 fi)).trans H
        by_cases sign : slope j ≤ 0
        · rw [show p = 0 from max_eq_left sign]
          linarith
        have eq : p * (f j - K) = g j - V := by
          rw [show p = slope j from max_eq_right (le_of_not_ge sign)]
          exact div_mul_cancel₀ _ (by linarith)
        have bound : chord (i,j) ≤ V :=
          (best (i,j) (mem_product.mpr ⟨(low i).2 fi,hj⟩)).trans (le_max_right _ _)
        have cross := (div_le_iff₀ (show 0 < f j - f i by linarith)).1 bound
        apply le_of_mul_le_mul_right _ (show 0 < f j - K by linarith)
        linarith only [cross,congrArg (fun x => x * (K - f i)) eq]
      · have lt := lt_of_not_ge fi
        have bound : slope i ≤ p :=
          (top i ((high i).2 ⟨lt,ci⟩)).trans (le_max_right _ _)
        have h := (div_le_iff₀ (show 0 < f i - K by linarith)).1 bound
        linarith
  · refine ⟨g u,⟨u,u,one⟩,0,le_rfl,fun i ci => ?_⟩
    have fi : f i ≤ K := le_of_not_gt fun h => he ⟨i,(high i).2 ⟨h,ci⟩⟩
    simpa using hard i ((low i).2 fi)

theorem clears_iff {V W : ℝ} (h : clears f g K L V) :
    W ≤ V ↔ ∃ a b, finances f g K L W a b := by
  constructor
  · intro le
    obtain ⟨a,b,ca,cb,q,hq,h1,cost,val⟩ := h.1
    exact ⟨a,b,ca,cb,q,hq,h1,cost,le.trans val⟩
  · rintro ⟨a,b,ca,cb,q,hq,h1,cost,val⟩
    obtain ⟨p,hp,bound⟩ := h.2
    unfold blend at cost val
    linarith only [val,mul_le_mul_of_nonneg_left cost hp,
      mul_le_mul_of_nonneg_left (bound a ca) (sub_nonneg.mpr h1),
      mul_le_mul_of_nonneg_left (bound b cb) hq]

/-- All improvements occur at actual plan fees. This gives the *least*
credit line financing any attainable target, including the optimum. -/
theorem least_credit [Fintype P] {V W : ℝ} (h : clears f g K L V) (hw : W ≤ V) :
    ∃ R : ℝ, 0 ≤ R ∧ (R = 0 ∨ ∃ a, R = f a - K) ∧
      ∀ M U : ℝ, 0 ≤ M → clears f g K M U → (W ≤ U ↔ R ≤ M) := by
  classical
  let peak := fun z : P × P => max 0 (max (f z.1) (f z.2) - K)
  let pairs := univ.filter fun z : P × P =>
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧ blend f z.1 z.2 q ≤ K ∧ W ≤ blend g z.1 z.2 q
  obtain ⟨a,b,_,_,hab⟩ := (clears_iff f g K L h).1 hw
  have ne : pairs.Nonempty := ⟨(a,b),mem_filter.mpr ⟨mem_univ _,hab⟩⟩
  obtain ⟨⟨i,j⟩,hij,least⟩ := exists_min_image pairs peak ne
  refine ⟨peak (i,j),le_max_left _ _,?_,fun M U hm hu => ?_⟩
  · change max 0 (max (f i) (f j) - K) = 0 ∨ _
    rcases le_total (max (f i) (f j) - K) 0 with hl | hr
    · exact Or.inl (max_eq_left hl)
    right
    rcases le_total (f i) (f j) with h' | h'
    · exact ⟨j,(max_eq_right hr).trans (by rw [max_eq_right h'])⟩
    · exact ⟨i,(max_eq_right hr).trans (by rw [max_eq_left h'])⟩
  rw [clears_iff f g K M hu]
  constructor
  · rintro ⟨x,y,hx,hy,hxy⟩
    apply (least (x,y) (mem_filter.mpr ⟨mem_univ _,hxy⟩)).trans
    exact max_le hm (sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith)))
  · intro le
    have bound : max (f i) (f j) ≤ M + K :=
      sub_le_iff_le_add.mp ((le_max_right _ _).trans le)
    rw [add_comm] at bound
    exact ⟨i,j,(max_le_iff.mp bound).1,(max_le_iff.mp bound).2,(mem_filter.mp hij).2⟩

/-- Extra recovered tonnes are the break-even fixed charge in the same units. -/
theorem liquidity_value {M V U : ℝ} (le : L ≤ M)
    (h : clears f g K L V) (k : clears f g K M U) :
    V ≤ U ∧ ∀ fee : ℝ, V ≤ U - fee ↔ fee ≤ U - V := by
  obtain ⟨a,b,ca,cb,mix⟩ := h.1
  exact ⟨(clears_iff f g K M k).2 ⟨a,b,by linarith,by linarith,mix⟩,
    fun _ => by constructor <;> intro <;> linarith⟩

end AgriLib.Risk
