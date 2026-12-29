-- SPDX-License-Identifier: 0BSD
module
public import AgriLib.ReportCredit
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! # Choosing a line before drawing a reporting plan -/
@[expose] public noncomputable section
namespace AgriLib.Risk
open Finset
variable {P : Type*} (f g : P → ℝ) (K J : ℝ)

/-- Interest on drawn funds plus a fixed loss on strict repayment shortfall.
Principal is already counted in purchase spending, not a second loss. -/
def drawCharge (K i D cash spend : ℝ) : ℝ :=
  let b := max 0 (spend - K)
  i * b + if cash < (1+i) * b then D else 0

/-- Gross value here is already net of plan-dependent charges.
Only the commitment tariff is subtracted outside the lottery. -/
def bestLine (tariff : ℝ → ℝ) (L V : ℝ) : Prop :=
  0 ≤ L ∧ L ≤ J ∧ clears f g K L V ∧
  ∀ M W, 0 ≤ M → M ≤ J → clears f g K M W → W - tariff M ≤ V - tariff L

/-- Every comparison reduces to a line of zero or a plan's actual excess.
No continuity of the commitment schedule is needed. -/
theorem bestLine_iff [Fintype P] (seed : ∃ a, f a ≤ K)
    {tariff : ℝ → ℝ} (mono : Monotone tariff) {L V : ℝ}
    (hl : 0 ≤ L) (cap : L ≤ J) (cl : clears f g K L V) :
    bestLine f g K J tariff L V ↔
    ∀ M W, 0 ≤ M → M ≤ J → (M = 0 ∨ ∃ a, M = f a - K) →
      clears f g K M W → W - tariff M ≤ V - tariff L := by
  refine ⟨fun h M W hm hj _ => h.2.2.2 M W hm hj,fun check => ⟨hl,cap,cl,?_⟩⟩
  intro M W hm hj cw
  obtain ⟨R,hr,point,least⟩ := least_credit f g K M cw le_rfl
  obtain ⟨U,cu⟩ := clears_exists f g K R hr seed
  have rm := (least M W hm cw).mp le_rfl
  exact (sub_le_sub ((least R U hr cu).mpr le_rfl) (mono rm)).trans
    (check R U hr (rm.trans hj) point cu)

/-- Joint optimum over all real lines up to the lender's ceiling.
A maximizer exists even for a discontinuous nondecreasing tariff. -/
theorem bestLine_exists [Fintype P] (seed : ∃ a, f a ≤ K) (hj : 0 ≤ J)
    (tariff : ℝ → ℝ) (mono : Monotone tariff) :
    ∃ L V, (L = 0 ∨ ∃ a, L = f a - K) ∧ bestLine f g K J tariff L V := by
  classical
  let C := (insert 0 (univ.image fun a => f a - K)).filter fun u => 0 ≤ u ∧ u ≤ J
  have zero : (0 : ℝ) ∈ C := mem_filter.mpr ⟨mem_insert_self _ _,le_rfl,hj⟩
  have ex : ∀ u : ℝ, ∃ w, clears f g K (max 0 u) w :=
    fun u => clears_exists f g K (max 0 u) (le_max_left _ u) seed
  choose value hv using ex
  have cv (u : ℝ) (h : 0 ≤ u) : clears f g K u (value u) := by
    simpa only [max_eq_right h] using hv u
  obtain ⟨L,hL,top⟩ := exists_max_image C (fun u => value u - tariff u) ⟨0,zero⟩
  obtain ⟨mem,hl,cap⟩ := mem_filter.mp hL
  refine ⟨L,value L,?_,(bestLine_iff f g K J seed mono hl cap (cv L hl)).mpr ?_⟩
  · rcases mem_insert.mp mem with eq | img
    · exact Or.inl eq
    obtain ⟨a,_,e⟩ := mem_image.mp img
    exact Or.inr ⟨a,e.symm⟩
  intro M W hm hj' point cw
  have member : M ∈ C := by
    refine mem_filter.mpr ⟨?_,hm,hj'⟩
    rcases point with rfl | ⟨a,rfl⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ a))
  have le := (clears_iff f g K M (cv M hm)).mpr cw.1
  exact (sub_le_sub le (le_refl (tariff M))).trans (top M member)

/-- With a positive linear rate, any optimal line is the smallest one
that can finance its value. -/
theorem bestLine_tight [Fintype P] (seed : ∃ a, f a ≤ K)
    {r L V : ℝ} (hr : 0 < r) (h : bestLine f g K J (fun u => r*u) L V) :
    L = 0 ∨ ∃ a, L = f a - K := by
  obtain ⟨R,hR,point,least⟩ := least_credit f g K L h.2.2.1 le_rfl
  have rl := (least L V h.1 h.2.2.1).mp le_rfl
  obtain ⟨U,cu⟩ := clears_exists f g K R hR seed
  have le := (least R U hR cu).mpr le_rfl
  have opt := h.2.2.2 R U hR (rl.trans h.2.1) cu
  have eq : L = R := le_antisymm (le_of_mul_le_mul_left (by linarith) hr) rl
  exact eq.symm ▸ point

/-- Even across ties, raising the unit commitment price cannot increase
the chosen line. -/
theorem line_antitone {r s L M V W : ℝ} (lt : r < s)
    (h : bestLine f g K J (fun u => r*u) L V)
    (k : bestLine f g K J (fun u => s*u) M W) : M ≤ L := by
  have a := h.2.2.2 M W k.1 k.2.1 k.2.2.1
  have b := k.2.2.2 L V h.1 h.2.1 h.2.2.1
  apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
  linarith

end AgriLib.Risk
