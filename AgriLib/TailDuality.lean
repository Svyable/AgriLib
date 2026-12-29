-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.TailCertificate
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Attainment for finite tail risk

The finite Rockafellar–Uryasev quantile construction. Use the largest observed
loss whose inclusive upper tail covers the budget. Fill the residual in proportion
to the weights at that loss. No ordering or decidable equality on scenarios is needed.
-/

@[expose] public noncomputable section
namespace AgriLib.Risk

variable {S : Type*} [Fintype S] (w loss : S → ℝ) (τ : ℝ)

/-- Mass strictly above a loss. -/
def massAbove (t : ℝ) : ℝ := ∑ i, if t < loss i then w i else 0

/-- Mass at or above a loss. -/
def massAtLeast (t : ℝ) : ℝ := ∑ i, if t ≤ loss i then w i else 0

/-- The upper weighted quantile, defaulting to zero for an empty candidate set. -/
def tailCut : ℝ :=
  let c := (Finset.univ.image loss).filter fun t => τ ≤ massAtLeast w loss t
  if h : c.Nonempty then c.max' h else 0

/-- The highest qualifying loss has a strictly positive mass of ties, even
when some individual scenarios weigh zero. -/
theorem tailCut_bounds (ht : 0 < τ) (hc : τ ≤ ∑ i, w i) :
    massAbove w loss (tailCut w loss τ) < τ ∧
      τ ≤ massAtLeast w loss (tailCut w loss τ) := by
  let c := (Finset.univ.image loss).filter fun t => τ ≤ massAtLeast w loss t
  have ne : (Finset.univ : Finset S).Nonempty := by
    by_contra e
    rw [Finset.not_nonempty_iff_eq_empty.mp e, Finset.sum_empty] at hc
    exact ht.not_ge hc
  obtain ⟨i, hi, hl⟩ := Finset.univ.exists_min_image loss ne
  have cn : c.Nonempty := by
    refine ⟨loss i, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem loss hi, ?_⟩⟩
    have all : ∀ j, loss i ≤ loss j := fun j => hl j (Finset.mem_univ j)
    simpa [massAtLeast, all] using hc
  have eq : tailCut w loss τ = c.max' cn := dite_eq_left cn
  rw [eq]
  let t := c.max' cn
  refine ⟨?_, (Finset.mem_filter.mp (c.max'_mem cn)).2⟩
  change massAbove w loss t < τ
  by_contra! h
  let s := Finset.univ.filter fun j => t < loss j
  have sn : s.Nonempty := by
    by_contra e
    have z : massAbove w loss t = 0 := by
      rw [massAbove, ← Finset.sum_filter]
      change ∑ j ∈ s, w j = 0
      rw [Finset.not_nonempty_iff_eq_empty.mp e, Finset.sum_empty]
    exact ht.not_ge (h.trans_eq z)
  obtain ⟨j, hj, hmin⟩ := s.exists_min_image loss sn
  have hjt := (Finset.mem_filter.mp hj).2
  have same : massAbove w loss t = massAtLeast w loss (loss j) := by
    apply Finset.sum_congr rfl
    intro k hk
    have iff' : t < loss k ↔ loss j ≤ loss k :=
      ⟨fun e => hmin k (Finset.mem_filter.mpr ⟨hk, e⟩), fun e => hjt.trans_le e⟩
    simp only [iff']
  exact hjt.not_ge (c.le_max' _ (Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem loss (Finset.mem_univ j), h.trans_eq same⟩))

/-- Charge all strictly higher losses and a common fraction of every tied weight. -/
def tailFill (t : ℝ) (i : S) : ℝ :=
  if t < loss i then w i else if t = loss i then
    (τ - massAbove w loss t) / (massAtLeast w loss t - massAbove w loss t) * w i
  else 0

/-- At any quantile the formula works, including a gap in the support
where both masses equal τ and the tied mass is zero. -/
theorem tailFill_spec (t : ℝ) (hw : ∀ i, 0 ≤ w i)
    (ha : massAbove w loss t ≤ τ) (hb : τ ≤ massAtLeast w loss t) :
    (∀ i, 0 ≤ tailFill w loss τ t i) ∧ (∀ i, tailFill w loss τ t i ≤ w i) ∧
    (∑ i, tailFill w loss τ t i) = τ ∧
    ∀ i, (t < loss i → tailFill w loss τ t i = w i) ∧
      (loss i < t → tailFill w loss τ t i = 0) := by
  let a := massAbove w loss t
  let b := massAtLeast w loss t
  let r := (τ - a) / (b - a)
  have hn : 0 ≤ b - a := sub_nonneg.mpr (ha.trans hb)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr ha) hn
  have hu : r ≤ 1 := div_le_one_of_le₀ (by
    change τ - a ≤ b - a
    change τ ≤ b at hb
    linarith) hn
  have budget : r * (b - a) = τ - a := by
    rcases hn.eq_or_lt with e | e
    · change a ≤ τ at ha
      change τ ≤ b at hb
      rw [← e, mul_zero]
      linarith
    · exact div_mul_cancel₀ _ e.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    unfold tailFill
    split
    · exact hw i
    split
    · exact mul_nonneg hr (hw i)
    · exact le_rfl
  · intro i
    unfold tailFill
    split
    · exact le_rfl
    split
    · exact mul_le_of_le_one_left (hw i) hu
    · exact hw i
  · calc
      _ = ∑ i, ((if t < loss i then w i else 0) +
          r * ((if t ≤ loss i then w i else 0) - (if t < loss i then w i else 0))) := by
        apply Finset.sum_congr rfl
        intro i _
        rcases lt_trichotomy t (loss i) with h | h | h
        · simp [tailFill, h, h.le]
        · simp [tailFill, h, r, a, b]
        · simp [tailFill, h.not_gt, h.ne', h.not_ge]
      _ = a + r * (b - a) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
        rfl
      _ = τ := by rw [budget, add_sub_cancel]
  · intro i
    constructor
    · intro h
      simp [tailFill, h]
    · intro h
      simp [tailFill, h.not_gt, h.ne']

/-- Finite tail duality with both optimizers given by formulas. The upper bound
on τ uses total available mass, so normalization is optional. -/
theorem tail_duality (hw : ∀ i, 0 ≤ w i) (ht : 0 < τ) (hc : τ ≤ ∑ i, w i) :
    let t := tailCut w loss τ
    let q := tailFill w loss τ t
    (∀ i, 0 ≤ q i) ∧ (∀ i, q i ≤ w i) ∧ (∑ i, q i) = τ ∧
    meanReturn q loss / τ = tailRiskAtThreshold w loss τ t ∧
    (∀ u, tailRiskAtThreshold w loss τ t ≤ tailRiskAtThreshold w loss τ u) ∧
    ∀ p : S → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ w i) → (∑ i, p i) = τ →
      meanReturn p loss / τ ≤ meanReturn q loss / τ := by
  intro t q
  obtain ⟨ha, hb⟩ := tailCut_bounds w loss τ ht hc
  obtain ⟨hn, hu, hm, hs⟩ := tailFill_spec w loss τ t hw ha.le hb
  have eq := (tail_certificate loss t ht hn hu hm).2.mpr hs
  exact ⟨hn, hu, hm, eq, fun u => eq.symm.trans_le (tail_certificate loss u ht hn hu hm).1,
    fun p hp hl he => (tail_certificate loss t ht hp hl he).1.trans_eq eq.symm⟩

/-- All minimizing thresholds, including intervals between observed losses. -/
theorem tail_min_iff_mass (t : ℝ) (hw : ∀ i, 0 ≤ w i) (ht : 0 < τ)
    (hc : τ ≤ ∑ i, w i) :
    (∀ u, tailRiskAtThreshold w loss τ t ≤ tailRiskAtThreshold w loss τ u) ↔
      massAbove w loss t ≤ τ ∧ τ ≤ massAtLeast w loss t := by
  constructor
  · intro h
    let u := tailCut w loss τ
    obtain ⟨ha, hb⟩ := tailCut_bounds w loss τ ht hc
    obtain ⟨hn, hu, hm, hs⟩ := tailFill_spec w loss τ u hw ha.le hb
    have sat := (tail_min_iff loss t u ht hn hu hm hs).mp h
    constructor
    · refine le_trans ?_ hm.le
      apply Finset.sum_le_sum
      intro i _
      split
      · exact ((sat i).1 ‹_›).ge
      · exact hn i
    · refine le_trans hm.ge ?_
      apply Finset.sum_le_sum
      intro i _
      split
      · exact hu i
      · exact ((sat i).2 (lt_of_not_ge ‹_›)).le
  · rintro ⟨ha, hb⟩
    obtain ⟨hn, hu, hm, hs⟩ := tailFill_spec w loss τ t hw ha hb
    exact (tail_min_iff loss t t ht hn hu hm hs).mpr hs

end AgriLib.Risk
