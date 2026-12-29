-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.TailDuality
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Tail risk when only probability ceilings are known

A policy maps a report to an action. Nature sees the policy and chooses one
scenario law dominated by the supplied caps. Tail loss is evaluated ex ante.
The threshold in the Rockafellar–Uryasev formula is shared across reports.
We eliminate nature by extending a tail submass to a full probability law.
Then a single threshold sweep replaces enumeration of contingent policies.
-/

@[expose] public noncomputable section
namespace AgriLib.Risk

variable {S : Type*} [Fintype S] (c x : S → ℝ) (τ : ℝ)

/-- A normalized scenario law under upper probability bounds. -/
def CappedLaw (p : S → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∀ i, p i ≤ c i) ∧ ∑ i, p i = 1

/-- Optimized threshold objective. For a probability law this is upper tail mean. -/
def tailMean : ℝ := tailRiskAtThreshold c x τ (tailCut c x τ)

/-- Complete a tail charge by distributing unused probability in proportion
to unused capacity. At full mass, no completion is needed. -/
def completeTail (q : S → ℝ) (i : S) : ℝ :=
  q i + (1 - τ) / ((∑ j, c j) - τ) * (c i - q i)

theorem completeTail_spec (q : S → ℝ) (hu : τ ≤ 1) (hc : 1 ≤ ∑ i, c i)
    (hn : ∀ i, 0 ≤ q i) (hb : ∀ i, q i ≤ c i) (hm : ∑ i, q i = τ) :
    CappedLaw c (completeTail c τ q) ∧ ∀ i, q i ≤ completeTail c τ q i := by
  let r := (1 - τ) / ((∑ j, c j) - τ)
  have hd := sub_nonneg.mpr (hu.trans hc)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hu) hd
  have hl : r ≤ 1 := div_le_one_of_le₀ (by linarith) hd
  have hq (i : S) : q i ≤ completeTail c τ q i :=
    le_add_of_nonneg_right (mul_nonneg hr (sub_nonneg.mpr (hb i)))
  refine ⟨⟨fun i => (hn i).trans (hq i), ?_, ?_⟩, hq⟩
  · intro i
    have h := mul_le_of_le_one_left (sub_nonneg.mpr (hb i)) hl
    change q i + r * (c i - q i) ≤ c i
    linarith
  · unfold completeTail
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hm]
    rcases hd.eq_or_lt with e | e
    · rw [← e, mul_zero]
      linarith
    · rw [div_mul_cancel₀ _ e.ne', add_sub_cancel]

/-- The cap objective is attained by a normalized law. The cap cutoff
works against every law and the attaining law works against every cutoff. -/
theorem robust_tail (hn : ∀ i, 0 ≤ c i) (hc : 1 ≤ ∑ i, c i)
    (ht : 0 < τ) (hu : τ ≤ 1) :
    (∀ p, CappedLaw c p → tailMean p x τ ≤ tailMean c x τ) ∧
    ∃ p, CappedLaw c p ∧ tailMean p x τ = tailMean c x τ ∧
      ∀ t, tailMean c x τ ≤ tailRiskAtThreshold p x τ t := by
  have upper (p : S → ℝ) (hp : CappedLaw c p) : tailMean p x τ ≤ tailMean c x τ := by
    obtain ⟨_, _, _, _, hmin, _⟩ := tail_duality p x τ hp.1 ht (hu.trans_eq hp.2.2.symm)
    refine (hmin (tailCut c x τ)).trans ?_
    unfold tailMean tailRiskAtThreshold
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hp.2.1 i)
        (le_max_left _ _)) ht.le)
  refine ⟨upper, ?_⟩
  let q := tailFill c x τ (tailCut c x τ)
  obtain ⟨h0, h1, hm, he, _, _⟩ := tail_duality c x τ hn ht (hu.trans hc)
  obtain ⟨hp, hq⟩ := completeTail_spec c τ q hu hc h0 h1 hm
  have lower (t : ℝ) : tailMean c x τ ≤ tailRiskAtThreshold (completeTail c τ q) x τ t :=
    he.symm.trans_le (tail_certificate x t ht h0 hq hm).1
  exact ⟨_, hp, le_antisymm (upper _ hp) (lower _), lower⟩

variable {A R : Type*} [Fintype A] [Nonempty A] [Fintype R] [DecidableEq R]
  (L : S → A → ℝ) (report : S → R)

/-- Excess loss charged to one report cell under one action. -/
def cellExcess (t : ℝ) (r : R) (a : A) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => report i = r), c i * max 0 (L i a - t)

/-- Optimize actions separately at a *common* threshold. -/
def reportCurve (t : ℝ) : ℝ :=
  t + (∑ r, Finset.univ.inf' Finset.univ_nonempty (cellExcess c L report t r)) / τ

omit [Fintype A] [Nonempty A] in
private theorem split_cells (t : ℝ) (π : R → A) :
    tailRiskAtThreshold c (fun i => L i (π (report i))) τ t =
      t + (∑ r, cellExcess c L report t r (π r)) / τ := by
  unfold tailRiskAtThreshold
  rw [← Finset.sum_fiberwise Finset.univ report]
  congr 2
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro i hi
  simp only [(Finset.mem_filter.mp hi).2]

/-- At each threshold the cell formula is a sharp bound, even for empty cells. -/
theorem reportCurve_exact (t : ℝ) (ht : 0 < τ) :
    (∀ π : R → A, reportCurve c τ L report t ≤
      tailRiskAtThreshold c (fun i => L i (π (report i))) τ t) ∧
    ∃ π : R → A, reportCurve c τ L report t =
      tailRiskAtThreshold c (fun i => L i (π (report i))) τ t := by
  constructor
  · intro π
    rw [split_cells]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun r _ => Finset.inf'_le _ (Finset.mem_univ (π r))) ht.le)
  · have ex (r : R) := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (cellExcess c L report t r)
    choose π _ he using ex
    refine ⟨π, ?_⟩
    rw [split_cells]
    unfold reportCurve
    simp_rw [he]

variable [Nonempty S]

/-- Sweep only entries of the loss table. No enumeration of policies or laws. -/
def reportValue : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun z : S × A => reportCurve c τ L report (L z.1 z.2))

private theorem cut_observed (hc : τ ≤ ∑ i, c i) :
    ∃ i, x i = tailCut c x τ := by
  obtain ⟨i, _, h⟩ := Finset.univ.exists_min_image x Finset.univ_nonempty
  let d := (Finset.univ.image x).filter fun t => τ ≤ massAtLeast c x t
  have ne : d.Nonempty := by
    refine ⟨x i, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩⟩
    have all : ∀ j, x i ≤ x j := fun j => h j (Finset.mem_univ j)
    simpa [massAtLeast, all] using hc
  have e : tailCut c x τ = d.max' ne := dite_eq_left ne
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (d.max'_mem ne)).1
  exact ⟨j, hj.trans e.symm⟩

/-- The robust decision value is attainable. For every competing policy
there is a possibly different law witnessing the lower bound. -/
theorem report_minimax (hn : ∀ i, 0 ≤ c i) (hc : 1 ≤ ∑ i, c i)
    (ht : 0 < τ) (hu : τ ≤ 1) :
    (∃ π : R → A, ∀ p, CappedLaw c p →
      tailMean p (fun i => L i (π (report i))) τ ≤ reportValue c τ L report) ∧
    (∀ π : R → A, ∃ p, CappedLaw c p ∧
      reportValue c τ L report ≤ tailMean p (fun i => L i (π (report i))) τ) := by
  constructor
  · obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun z : S × A => reportCurve c τ L report (L z.1 z.2))
    obtain ⟨π, he⟩ := (reportCurve_exact c τ L report (L z.1 z.2) ht).2
    refine ⟨π, fun p hp => ?_⟩
    let y := fun i => L i (π (report i))
    have h := (robust_tail c y τ hn hc ht hu).1 p hp
    obtain ⟨_, _, _, _, hmin, _⟩ := tail_duality c y τ hn ht (hu.trans hc)
    exact (h.trans (hmin _)).trans_eq (hz.trans he).symm
  · intro π
    let y := fun i => L i (π (report i))
    obtain ⟨p, hp, he, _⟩ := (robust_tail c y τ hn hc ht hu).2
    obtain ⟨i, hi⟩ := cut_observed c y τ (hu.trans hc)
    refine ⟨p, hp, le_trans ?_ he.ge⟩
    have h : reportValue c τ L report ≤ reportCurve c τ L report (y i) :=
      Finset.inf'_le (fun z : S × A => reportCurve c τ L report (L z.1 z.2))
        (Finset.mem_univ (i, π (report i)))
    rw [hi] at h
    exact h.trans ((reportCurve_exact c τ L report _ ht).1 π)

/-- Exact price of refining a report. The first term values changing actions
at the old threshold. The second values reoptimizing the shared threshold.
A fixed fee is affordable iff a fine policy beats the coarse guarantee
after paying it, against every admissible law. -/
theorem information_value {B : Type*} [Fintype B] [DecidableEq B]
    (fine : S → B) (forget : B → R) (href : ∀ i, report i = forget (fine i))
    (hn : ∀ i, 0 ≤ c i) (hc : 1 ≤ ∑ i, c i) (ht : 0 < τ) (hu : τ ≤ 1) :
    let old := reportValue c τ L report
    let new := reportValue c τ L fine
    (∃ t, reportCurve c τ L report t = old ∧
      new ≤ reportCurve c τ L fine t ∧ reportCurve c τ L fine t ≤ old ∧
      old - new = (old - reportCurve c τ L fine t) + (reportCurve c τ L fine t - new)) ∧
    ∀ fee : ℝ, fee ≤ old - new ↔ ∃ π : B → A, ∀ p, CappedLaw c p →
      fee + tailMean p (fun i => L i (π (fine i))) τ ≤ old := by
  intro old new
  obtain ⟨⟨opt, hopt⟩, lower⟩ := report_minimax c τ L fine hn hc ht hu
  constructor
  · obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun z : S × A => reportCurve c τ L report (L z.1 z.2))
    let t := L z.1 z.2
    have hnew : new ≤ reportCurve c τ L fine t :=
      Finset.inf'_le (fun y : S × A => reportCurve c τ L fine (L y.1 y.2))
        (Finset.mem_univ z)
    obtain ⟨π, he⟩ := (reportCurve_exact c τ L report t ht).2
    have h := (reportCurve_exact c τ L fine t ht).1 (fun b => π (forget b))
    simp_rw [href] at he
    exact ⟨t, hz.symm, hnew, h.trans_eq (hz.trans he).symm, by linarith⟩
  · intro fee
    constructor
    · intro h
      refine ⟨opt, fun p hp => ?_⟩
      exact (add_le_add le_rfl (hopt p hp)).trans (le_sub_iff_add_le.mp h)
    · rintro ⟨π, h⟩
      obtain ⟨p, hp, hl⟩ := lower π
      exact le_sub_iff_add_le.mpr ((add_le_add le_rfl hl).trans (h p hp))

end AgriLib.Risk
