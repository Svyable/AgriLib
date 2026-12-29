-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.ReportSpread
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Minimum alphabet for uniformly accurate downside reports

Starting at the smallest remaining yield, cover a closed interval of width d.
Its left endpoints witness the lower bound for arbitrary rival partitions.
-/

public section
namespace AgriLib.Risk
open Finset
variable {S B : Type*} (x : S → ℝ) {d : ℝ}

/-- A packing in the line and a matching one-sided cover, including ties. -/
theorem packing_cover (hd : 0 ≤ d) (s : Finset S) :
    ∃ a : Finset S, a ⊆ s ∧
      (∀ i ∈ a, ∀ j ∈ a, x i ≤ x j + d → x j ≤ x i + d → i = j) ∧
      ∀ j ∈ s, ∃ i ∈ a, x i ≤ x j ∧ x j ≤ x i + d := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain he | hn := s.eq_empty_or_nonempty
    · subst s
      exact ⟨∅, by simp⟩
    obtain ⟨l, hl, hmin⟩ := s.exists_min_image x hn
    let t := s.filter fun j => x l + d < x j
    have hsub : t ⊂ s := by
      refine ⟨filter_subset _ _, fun h => ?_⟩
      exact (mem_filter.mp (h hl)).2.not_ge (le_add_of_nonneg_right hd)
    obtain ⟨a, ha, sep, cov⟩ := ih t hsub
    have far : ∀ j ∈ a, x l + d < x j := fun j hj => (mem_filter.mp (ha hj)).2
    refine ⟨insert l a, insert_subset hl (ha.trans hsub.1), ?_, ?_⟩
    · intro i hi j hj h k
      rcases mem_insert.mp hi with hi | hai
      · subst i
        rcases mem_insert.mp hj with hj | haj
        · exact hj.symm
        · exact ((far _ haj).not_ge k).elim
      rcases mem_insert.mp hj with hj | haj
      · subst j
        exact ((far _ hai).not_ge h).elim
      exact sep _ hai _ haj h k
    · intro j hj
      rcases le_or_gt (x j) (x l + d) with h | h
      · exact ⟨l, mem_insert_self .., hmin j hj, h⟩
      obtain ⟨i, hi, h⟩ := cov j (mem_filter.mpr ⟨hj, h⟩)
      exact ⟨i, mem_insert_of_mem hi, h⟩

variable [Fintype S] [DecidableEq S]

/-- The same witnesses determine both the minimum number of used labels
and a largest set whose distinct values are farther apart than d. -/
theorem minimum_report (hd : 0 ≤ d) :
    ∃ (a : Finset S) (q : S → S),
      (univ.image q).card = a.card ∧
      (∀ i j, q i = q j → x j - x i ≤ d) ∧
      (∀ i ∈ a, ∀ j ∈ a, x i ≤ x j + d → x j ≤ x i + d → i = j) := by
  obtain ⟨a, -, sep, cov⟩ := packing_cover x hd univ
  choose q hq h using fun j => cov j (mem_univ j)
  have right : ∀ i ∈ a, q i = i := fun i hi =>
    sep _ (hq i) _ hi ((h i).1.trans (le_add_of_nonneg_right hd)) (h i).2
  have eq : univ.image q = a := by
    apply Subset.antisymm
    · exact image_subset_iff.mpr fun i _ => hq i
    · exact fun i hi => mem_image.mpr ⟨i, mem_univ i, right i hi⟩
  refine ⟨a, q, congrArg Finset.card eq, ?_, sep⟩
  intro i j e
  have hj := (h j).2
  rw [← e] at hj
  linarith [(h i).1]

omit [DecidableEq S] in
/-- Every packing obstructs all reports with fewer labels, including
noncontiguous partitions and reports with unused labels. -/
theorem packing_lower [DecidableEq B] (a : Finset S)
    (sep : ∀ i ∈ a, ∀ j ∈ a, x i ≤ x j + d → x j ≤ x i + d → i = j)
    (r : S → B) (hr : ∀ i j, r i = r j → x j - x i ≤ d) :
    a.card ≤ (univ.image r).card := by
  refine card_le_card_of_injOn r (fun i _ => mem_image_of_mem r (mem_univ i)) ?_
  intro i hi j hj e
  exact sep i hi j hj (by linarith [hr j i e.symm]) (by linarith [hr i j e])

/-- Optimal report for every target and every nonnegative scenario weighting.
The competing alphabet may have any finite size. -/
theorem minimum_downside_report [Fintype B] [DecidableEq B] (hd : 0 ≤ d) :
    ∃ q : S → S,
      (∀ w : S → ℝ, (∀ i, 0 ≤ w i) → ∀ t,
        4 * (downsideExposure w x t - pooledDownside w x t q) ≤ d * ∑ i, w i) ∧
      ∀ r : S → B, (∀ w : S → ℝ, (∀ i, 0 ≤ w i) → ∀ t,
        4 * (downsideExposure w x t - pooledDownside w x t r) ≤ d * ∑ i, w i) →
        (univ.image q).card ≤ (univ.image r).card := by
  obtain ⟨a, q, eq, hq, sep⟩ := minimum_report x hd
  refine ⟨q, (report_spread_iff x q d).mpr hq, fun r hr => ?_⟩
  rw [eq]
  exact packing_lower x a sep r ((report_spread_iff x r d).mp hr)

end AgriLib.Risk
