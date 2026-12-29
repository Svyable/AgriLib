-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.AdaptiveStop
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-! A strict gain from adaptive timing, and a reversal under local reoptimization. -/
@[expose] public noncomputable section
namespace AgriLibTest.AdaptiveStop
open AgriLib.Risk AgriLib.Risk.StopTree

abbrev State := Bool × Bool
def cap (s : State) : ℝ := if s.1 then 1/4 else 1/2
def first (s : State) := s.1
def second (s : State) := s.2
def fixed (d : ℝ) : StopTree State := stop (fun _ => d)
def later : StopTree State := observe second (fixed 10) (fixed 0)
def safeLater : StopTree State := observe second (fixed 2) (fixed 2)

/-- After the first bit, decide separately whether to incur further delay. -/
def adaptive : StopTree State :=
  observe first (choose (fixed 6) later) (choose (fixed 0) safeLater)

def profile (a b d : ℝ) (s : State) : ℝ :=
  if s.1 then (if s.2 then a else b) else d

private theorem hn (s : State) : 0 ≤ cap s := by
  unfold cap
  split <;> norm_num

private theorem hc : 1 ≤ ∑ i, cap i := by
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, cap]

private theorem evaluate (x : State → ℝ) (t : ℝ)
    (ha : massAbove cap x t ≤ 1/2) (hb : 1/2 ≤ massAtLeast cap x t) :
    tailMean cap x (1/2) = tailRiskAtThreshold cap x (1/2) t := by
  have h := (tail_min_iff_mass cap x (1/2) t hn (by norm_num)
    (le_trans (by norm_num : (1:ℝ)/2 ≤ 1) hc)).mpr ⟨ha, hb⟩
  obtain ⟨_, _, _, _, hm, _⟩ := tail_duality cap x (1/2) hn (by norm_num)
    (le_trans (by norm_num : (1:ℝ)/2 ≤ 1) hc)
  exact le_antisymm (hm t) (h _)

private theorem scores :
    tailMean cap (profile 6 6 0) (1/2) = 6 ∧
    tailMean cap (profile 6 6 2) (1/2) = 6 ∧
    tailMean cap (profile 10 0 0) (1/2) = 5 ∧
    tailMean cap (profile 10 0 2) (1/2) = 6 := by
  refine ⟨(evaluate _ 6 ?_ ?_).trans ?_, (evaluate _ 6 ?_ ?_).trans ?_,
    (evaluate _ 0 ?_ ?_).trans ?_, (evaluate _ 2 ?_ ?_).trans ?_⟩ <;>
    norm_num [massAbove, massAtLeast, tailRiskAtThreshold, Fintype.sum_prod_type,
      Fintype.sum_bool, cap, profile]

private theorem later_iff (x : State → ℝ) :
    later.Allows x ↔ x = fun i => if second i then 10 else 0 := by
  simp [later, fixed, Allows]

private theorem safe_iff (x : State → ℝ) :
    safeLater.Allows x ↔ x = fun _ => 2 := by
  simp [safeLater, fixed, Allows]

/-- A uniform rule to stop after the first signal or to always buy the
second costs six either way. Waiting only after true costs five. -/
theorem adaptive_gap :
    tailMean cap (profile 6 6 0) (1/2) = 6 ∧
    tailMean cap (profile 10 0 2) (1/2) = 6 ∧ adaptive.value cap (1/2) = 5 := by
  obtain ⟨h00, h01, h10, h11⟩ := scores
  refine ⟨h00, h11, le_antisymm ?_ ?_⟩
  · apply le_trans _ h10.le
    apply value_le _ _ _ (by norm_num)
    rw [adaptive, Allows]
    refine ⟨(fun i => if second i then 10 else 0), (fun _ => 0), ?_, ?_, rfl⟩
    · rw [Allows]
      exact Or.inr ((later_iff _).mpr rfl)
    · rw [Allows]
      exact Or.inl (by rw [fixed, Allows])
  · obtain ⟨_, _, x, hx, _, _, ex⟩ := adaptive.attain cap (1/2) hn (by norm_num)
      (le_trans (by norm_num : (1:ℝ)/2 ≤ 1) hc)
    rw [← ex]
    rw [adaptive, Allows] at hx
    obtain ⟨u, v, hu, hv, rfl⟩ := hx
    rw [Allows, later_iff, fixed, Allows] at hu
    rw [Allows, safe_iff, fixed, Allows] at hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact le_trans (by norm_num : (5:ℝ) ≤ 6) h00.ge
    · exact le_trans (by norm_num : (5:ℝ) ≤ 6) h01.ge
    · exact h10.ge
    · exact le_trans (by norm_num : (5:ℝ) ≤ 6) h11.ge

/-- Under the uniform conditional law after true, restarting the 50% tail
criterion would reject the very continuation used by the ex ante optimum. -/
theorem reversal :
    tailMean (fun _ : Bool => 1/2) (fun _ => 6) (1/2) = 6 ∧
    tailMean (fun _ : Bool => 1/2) (fun i => if i then 10 else 0) (1/2) = 10 := by
  have eval (x : Bool → ℝ) (t : ℝ) (ha : massAbove (fun _ => 1/2) x t ≤ 1/2)
      (hb : 1/2 ≤ massAtLeast (fun _ => 1/2) x t) :
      tailMean (fun _ => 1/2) x (1/2) = tailRiskAtThreshold (fun _ => 1/2) x (1/2) t := by
    have h := (tail_min_iff_mass (fun _ => 1/2) x (1/2) t (by intro; norm_num)
      (by norm_num) (by norm_num [Fintype.sum_bool])).mpr ⟨ha, hb⟩
    obtain ⟨_, _, _, _, hm, _⟩ := tail_duality (fun _ => 1/2) x (1/2)
      (by intro; norm_num) (by norm_num) (by norm_num [Fintype.sum_bool])
    exact le_antisymm (hm t) (h _)
  refine ⟨(eval _ 6 ?_ ?_).trans ?_, (eval _ 10 ?_ ?_).trans ?_⟩ <;>
    norm_num [massAbove, massAtLeast, tailRiskAtThreshold, Fintype.sum_bool]

/-- Paying one additional unit up front exactly exhausts the benefit of
waiting for the first bit and then deciding whether to buy the second. -/
theorem fee_limit (d : ℝ) :
    (∃ x, adaptive.Allows x ∧ ∀ p, CappedLaw cap p →
      d + tailMean p x (1/2) ≤ 6) ↔ d ≤ 1 := by
  have hstop : (fixed 6).value cap (1/2) = 6 := by
    obtain ⟨_, _, x, hx, _, _, he⟩ := (fixed 6).attain cap (1/2) hn (by norm_num)
      (le_trans (by norm_num : (1:ℝ)/2 ≤ 1) hc)
    rw [fixed, Allows] at hx
    subst x
    rw [← he]
    refine (evaluate _ 6 ?_ ?_).trans ?_ <;>
      norm_num [massAbove, massAtLeast, tailRiskAtThreshold, Fintype.sum_prod_type,
        Fintype.sum_bool, cap]
  have h := (fixed 6).worth_waiting_iff cap (1/2) first (choose (fixed 6) later)
    (choose (fixed 0) safeLater) hn hc (by norm_num) (by norm_num) d
  have hv := adaptive_gap.2.2
  unfold adaptive at hv
  rw [hstop, hv] at h
  norm_num at h
  exact h

end AgriLibTest.AdaptiveStop
