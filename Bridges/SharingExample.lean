-- SPDX-License-Identifier: 0BSD
module
public import ConnectionValue
public import AgriLibTest.Sharing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

public section
namespace AgriLibTest.Sharing
open AgriLib.Cooperative.Sharing AgriLib.Logistics AgriLib.SeasonsStorage

/-- Both farms can buy at 10 per tonne. Freight costs 3 per tonne on the single road. -/
theorem road_bill (x : ℝ) :
    bill farms (fun _ => 10) (fun _ _ => 1) (fun _ _ => 3) (road x) =
      10 * max 0 (x - 5) + 10 * max 0 (4 - x) + 3*x := by
  simp [bill,purchase,stockShortfall,needs.1,needs.2,receipt,hubBalance,routeCost,road]
  rw [show (-5 : ℝ) + x = x - 5 by linarith]
  linarith

theorem paid_road {C : ℝ} (hc : 0 ≤ C) :
    bestBill farms (road C) (fun _ => 10) (fun _ _ => 1) (fun _ _ => 3) =
      40 - 7 * min C 4 := by
  have h := bestBill_least farms (road C) (fun _ => 10) (fun _ _ => 1) (fun _ _ => 3)
    (routes hc le_rfl).1
  apply le_antisymm
  · have hn : 0 ≤ min C 4 := le_min hc (by norm_num)
    have hb : min C 4 ≤ 4 := min_le_right _ _
    have hu : bestBill farms (road C) (fun _ => 10) (fun _ _ => 1) (fun _ _ => 3) ≤
        bill farms (fun _ => 10) (fun _ _ => 1) (fun _ _ => 3) (road (min C 4)) :=
      h.2 ⟨_,routes hn (min_le_left _ _),rfl⟩
    rw [road_bill _,max_eq_left (by linarith : min C 4 - 5 ≤ 0),
      max_eq_right (sub_nonneg.mpr hb)] at hu
    linarith
  · obtain ⟨f,hf,he⟩ := h.1
    have hy : f false true ≤ C := hf.2 false true
    rw [← he,one_way hf,road_bill _]
    have hn := le_max_left (0 : ℝ) (f false true - 5)
    have h0 := le_max_left (0 : ℝ) (4 - f false true)
    have h1 := le_max_right (0 : ℝ) (4 - f false true)
    rcases le_total C 4 with hC | hC
    · rw [min_eq_left hC]; linarith
    · rw [min_eq_right hC]; linarith

theorem worth {C : ℝ} (hc : 0 ≤ C) :
    IsGreatest {k | ∃ f z, proposal farms (road C) f z ∧
      k + expense (fun _ => 10) (fun _ _ => 1) (fun _ _ => 3) f z ≤ 40}
      (7 * min C 4) := by
  have h := connection_fee farms (road C) (fun _ => 10) (fun _ _ => 1) (fun _ _ => 3)
    rates fits (routes hc le_rfl).1 (fun _ => by norm_num)
  rw [paid_road hc,isolation] at h
  norm_num [needs.1,needs.2,max_def] at h ⊢
  simpa using h

end AgriLibTest.Sharing
