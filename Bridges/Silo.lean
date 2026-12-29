-- SPDX-License-Identifier: 0BSD
import SpaceTime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Two segregated lots. Gross inbound loads i,j reach a common store with
80% retention. Stored tonnes x,y retain 80% overnight. Outbound loads a,b
arrive with 75% retention. Orders accept up to 2.4 and 3.6 tonnes.
Inbound freight costs $1.60/t, outbound $1.25/t. Replacement prices $25,$15. -/
noncomputable section
namespace AgriLib.Silo
open AgriLib.Logistics AgriLib.SeasonsStorage

def feasible (K i j x y a b : ℝ) : Prop :=
  0 ≤ i ∧ i ≤ 5 ∧ 0 ≤ j ∧ j ≤ 15/2 ∧
  0 ≤ x ∧ x ≤ routeDelivered i (4/5) ∧ 0 ≤ y ∧ y ≤ routeDelivered j (4/5) ∧
  x + y ≤ K ∧ 0 ≤ a ∧ a ≤ retainedStock x (4/5) ∧
  0 ≤ b ∧ b ≤ retainedStock y (4/5) ∧
  routeDelivered a (3/4) ≤ 12/5 ∧ routeDelivered b (3/4) ≤ 18/5

def profit (i j a b : ℝ) : ℝ :=
  25 * routeDelivered a (3/4) + 15 * routeDelivered b (3/4) -
    (8/5 * (i+j) + 5/4 * (a+b))

def value (K : ℝ) : ℝ := 6 * min K 4 + 6 * min K 10

theorem upper {K i j x y a b : ℝ} (h : feasible K i j x y a b) :
    profit i j a b ≤ value K := by
  unfold feasible routeDelivered retainedStock at h
  obtain ⟨_,hi,_,hj,_,hx,hy0,hy,hK,_,ha,_,hb,_,_⟩ := h
  have h1 : x ≤ min K 4 := le_min (by linarith) (by linarith)
  have h2 : x+y ≤ min K 10 := le_min hK (by linarith)
  unfold profit routeDelivered value
  linarith

theorem attain {K : ℝ} (h : 0 ≤ K) :
    ∃ i j x y a b, feasible K i j x y a b ∧ profit i j a b = value K := by
  let x := min K 4
  let y := min K 10 - x
  have hx : 0 ≤ x := le_min h (by norm_num)
  have hx' : x ≤ 4 := min_le_right _ _
  have hy : 0 ≤ y := sub_nonneg.mpr (min_le_min_left K (by norm_num))
  have hy' : y ≤ 6 := by
    unfold y x
    rcases le_total K 4 with hl|hr
    · rw [min_eq_left hl]
      linarith [min_le_left K (10 : ℝ)]
    · rw [min_eq_right hr]
      linarith [min_le_right K (10 : ℝ)]
  have cap : x + y ≤ K := by
    unfold y
    linarith [min_le_left K (10 : ℝ)]
  refine ⟨5/4*x,5/4*y,x,y,4/5*x,4/5*y,?_,?_⟩
  · unfold feasible routeDelivered retainedStock
    refine ⟨?_,?_,?_,?_,hx,?_,hy,?_,cap,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · unfold profit routeDelivered value y x
    ring

theorem six_tonnes : value 6 = 60 := by norm_num [value]
theorem saturated {K : ℝ} (h : 10 ≤ K) : value K = 84 := by
  rw [value, min_eq_right (show 4 ≤ K by linarith), min_eq_right h]
  norm_num

end AgriLib.Silo
