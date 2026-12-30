-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.WaterIrrigation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A029. Two-tier water accounts

Rates are ordered by block, not by price. Inversion needs both prices strictly
positive, but does not require the second rate to be higher. The pooling
comparison assumes identical contracts and a fixed fee per active account.
-/

@[expose] public noncomputable section
namespace AgriLib.WaterIrrigation

variable {q L a b : ℝ}

theorem waterBill_first (h : q ≤ L) (a b F : ℝ) :
    tieredWaterBill q L a b F = F + a * q := by
  rw [tieredWaterBill, min_eq_left h, max_eq_left (sub_nonpos.mpr h), mul_zero, add_zero]

theorem waterBill_second (h : L ≤ q) (a b F : ℝ) :
    tieredWaterBill q L a b F = F + a * L + b * (q - L) := by
  rw [tieredWaterBill, min_eq_right h, max_eq_right (sub_nonneg.mpr h)]

theorem waterBill_breakpoint (L a b F : ℝ) :
    tieredWaterBill L L a b F = F + a * L ∧
    tieredWaterBill L L a b F = F + a * L + b * (L - L) :=
  ⟨waterBill_first le_rfl a b F, waterBill_second le_rfl a b F⟩

/-- Monotonicity extends algebraically to all real quantities and block limits. -/
theorem waterBill_mono (ha : 0 ≤ a) (hb : 0 ≤ b) (L F : ℝ) :
    Monotone (fun q => tieredWaterBill q L a b F) := by
  intro x y h
  change tieredWaterBill x L a b F ≤ tieredWaterBill y L a b F
  unfold tieredWaterBill
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (min_le_min h le_rfl) ha))
    (mul_le_mul_of_nonneg_left (max_le_max le_rfl (show x - L ≤ y - L by linarith)) hb)

theorem waterBill_strictMono (ha : 0 < a) (hb : 0 < b) (L F : ℝ) :
    StrictMono (fun q => tieredWaterBill q L a b F) := by
  intro x y h
  change tieredWaterBill x L a b F < tieredWaterBill y L a b F
  by_cases hy : y ≤ L
  · rw [waterBill_first (h.le.trans hy), waterBill_first hy]
    linarith only [mul_lt_mul_of_pos_left h ha]
  have ly : L < y := lt_of_not_ge hy
  rw [waterBill_second ly.le]
  rcases le_total x L with hx | hx
  · rw [waterBill_first hx]
    linarith only [mul_le_mul_of_nonneg_left hx ha.le, mul_pos hb (sub_pos.mpr ly)]
  rw [waterBill_second hx]
  linarith only [mul_lt_mul_of_pos_left h hb]

/-- The signed inverse. Below the fixed charge, a negative result certifies
that even zero consumption cannot be afforded on an active account. -/
def waterVolumeAtBudget (B L a b F : ℝ) : ℝ :=
  if B ≤ F + a * L then (B - F) / a else L + (B - F - a * L) / b

theorem waterBill_at_budget (ha : 0 < a) (hb : 0 < b) (B L F : ℝ) :
    tieredWaterBill (waterVolumeAtBudget B L a b F) L a b F = B := by
  unfold waterVolumeAtBudget
  split
  · rename_i h
    have hq : (B - F) / a ≤ L := (div_le_iff₀ ha).mpr (by linarith)
    rw [waterBill_first hq, mul_div_cancel₀ _ ha.ne']
    ring
  · rename_i h
    have hq : L ≤ L + (B - F - a * L) / b := by
      have hp := div_nonneg (show 0 ≤ B - F - a * L by linarith) hb.le
      linarith
    rw [waterBill_second hq, add_sub_cancel_left, mul_div_cancel₀ _ hb.ne']
    ring

/-- Exact affordable interval, including either ordering of the two rates. -/
theorem waterBill_le_iff (ha : 0 < a) (hb : 0 < b) (q B L F : ℝ) :
    tieredWaterBill q L a b F ≤ B ↔ q ≤ waterVolumeAtBudget B L a b F := by
  have h : tieredWaterBill q L a b F ≤
      tieredWaterBill (waterVolumeAtBudget B L a b F) L a b F ↔
      q ≤ waterVolumeAtBudget B L a b F := (waterBill_strictMono ha hb L F).le_iff_le
  rwa [waterBill_at_budget ha hb] at h

theorem waterVolume_nonneg_iff (ha : 0 < a) (hb : 0 < b) (hL : 0 ≤ L) (B F : ℝ) :
    0 ≤ waterVolumeAtBudget B L a b F ↔ F ≤ B := by
  rw [← waterBill_le_iff ha hb, waterBill_first hL, mul_zero, add_zero]

/-- Expressing the tariff as an all-second-rate bill less a first-block credit. -/
theorem waterBill_credit (q L a b F : ℝ) :
    tieredWaterBill q L a b F = F + b * q - (b - a) * min q L := by
  rcases le_total q L with h | h
  · rw [waterBill_first h, min_eq_left h]
    ring
  rw [waterBill_second h, min_eq_right h]
  ring

/-- Pooling saves one fixed charge and may forfeit first-block credits. -/
theorem waterBill_split_gain (x y L a b F : ℝ) :
    tieredWaterBill (x + y) L a b F -
      (tieredWaterBill x L a b F + tieredWaterBill y L a b F) =
    (b - a) * (min x L + min y L - min (x + y) L) - F := by
  simp only [waterBill_credit]
  ring

theorem waterBill_split_cheaper_iff (x y L a b F : ℝ) :
    tieredWaterBill x L a b F + tieredWaterBill y L a b F <
      tieredWaterBill (x + y) L a b F ↔
      F < (b - a) * (min x L + min y L - min (x + y) L) := by
  constructor <;> intro h <;> linarith only [h, waterBill_split_gain x y L a b F]

/-- Equal division uses the most first-block volume among two-account splits. -/
theorem waterBill_equal_split_optimal (hab : a ≤ b) (x y L F : ℝ) :
    2 * tieredWaterBill ((x + y) / 2) L a b F ≤
      tieredWaterBill x L a b F + tieredWaterBill y L a b F := by
  have h : min x L + min y L ≤ 2 * min ((x + y) / 2) L := by
    rcases le_total ((x + y) / 2) L with e | e
    · rw [min_eq_left e]
      linarith only [min_le_left x L, min_le_left y L]
    rw [min_eq_right e]
    linarith only [min_le_right x L, min_le_right y L]
  simp only [waterBill_credit]
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hab)]

/-- Test the best possible two-account split against a single account.
This compares billing models only and assumes divisible, transferable water. -/
theorem waterBill_exists_cheaper_split_iff (hab : a ≤ b) (hq : 0 ≤ q) (L F : ℝ) :
    (∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x + y = q ∧
      tieredWaterBill x L a b F + tieredWaterBill y L a b F < tieredWaterBill q L a b F) ↔
      F < (b - a) * (2 * min (q / 2) L - min q L) := by
  have eq : q / 2 + q / 2 = q := by ring
  have best := waterBill_split_cheaper_iff (q / 2) (q / 2) L a b F
  rw [eq, ← two_mul (min (q / 2) L)] at best
  constructor
  · rintro ⟨x,y,_,_,s,cheaper⟩
    have h := waterBill_equal_split_optimal hab x y L F
    rw [s, two_mul] at h
    exact best.mp (lt_of_le_of_lt h cheaper)
  intro h
  have hn : 0 ≤ q / 2 := by linarith
  exact ⟨_,_,hn,hn,eq,best.mpr h⟩

end AgriLib.WaterIrrigation
