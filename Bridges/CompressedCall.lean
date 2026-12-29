-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.ReportCover
public import MathEconLib.Probability.FinDist.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# European calls valued from compressed terminal prices

Use a supplied pricing distribution and express values in undiscounted units.
Each report gives its probability and first moment. Taking the positive part
after aggregation prices the conditional mean and avoids dividing by zero.
-/
@[expose] public noncomputable section
open MathEconLib.Probability Finset
namespace AgriLib.Option
variable {S B : Type*} [Fintype S] [Fintype B] [DecidableEq B]
  (x : S → ℝ) (r : S → B) (p : FinDist S) (k : ℝ)

/-- Undiscounted European call. -/
def call : ℝ := p.expect (fun i => max 0 (x i - k))

/-- Evaluate a call on each report's conditional mean. -/
def compressed : ℝ :=
  ∑ b, max 0 (∑ i ∈ univ with r i = b, p.pmf i * (x i - k))

/-- Reflecting both strike and underlying transfers the downside theorem. -/
theorem call_gap :
    call x p k - compressed x r p k =
      Risk.downsideExposure p.pmf (-x) (-k) - Risk.pooledDownside p.pmf (-x) (-k) r := by
  simp only [Pi.neg_apply, call, FinDist.expect, smul_eq_mul, compressed, Risk.downsideExposure,
    Risk.pooledDownside, neg_sub_neg]

theorem compressed_le_call : compressed x r p k ≤ call x p k := by
  rw [← sub_nonneg, call_gap]
  exact sub_nonneg.mpr (Risk.pooled_le_downside _ _ _ _ p.nonneg)

/-- The universal error budget is equivalent to a within-report spread test.
The necessity direction needs only equal mixtures of pairs of states. -/
theorem call_error_iff (ε : ℝ) :
    (∀ μ : FinDist S, ∀ K : ℝ, call x μ K - compressed x r μ K ≤ ε) ↔
      ∀ i j, r i = r j → x j - x i ≤ 4 * ε := by
  classical
  constructor
  · intro h i j hij
    let w := fun s => (if s = i then (1/2 : ℝ) else 0) + (if s = j then 1/2 else 0)
    have hw : ∀ s, 0 ≤ w s := by
      intro s
      unfold w
      split_ifs <;> norm_num
    have mass : ∑ s, w s = 1 := by
      simp [w, sum_add_distrib]
      norm_num
    let μ : FinDist S := ⟨w, hw, mass⟩
    let K := (x i + x j) / 2
    have H := h μ K
    have pool : compressed x r μ K = 0 := by
      unfold compressed
      apply sum_eq_zero
      intro b _
      change max 0 (∑ s ∈ univ with r s = b, w s * (x s - K)) = 0
      simp only [w, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq',
        mem_filter, mem_univ, true_and, hij]
      split <;> simp [max_def, K]
      intro
      linarith
    rw [pool, sub_zero] at H
    change ∑ s, w s • max 0 (x s - K) ≤ ε at H
    simp only [smul_eq_mul, w, add_mul, ite_mul, zero_mul, sum_add_distrib,
      sum_ite_eq', mem_univ, ite_true] at H
    unfold K at H
    linarith only [H, le_max_left (0 : ℝ) (x i - (x i + x j)/2),
      le_max_right (0 : ℝ) (x j - (x i + x j)/2)]
  · intro h μ K
    rw [call_gap]
    have hr : ∀ i j, r i = r j → (-x) j - (-x) i ≤ 4 * ε := by
      intro i j he
      simpa only [Pi.neg_apply, neg_sub_neg] using
        (show x i - x j ≤ 4 * ε from h j i he.symm)
    have bound := (Risk.report_spread_iff (-x) r (4 * ε)).mpr hr μ.pmf μ.nonneg (-K)
    rw [μ.sum_one, mul_one] at bound
    linarith

/-- One optimal report serves all pricing distributions and all strikes. -/
theorem minimum_call_report [DecidableEq S] {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ q : S → S,
      (∀ μ : FinDist S, ∀ K, call x μ K - compressed x q μ K ≤ ε) ∧
      ∀ f : S → B, (∀ μ : FinDist S, ∀ K, call x μ K - compressed x f μ K ≤ ε) →
        (univ.image q).card ≤ (univ.image f).card := by
  obtain ⟨a, q, eq, hq, sep⟩ := Risk.minimum_report x (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hε)
  refine ⟨q, (call_error_iff x q ε).mpr hq, fun f hf => ?_⟩
  rw [eq]
  exact Risk.packing_lower x a sep f ((call_error_iff x f ε).mp hf)

end AgriLib.Option
