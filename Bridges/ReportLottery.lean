-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.OptimalReporting
public import MathEconLib.Probability.FinDist.Expect

/-!
# Ex ante randomization of affordable reporting plans

Use a native MathEconLib prior over harvests and a second FinDist over
plans. Each sampled plan must be affordable. No completeness assumption
on the menu or feasibility condition on null plans is needed.
-/
@[expose] public noncomputable section
namespace AgriLib.Risk
open MathEconLib.Probability Finset
variable {S B P : Type*} [Fintype S] [Fintype B] [DecidableEq B] [Fintype P]
  (prior : FinDist S) (x : S → ℝ) (t : ℝ) (r : S → B) (c : B → ℝ) (K : ℝ)
  (menu : P → Finset B)

/-- The native expectation of the positive part uses exactly the AgriLib statistic. -/
theorem expected_downside :
    prior.expect (fun i => max 0 (t - x i)) = downsideExposure prior.pmf x t := by
  simp only [FinDist.expect_eq_sum, smul_eq_mul, downsideExposure]

/-- A lottery reaches the deterministic frontier precisely when each plan
in its support does. The supported messages need not be binary. -/
theorem lottery_optimal_iff (hc : ∀ b, 0 ≤ c b) (hK : 0 ≤ K)
    {Y : Type*} [Fintype Y] [DecidableEq Y] (msg : P → S → Y) (d : FinDist P)
    (afford : ∀ p ∈ d.support, ∑ b ∈ menu p, c b ≤ K)
    (legal : ∀ p ∈ d.support, Admissible r (menu p) (msg p)) :
    let g := fun p => pooledDownside prior.pmf x t (fun i => (r i, msg p i)) -
      pooledDownside prior.pmf x t r
    let V := recovery prior.pmf x t r c K
    d.expect g ≤ V ∧ (d.expect g = V ↔ ∀ p ∈ d.support, g p = V) := by
  intro g V
  have bound (p : P) (hp : p ∈ d.support) : g p ≤ V :=
    recovery_bound prior.pmf x t r c K prior.nonneg hc hK (menu p) (afford p hp)
      _ (legal p hp)
  refine ⟨(d.expect_mono_of_support g (fun _ => V) bound).trans_eq (d.expect_const V), ?_⟩
  have gap := d.expect_sub (fun _ => V) g
  rw [FinDist.expect_const, FinDist.expect_eq_sum_support] at gap
  constructor
  · intro h p hp
    rw [h, sub_self] at gap
    have z := (sum_eq_zero_iff_of_nonneg
      (fun i hi => smul_nonneg (d.nonneg i) (sub_nonneg.mpr (bound i hi)))).mp gap p hp
    have pos : 0 < d.pmf p := (mem_filter.mp hp).2
    rw [smul_eq_mul] at z
    exact (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left pos.ne')).symm
  · intro h
    have e : V - d.expect g = 0 := by
      rw [← gap]
      exact sum_eq_zero fun p hp => by rw [h p hp, sub_self, smul_zero]
    exact (sub_eq_zero.mp e).symm

end AgriLib.Risk
