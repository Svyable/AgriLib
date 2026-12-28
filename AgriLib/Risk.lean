/-
Copyright (c) 2026 Sven Hardy Benson.
SPDX-License-Identifier: 0BSD
See LIBLICENSE.md for the project covenant.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic

/-!
# Agricultural risk and resilience

Finite scenarios with supplied real weights. Probability interpretations require weights≥0, total one; tails require positive tail mass. No distributional independence is assumed.

The definitions are deliberately explicit about quantities and supplied parameters.
A division by zero is totalized by Lean; economically meaningful ratio results need
positive denominators. No empirical calibration or clinical recommendation is asserted.
-/

@[expose] public section

namespace AgriLib.Risk

open scoped BigOperators


/-- Weighted scenario return; this is an expectation when weights are a probability law. -/
noncomputable def meanReturn {S : Type*} [Fintype S] (weight outcome : S → ℝ) : ℝ :=
  ∑ s, weight s * outcome s

/-- Weighted squared deviation from mean return for normalized weights. -/
noncomputable def returnVariance {S : Type*} [Fintype S] (weight outcome : S → ℝ) : ℝ :=
  ∑ s, weight s * (outcome s - meanReturn weight outcome)^2

/-- Expected amount by which a target is missed, ignoring positive excess. -/
noncomputable def downsideExposure {S : Type*} [Fintype S] (weight outcome : S → ℝ) (target : ℝ)
    : ℝ :=
  ∑ s, weight s * max 0 (target - outcome s)

/-- Total probability weight assigned to outcomes strictly below target; equality is not
    shortage. -/
noncomputable def shortageProbability {S : Type*} [Fintype S] (weight outcome : S → ℝ) (target :
    ℝ) : ℝ := by
  classical
  exact
    ∑ s, if outcome s < target then weight s else 0

/-- Maximum loss attainable across a finite nonempty scenario family, regardless of
    probabilities. -/
noncomputable def worstScenarioLoss {S : Type*} [Fintype S] [Nonempty S] (loss : S → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty loss

/-- Rockafellar-style tail-risk objective at one supplied threshold; minimization over thresholds
    is a separate theorem. -/
noncomputable def tailRiskAtThreshold {S : Type*} [Fintype S] (weight loss : S → ℝ) (tau
    threshold : ℝ) : ℝ :=
  threshold + (∑ s, weight s * max 0 (loss s - threshold)) / tau

/-- Probability weight of situations where liquid cash is below scheduled debt service. -/
noncomputable def defaultProbability {S : Type*} [Fintype S] (weight cash debtService : S → ℝ) :
    ℝ := by
  classical
  exact
    ∑ s, if cash s < debtService s then weight s else 0

/-- Mean-variance certainty-equivalent proxy, assuming compatible cardinal units. -/
noncomputable def certaintyEquivalent {S : Type*} [Fintype S] (weight profit : S → ℝ)
    (riskAversion : ℝ) : ℝ :=
  meanReturn weight profit - riskAversion / 2 * returnVariance weight profit

/-- Nonnegative shortfall from a supplied scenario-specific benchmark. -/
noncomputable def realizedRegret (benchmark achieved : ℝ) : ℝ :=
  max 0 (benchmark - achieved)

/-- Weighted covariance of two scenario return sequences under normalized weights. -/
noncomputable def returnCovariance {S : Type*} [Fintype S] (weight x y : S → ℝ) : ℝ :=
  ∑ s, weight s * (x s - meanReturn weight x) * (y s - meanReturn weight y)

end AgriLib.Risk
