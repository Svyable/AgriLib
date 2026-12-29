# Optimal advance purchases of crop reports

Fix the target and the joint distribution before paying for any extra information.
The unit of purchase is a label of the original report. An unpaid label must
send a constant extra message. A paid label may split its scenarios in any
way using any finite alphabet. Keep the original label. Count the fee once
per purchased label, even when the realized scenario uses a different label.

For each label b, write D and U for gross weighted deficit and surplus.
A053 already gives the cancellation value v(b) = min(D,U). On an unpaid
label this cancellation remains unchanged. On a paid label it cannot go
below zero, and a flag for strictly below target reaches zero. Hence the
maximum increase in reported downside is

$$V(K)=\max_{A:\ \sum_{b\in A} c_b\le K}\sum_{b\in A} v(b).$$

The unrefined estimate plus V(K) is the highest attainable estimate. The
remaining understatement is the original gap minus V(K). This metric
describes accurate measurement of downside. It does not imply that extra
information on its own reduces actual crop losses.

## Lean entry points

Import AgriLib.OptimalReporting and open AgriLib.Risk.

- gain_le and flag_gain prove the bound for arbitrary finite alphabets and attain it.
- top_exists and top_dominates handle ties and the empty set. unit_fee_value
  identifies every k-largest set with the unit-fee optimum when k fits.
  Above the label count buy all labels.
- budget_optimal proves both feasibility of a maximizing set and domination
  of every feasible set for the skip-or-buy recurrence on a duplicate-free list.
  The base case is an empty list. At nonnegative fees and budget, the skip
  branch is always feasible. Buying b adds v(b) and leaves budget K−c(b).
  Zero fees still work. Recursing consumes a label on both branches.
- recovery_attained and recovery_bound combine the selection and information proofs.
- Bridges/ReportLottery.lean imports MathEconLib.Probability.FinDist.Expect.
  expected_downside identifies the native expectation. lottery_optimal_iff
  proves that reaching V(K) in expectation is equivalent to reaching it on
  every positive-probability plan. Each supported plan must respect the cap.
  If a plan costing 2 recovers 2 at budget 1, mixing it half-and-half with
  buying nothing meets an average cap but can beat a hard cap of 1.

## A counterexample to both greedy rules

| Label | Fee | Recovered loss | Loss per fee |
|---|---:|---:|---:|
| A | 3 | 7 | 7/3 |
| B | 2 | 4 | 2 |
| C | 2 | 4 | 2 |

At budget 4 the largest gain and the largest gain per fee both select A.
The remaining 1 buys nothing. Buying B and C recovers 8. Six equally likely
harvests realize these numbers with target 42 and paired yields (0,84),
(18,66), (18,66). Each pair is one original label.
AgriLibTest.ReportBudget checks the recurrence and a zero-budget case.

## Reproduction

Use Lean 4.36 and the exact MEL revision in the reporting workflow.
After building AgriLibTest.ReportBudget run
`lake env bash Bridges/check-reports.sh /path/to/matheconlib`.
The bridge is optional. The core library does not import MEL. The proof
uses the FinDist expectation API of Daniel Lyng, Bo Cowgill and Sven Benson,
and extends the A053 report-fibre analysis. The pinned MEL dependency
emits stdSimplex deprecations. The new bridge treats warnings as errors.
