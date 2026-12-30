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

## Allowing overspend in some draws

Fix the prior and target. Draw the reporting plan independently of the harvest.
A hard cap applies to each supported plan. An expected cap restricts only
the probability-weighted mean fee. No label is automatically dropped when
its fee exceeds the budget. Exclude such labels explicitly if credit is unavailable.

Let H be hard recovery and V optimal expected recovery. The same value is
the optimum for fractional purchase probabilities and the minimum over
nonnegative supporting prices.

$$V(K)=\max_{0\le z\le1,\ c\cdot z\le K} v\cdot z
=\min_{p\ge0}\left[pK+\sum_i\max(0,v_i-pc_i)\right].$$

* AgriLib.Risk.crossing starts with
  all labels. When the plan exceeds budget, remove a positive-fee label
  of minimum value per fee and repeat until the lower plan fits. Keep
  the last excluded label as a possible extra purchase. Its value per fee
  is a supporting price. A plan that fits from the start has price zero.
* AgriLib.Risk.dual_attained gives nested plans A and D with at most one
  difference. Buy D with probability q and A otherwise. At a crossing,
  q is remaining slack divided by the marginal fee. The expected fee
  meets the budget and q is strictly less than one. The mixed inclusion
  vector attains the dual bound. No division by a zero fee is needed.
* shadow_support gives V(K') ≤ V(K) + p(K'−K) for any minimizing price p.
  At a kink the price need not be unique.
* AgriLib.Risk.report_gap proves H ≤ V ≤ H + q M for any nonnegative
  upper bound M on individual gains. The strict additive bound for M>0
  follows. When every fee fits, each gain is at most H, giving V ≤ 2H.
* In AgriLibTest.ReportGap, two unit-fee unit-gain labels at budget 1+q
  have H=1 and V=1+q for every 0≤q<1. Both constants are sharp as limits.
  With fees 2, gains 2M and budget 1, H=0 and V=M. Any nonnegative
  gain v is realized by a pair of equally likely outcomes with opposite
  deviations around the target, with each deviation scaled by the inverse
  scenario probability. These pair realizations are illustrative calculations.
* Bridges/ExpectedLottery.lean uses native FinDist on both sides. expected_upper
  covers any finite menu and any admissible finite messages. expected_attained
  realizes a binary plan lottery. single_iff and two_needed give the minimum
  support size, one when H=V and two otherwise. Plans and threshold bits are
  distinct choices. The plan is drawn before observation, while the bit is sent
  after observation.

In the six-harvest example, K=4 gives H=8. Buy A for sure and B with
probability one half. Mean expenditure is 4 and mean recovery is 9.
Price 2 certifies the bound 2×4 + (7−2×3) = 9. The high plan costs 5,
so this lottery violates the hard budget.

Build AgriLibTest.ReportGap alongside AgriLibTest.ReportBudget before running
the combined replay script. The deployed Report Budget page evaluates the
hard-cap model only.

## A hard line of credit alongside an expected budget

The lottery is independent of the harvest. Write $f(A)=\sum_{i\in A} c_i$
and $g(A)=\sum_{i\in A}\min(D_i,U_i)$. With mean budget $K$ and extra
liquidity $L\ge0$, a purchase must satisfy $f(A)\le K+L$ on each draw.
The value in recovered tonnes is

$$V(L)=\min_{p\ge0}\left[pK+\max_{f(A)\le K+L}(g(A)-p f(A))\right].$$

In AgriLib.ReportCredit, `clears_exists` constructs an attaining pair
and a supporting line for any finite menu with an affordable plan.
The price is the largest positive slope needed on the expensive side,
or zero. Every cheap plan lies below the same line by the crossing-pair
inequalities. The inner maximum is over whole plans. Pricing labels
independently could admit a purchase that breaches the credit limit.

Equivalently, take the best affordable single and all pairs with
$f(A)<K<f(B)\le K+L$, weighting B by $(K-f(A))/(f(B)-f(A))$.
The largest gain wins. At $L=0$ this is the hard optimum. Once the
line covers all plans it is the mean-only optimum of ReportDual.
`least_credit` minimizes the peak fee above budget for any attainable
target, so value changes only at actual fee thresholds.
`liquidity_value` prices an increase from L to M at $V(M)-V(L)$
in recovered tonnes, assuming an additive charge outside the budget.

CreditLottery uses MEL FinDist for arbitrary admissible messages
and attaining binary flags. `price_support` characterizes equality by
budget slackness and contact on every positive-mass draw.
`credit_single_iff` and `two_needed` give minimum support one at
the hard value and two above it. This concerns minimum support.
Other optimal lotteries may have more draws.

The desk's switch example has fees 4, 6 and gains 3, 4 at K = 5.
At L = 1 the unique optimal pair up to order consists of the two
incomparable singletons, mixed equally. The tempting nested pair
A and AB requires L = 5. See AgriLibTest.ReportCredit.

## Choosing the credit line

A lender offers a ceiling $J\ge0$. Before the harvest choose $0\le L\le J$,
pay the nondecreasing commitment tariff $T(L)$ once, and sample a plan
independently of the state. Keep the original mean purchase budget $K$
and per-plan cap $K+L$. For each plan let $b=(f(A)-K)_+$ and use

$$g_{net}(A)=g(A)-\mathbb E_s[i b + D\,1\{C_s < (1+i)b\}].$$

Repayment cash $C_s$ can depend on the harvest. The fixed penalty
applies on strict shortfall only. Interest is always charged, with no
principal write-off. Assume nonnegative cash, interest and penalty for
this interpretation. Purchases consume the budget. Financing charges
reduce the score in common units outside that budget. This model values
information recovery, with no claim about realized crop production.

AgriLib.CreditLine proves that the best contract maximizes
$V_{net}(L)-T(L)$ over just zero and plan excesses in $[0,J]$.
Round any other line down to the least line financing its value.
This preserves the best draw payoff and weakly reduces the tariff.
For $T(L)=rL$, every optimum is a candidate if $r>0$, and all
optimal lines weakly decrease when the rate strictly rises.

Bridges/FinancedReports uses native MEL FinDist for both the cash
expectation and the plan lottery. The upper bound includes arbitrary
admissible messages and competing lines. Two threshold plans suffice.
In AgriLibTest.CreditLine the two balances 0 and 2 are equiprobable,
interest is 20%, the penalty is 0.4 and the ceiling is 5. A line of
one is optimal exactly for commitment rates in $[1/30,3/10]$ among
nonnegative rates. At 10% the net value is 3.2 versus 3 without a
line and 44/15 at full commitment.

## Uniform pricing and rationing

Fix one facility (line and interest rate) and an observable distribution
of private borrower types. A lender posts one flat fee payable upon
funding. Each type chooses its plans before the harvest and enters on
indifference. From FinancedReports, the optimal value with the facility
less the outside payoff gives the maximum fee $v_a$. If multiple best
responses have different risks, specify the response used to price the
pool. Holding that selection fixed, a flat fee does not change the
conditional optimum.

ReportLending computes net bank cost $c_a$ as origination cost plus
funding spread times mean borrowing plus servicing loss times default
probability. As in #30, default means cash shortfall, interest remains
due, and there is no principal write-off. Bank servicing loss and
borrower penalty are separate. The applicant prior, plan draw and
cash distribution are native MEL FinDist objects.

For positive type weights $w_a$, define
$S(p)=\{a:v_a\ge p\}$ and $P(p)=\sum_{a\in S(p)}w_a(p-c_a)$.
AgriLib.Lending defines a competitive fee as a nonnegative fee with
positive demand, zero expected profit and strictly loss-making lower
nonnegative fees. This is a lowest viable uniform quote for a fixed
product. It does not optimize a monopoly contract, screen applicants
or model strategic entry to serve a residual queue.

Under nonnegative net costs and adverse selection
($v_a<v_b$ implies $c_a\le c_b$), such a fee exists exactly when
some nonnegative $v_a$ has $P(v_a)\ge0$. Choose the least such
valuation and charge the weighted mean cost of its pool. Moving down
to this mean cannot bring in a cheaper type. Otherwise the newly
included type's valuation would already have been viable. Thus
the pool is unchanged and the price breaks even. The proof allows
valuation ties. The ordering hypothesis matters for existence.

For capacity $Q>0$ measured in applicant mass, test every nonnegative
valuation whose entire pool fits. If all these tests lose money, every
viable positive-trade fee entails rationing. This equivalence needs no
cost ordering. It follows by raising any candidate fee to the lowest
participating valuation without changing demand. At a zero-profit
fee with demand $H>Q$, independent random priority serves fraction
$Q/H$ of each type and preserves zero profit. This is a divisible
population model, with no finite-sample guarantee on realized losses.

In AgriLibTest.Lending two equally likely types have cash 2 and 0,
values for report B of 3.8 and 4.6, and the same A worth 3. Their
willingness to pay is 0.30 and 0.50. Origination costs 0.05 and
servicing costs 1 per default, with the funding and interest rates
equal. Pooling at 0.30 breaks even. Any increase leaves only the
higher-risk group at cost 0.55 or removes all demand. Capacity 0.50
therefore excludes half of each group, including strictly willing
applicants. The live desk varies weights, capacity and bank costs.

The reversed_selection regression shows why the cost ordering cannot
simply be omitted. With equal weights and (willingness, cost) pairs
(0, 1) and (1, 0), every fee in (0, 1] is profitable. Zero loses
money and no positive-trade fee breaks even.

## Optimizing the lender's offer

For a lender maximizing profit, the competitive zero-profit rule is a
benchmark. The lender picks **one** facility from a finite menu of line
and interest pairs, any nonnegative fee and a type-independent service
probability. Capacity is applicant mass, with one slot per funded
applicant. The lender may decline to trade.

For each facility f and type a, ReportLending.lender_design obtains a
two-plan optimal response to the terms before the flat fee. It computes
the value above the outside option and charges the bank the expected
cost of that selected response. It holds the selection fixed if several
responses are optimal. Fees are paid only on funding.

Write H for demand and P for full-pool profit. At positive demand the
best nonnegative profit is

$$\max\left(0,\max_{f,a:\ v_{fa}\ge0}
\min(1,Q/H_f(v_{fa}))P_f(v_{fa})\right).$$

Empty or zero-mass pools contribute zero. AgriLib.Lending.optimal_offer
proves the reduction for arbitrary costs without adverse selection.
Raising a trading fee to the lowest participating valuation preserves
the applicant pool and the feasible service fractions. At a positive
margin serve as many applicants as capacity permits.

In AgriLibTest.capacity_switch the two values are 0.30 and 0.50, with
equal weights and costs 0.05 and 0.15. For capacity Q from 1/2 to 1,
the sharp maximum is max(Q/5, 7/40). Both prices maximize profit at
Q = 7/8. Below this threshold it pays to serve only the high type.
Above it the pooling fee wins.
