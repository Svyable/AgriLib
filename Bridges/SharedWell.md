# Farms that share one well

Farms pump from the same well on the same dates. Each volume lowers the water level for everybody and the level recovers over time, so pumping early means lifting from a higher level, and leaves a lower one to the neighbours. `SharedWell.lean` finds the plans that no farm wants to leave on its own, and says how much friction in the pipes keeps those plans to pumping. Prepared with Claude assistance.

It uses AgriLib's own `pumpEnergy` and the market impact game `MathFinLib.Propagator`: a farm is a trader, a volume is an order and the drawdown is the price impact. AgriLib's default build gets no new dependency.

## Statement

On date i a farm lifts its volume y over the head H + drawdown left by earlier dates + half the drawdown of the day + b·y. A plan is *stable* if every farm covers its need and none can save energy by moving its pumping between the dates while the others keep to theirs.

* `isStablePlan_iff`. For any recovery curve whose drawdown matrices are positive definite, any b ≥ 0, any dates and any needs there is **exactly one** stable plan, in closed form. H, density, gravity and pump efficiency do not change it.
* `pumps_only_iff`. Let m ≥ 2 farms have equal needs, and let the level fall by a per volume and recover exponentially. Then every stable plan on **every** schedule only pumps **if and only if b ≥ (m − 1)/4 · a**. Neither the rate of recovery nor the number of dates matters.
* `exists_neg_of_friction_lt`. Below that friction some schedule has a date on which every farm would put water back.
* `isMinOn_pumping`. A stable plan that only pumps is stable among the farms that can only pump.

## Worked example

Two farms pump on three days in a row, the level falls by 1 per volume and recovers a quarter of the drawdown in a day (`two_farms`, `two_farms_with_friction`).

| Friction b | Need of each | Day 1 | Day 2 | Day 3 |
|---|---|---|---|---|
| 0 | 1100 | 800 | −100 | 400 |
| 1/4, the least allowed for two farms | 1500 | 848 | 284 | 368 |

Each farm rushes to pump on the first day, before the other lowers the level. Without friction it overshoots so far that it would rather put 100 back on the second day.

## Limits

* No pump puts water back. A negative volume says that the limit to pumping changes the plans, not that a farm would recharge the well. The stable plans of farms that can only pump, when the formula gives a negative volume, are not worked out here.
* Drawdown is linear in the volumes, and the recovery curve, rest level, needs and dates are known and the same for all farms. Real aquifers have distance between wells, recharge and changing tables. Nothing here is fitted to field data.
* Farms fix their plans in advance and do not react to each other during the season. The threshold is for equal needs.
* Farms that pump on the same date bear half of each other's drawdown.

## Sources

The game with transaction costs and its unique equilibrium are due to Alexander Schied and Tao Zhang ([arXiv:1305.4013](https://arxiv.org/abs/1305.4013)) for two traders and to Xiangge Luo and Alexander Schied ([arXiv:1807.03813](https://arxiv.org/abs/1807.03813)) for more, who conjectured the cost (m − 1)/4 from numerical tests. Akash Deep and Svetlozar Rachev ([arXiv:2612.01403](https://arxiv.org/abs/2612.01403)) proved it for convex decay, which includes the exponential recovery used here. Games between farms that share groundwater are an old subject in agricultural economics, for example Gisser and Sánchez (1980) and Negri, *The common property aquifer as a differential game* (1989). What this file adds is the use on AgriLib's pumping energy, checked in Lean.

## Reproduction

The donor brings more packages than AgriLib, so the bridge is built inside a checkout of it. Both pin the same Mathlib, and the script checks that.

```sh
python3 -I Bridges/check-well.py
git clone https://github.com/Svyable/mathfinlib .mathfinlib
cd .mathfinlib
git checkout 84bb2f7fcbbbe669f387f19d8f99bc9ce658e8ff
lake exe cache get
lake build MathFinLib.Markets.Execution.MarketImpactGame \
  MathFinLib.Markets.Execution.CriticalTransactionCostNonconvex \
  MathFinLib.Markets.Execution.ObizhaevaWang
lake env bash ../Bridges/check-well.sh ..
```

The script compiles the bridge with warnings as errors, withdraws each of four donor theorems and requires the unchanged bridge to fail on the missing name, withdraws an unrelated theorem and requires it to pass, restores the donor, breaks seven statements on purpose, audits the axioms of every declaration and replays the bridge in a fresh kernel. The Python control shares no formula with the bridge: it solves the first-order conditions of all farms together, adds up the energy date by date and lets every farm try to leave the plan.
