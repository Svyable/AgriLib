# Share canal water fairly, and know what it costs

Farms share a canal that cannot carry all the water they want. Sending the water where it grows the most can leave the farms at the tail dry. `FairWater.lean` bounds how much total harvest a fair delivery gives up, before anyone knows the details of the canal. Prepared with Claude assistance.

It uses AgriLib's own `limitingFactorYield` and the comparison theorem `EnergyLib.FairShares`. AgriLib's default build gets no new dependency.

## Statement

Each of n farms has a full harvest at its demand for water. Sending one unit to farm j takes a(l, j) from canal section l, seepage included, and section l carries at most F(l). A delivery is **proportionally fair** when no other one raises the sum of relative changes in harvest.

Harvests must respond to water with diminishing returns and without jumps (`WaterResponse`), and each farm could be served in full if the others took nothing.

* `exists_fair_delivery`. Some delivery is proportionally fair in harvests. Every farm keeps at least 1/n of its full harvest. The total is at least **(2√m − 1)/n** of any other delivery's, where m is the sum of the full harvests divided by the largest of them.
* `waterResponse_limitingFactor`. The limiting-factor yield, which grows with water until the potential or the nutrients stop it, is such a response.
* `four_equal_farms`. With four equal full harvests, fair sharing keeps at least **three quarters** of the largest total harvest.
* `three_quarters_attained`. That share cannot be raised, already for a single canal.
* `no_fair_delivery_with_startup`. Diminishing returns are needed. If a crop yields nothing below half its demand and two such farms share the water of one, no delivery is proportionally fair, because both can never grow.

## Worked example

One canal carries 2 units. Two farms are at the head. Two are at the tail, and half of the water sent to them seeps away. Each farm harvests 1 with 1 unit.

| | Head 1 | Head 2 | Tail 1 | Tail 2 | Total harvest |
|---|---|---|---|---|---|
| Canal water per unit delivered | 1 | 1 | 2 | 2 | |
| Largest total | 1 | 1 | 0 | 0 | 2 |
| Fair delivery | 1/2 | 1/2 | 1/4 | 1/4 | 3/2 |

Here every farm gets a quarter of the canal's water, and the cost of fairness is a quarter of the harvest.

## Limits

* Responses, seepage and section limits are known. Weather, timing, rotation of turns, water rights and prices are left out.
* The guarantee is for the worst case. On a given canal the loss is often smaller and can be computed.
* "Proportionally fair" is one rule among several. Nothing here says that it is the right one for a given scheme.
* No claim about any real canal or crop.

The comparison is a result of D. Bertsimas, V. F. Farias and N. Trichakis, [The price of fairness](https://www.mit.edu/~dbertsim/papers/Fairness/The%20Price%20of%20Fairness.pdf) (2011), and proportional fairness is from F. Kelly (1997). What this file adds is the passage from water to harvest for any responses with diminishing returns, the canal that attains three quarters and the start-up example.

## Reproduction

```sh
lake exe cache get
lake build AgriLib.YieldResponse
git clone https://github.com/Svyable/EnergyLib .energy
git -C .energy checkout 7fc3d0cda466ab8cffbd8e2299fdfe2130075f95
lake env bash Bridges/check-water.sh .energy
python3 -I Bridges/check-water.py
```

The script compiles the bridge with warnings as errors, withdraws each of four EnergyLib theorems it uses and requires the unchanged bridge to fail on the missing name, withdraws an unrelated theorem and requires it to pass, restores the donor, breaks ten statements on purpose, audits the axioms of every declaration and replays the bridge in a fresh kernel. The Python check compares 4,000 random canals with the guarantee in exact fractions, and the attaining pattern for k head farms and k² − k tail farms for k up to 8.
