# How much can the district deliver today?

[Open Reservoir Desk](https://svyable.github.io/AgriLib/reservoir.html) · [Source](../AgriLib/WaterPlan.lean) · [Two-farm example](../AgriLibTest/WaterPlan.lean) · [Verification record](proof-receipts.d/irrigation.json)

The district must serve today's farms and preserve enough water for a season of uncertain draws. Today's energy, electricity and water limits are separate. Tomorrow's weather is unknown.

## Two limits set by the future

Each row of a calendar gives a normal draw, a stressed draw and a nonnegative integer cost of stress. The weather can spend a total of at most **b**. Costs describe which combinations are allowed. They do not specify probabilities. Draws are signed. Negative numbers refill the tank.

| Date | Normal draw in m³ | Stressed draw in m³ | Stress cost |
| --- | ---: | ---: | ---: |
| 1 | 2 | 5 | 1 |
| 2 | −12 | −12 | 1 |
| 3 | 3 | 8 | 1 |
| 4 | 4 | 7 | 1 |

At budget one, a stressed first date requires **5 m³ of initial water**. A different path stresses date three, so dates three and four together require **12 m³ of capacity**. The refill makes the two thresholds different. A larger opening cannot make an eleven-unit tank work.

[The reservoir proof](../AgriLib/Reservoir.lean) characterizes a policy that sees each draw before choosing how much to carry. For each date and remaining budget, take the maximum of zero and the following two expressions.

- The normal draw plus the next opening requirement at the same budget.
- The stressed draw plus the next opening requirement after paying the stress cost, when permitted.

The last date has no future requirement. The initial value **R** equals the largest cumulative draw from the start. The largest opening requirement over all suffixes at the original budget **T** equals the largest draw on any consecutive interval. Normal draws cost nothing, so the weather can wait for any suffix. Both maxima are attained, including by the empty interval when appropriate.

For stock **s** and capacity **C**, a policy serves every path exactly when **R ≤ s ≤ C** and **T ≤ C**. Keeping as much water as possible after each draw suffices. The model allows unlimited spill after daily flows. It excludes borrowing, emergency deliveries and rescheduling.

## Today's station

[The station theorem](../AgriLib/WaterPlan.lean) applies the future test to the water left after today's diversion. Available water **A** includes fresh inflow that can be sent to farms before the carry limit applies. First check **T ≤ C**. If this fails, no electricity budget suffices.

Otherwise let **U** be the smallest of the following caps, all expressed in diverted volume.

| Constraint | Cap |
| --- | --- |
| Physical allotment | Stated volume limit |
| Energy quota | Quota divided by energy per unit |
| Electricity bill | Budget after fixed fee divided by electricity cost per unit |
| Tiered water bill | [Inverse tariff](../AgriLib/WaterTariff.lean) at the water budget |
| Future supply | A − R |

Both fixed fees are owed even at zero use. A negative cap means no diversion is feasible. The model requires positive energy intensity, energy conversion, electricity price and both volumetric prices. Rates can rise or fall at the breakpoint.

With a nonnegative cap, total need **N** and delivery fraction **e**, the smallest achievable shortage is **max(0, N − eU)**. The proof allows an arbitrary finite nonempty set of farms with nonnegative needs and unrestricted sharing. At positive total need, proportional allocation attains the bound. This does not account for pipe capacities, farm-specific losses or allocation rights.

### A boundary that changes the decision

Two farms need three and five units. The delivery fraction is 4/5. The district has 15 units available, with an allotment of 12. Each diverted unit takes 60 energy units and the quota is 660. Electricity costs one fixed plus two per diverted unit. The water contract costs three fixed, one per unit through eight, and two thereafter. Its budget is 15. The calendar above starts tomorrow with one stress unit.

| Capacity | Electricity budget | Result |
| ---: | ---: | --- |
| 12 | 21 | Divert 10, deliver 8 and retain 5. Both farms can be served. |
| 12 | 19 | Divert at most 9. The unavoidable shortage is 4/5. |
| 11 | Any | No feasible plan preserves all future deliveries. |

Tracking only totals can hide a second source of shortage. [The allocation identity](../AgriLib/WaterDistribution.lean) says the avoidable part equals the smaller of summed farm deficits and summed farm excesses. Misdirecting a unit adds two units to absolute error.

## Reproduce the evidence

The [public record](proof-receipts.d/irrigation.json) distinguishes reusable results from numerical regression theorems. Its CI run checks the source and test modules at the specified revision, reports each theorem's axioms and runs a fresh kernel replay of the shared import closure. The original seed manifest is a historical list.

```sh
lake exe cache get
lake build AgriLibTest.Irrigation
python3 audit/check_water.py
node docs/test_reservoir.js
node docs/test_water_plan.js
```

The browser test compares the integer-litre implementation against direct enumeration on 28,000 calendar and budget pairs. The independent station test compares forward simulation and allocation enumeration with the formula on 890,568 input combinations using the four-date example. It also checks 35,100 two-farm allocations. These finite tests supplement the proofs over real volumes. The data are illustrative.

Developed with OpenAI Codex assistance. Original documentation and sample data are CC0-1.0.
