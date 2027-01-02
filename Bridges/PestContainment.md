# Hold a pest at the damage threshold, or kill all you can

A pesticide kills most pests in a field and leaves the resistant ones. Killing everything at once gives those the field to themselves. Spraying only as much as needed to stay at the damage threshold keeps the others there as competitors. `PestContainment.lean` says how many days each way protects the crop. Prepared with Claude assistance.

It uses `CancerLib.Resistance`, where the same comparison is proved for tumours. AgriLib's default build gets no new dependency.

## Statement

The field can carry C pests and the crop stands up to K of them, with K < C. With x pests in total, each kind grows at the rate r (1 − x/C). At the start R₀ pests are resistant. Spraying chooses the total on every day, anywhere from the resistant pests alone up to K.

* `season_iff`. Some spraying plan keeps the field at or below K for S days **exactly when S ≤ log(K/R₀) / (r (1 − K/C))**. Keeping the field at the threshold is such a plan (`heldAtThreshold`).
* `killAll_le`. If all susceptible pests are killed at once, the field stays at or below K for at most **log(K (C − R₀) / (R₀ (C − K))) / r** days.
* `heldBelow_time`. The time for a field kept at a lower level L for as long as the resistant pests fit under it. No plan that never goes below L fills the threshold with resistant pests sooner.

## Worked example

The field carries 1000 pests, the threshold is 500, one pest is resistant and the growth rate is a tenth per day (`season_120`).

| Plan | Days at or below the threshold |
|---|---|
| Keep the field at 500 | 124 |
| Keep the field at 250 | 85 |
| Kill all susceptible pests at once | 69 |

A season of 120 days works at the threshold, and killing everything fails within 70 days. The numbers are made up. The gain comes from crowding: when the threshold is far below what the field can carry, the three numbers are almost the same.

## Limits

* One closed field. Susceptible pests that fly in from refuges, mating between kinds, a cost of resistance and pests that turn resistant during the season are left out.
* Spraying is assumed to set the total exactly and at once. Spray intervals, counting errors and rules on the label are left out.
* Holding at the threshold needs that the threshold is right. Damage below it counts as none.
* No claim about any real pest or product. This is not a spraying recommendation.

The comparison is due to Y. Viossat and R. Noble, [A theoretical analysis of tumour containment](https://pubmed.ncbi.nlm.nih.gov/33846605/) (2021). That containment may delay resistance in pests and weeds too is discussed by [Muniz-Jr and coauthors](https://doi.org/10.1101/2023.06.16.545263). What this file adds is the exact season length and the closed formulas for logistic growth, which follow from that comparison.

## Reproduction

```sh
lake exe cache get
git clone https://github.com/Svyable/CancerLib .cancer
git -C .cancer checkout 82aabce76846619ebc8591f57d1104b22817a56e
lake env bash Bridges/check-pest.sh .cancer
python3 -I Bridges/check-pest.py
```

The script compiles the bridge with warnings as errors, withdraws each of four CancerLib theorems it uses and requires the unchanged bridge to fail on the missing name, withdraws an unrelated theorem and requires it to pass, restores the donor, breaks eight statements on purpose, audits the axioms of every declaration and replays the bridge in a fresh kernel. The Python check follows 600 random spraying plans in 150 fields and compares them with the formulas.
