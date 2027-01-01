# Plant whole fields, and know what it costs

A field is planted or left out. A linear plan may say "plant three quarters of it". `WholeFields.lean` bounds what is lost by planting only whole fields when water, labour, machinery and other resources are limited, and gives prices that prove it. Prepared with Claude assistance.

It uses AgriLib's own `productionFeasible` and `contributionMargin`, and the selection theorem `EnergyLib.PriceCertificate`. AgriLib's default build gets no new dependency.

## Statement

Every field needs nonnegative amounts of each resource and earns at most V > 0. There are m limited resources.

* `margin_le_shadowBound`. Put a price ≥ 0 on each resource. The price of all limits plus what each field earns beyond the price of its inputs bounds the margin of **every** plan, split or whole.
* `exists_whole_plan`. Some plan of whole fields and some prices prove that it earns within **m·V** of every plan that may split fields. The number of fields does not enter.
* `whole_plan_near_target`. If a split plan earns R, whole fields earn more than R − m·V. With two resources and no field worth more than 1% of R, that is over 98% of R.

## Worked example

`four_fields`, money in hundreds of dollars:

| | Field 1 | Field 2 | Field 3 | Field 4 | Limit | Price |
|---|---|---|---|---|---|---|
| Sale less cost | 20 − 7 = 13 | 12 − 7 = 5 | 15 − 8 = 7 | 9 − 5 = 4 | | |
| Water, 1000 m³ | 2 | 4 | 5 | 4 | 12 | 1/2 |
| Labour, days | 9 | 6 | 3 | 4 | 18 | 1/2 |

The best split plan grows half of field 2 and three quarters of field 4 and earns 25.5. The prices prove that nothing beats it: 6 + 9 for the limits, and 7.5 and 3 for fields 1 and 3. Fields 1 to 3 planted whole earn 25, and no whole plan earns more.

## Limits

* Margins, needs and limits are known. Prices, yields and weather are not modelled here.
* Fields do not affect each other: no rotation rules, shared set-up costs or fields that supply water to others. With a negative need the guarantee fails, as `EnergyLib.PriceCertificate.unlocking_has_no_constant` shows.
* The guarantee says little for a farm with a few large fields. The bound for a given farm is often much tighter.

Dropping the partly done entries of a basic solution is classical (Dantzig; Lemma 3 and Corollary 4 of D. Pritchard, [arXiv:1005.3324](https://arxiv.org/abs/1005.3324)). What this file adds is the use on AgriLib's production model.

## Reproduction

```sh
lake exe cache get
lake build AgriLib.Production AgriLib.FarmFinance
git clone https://github.com/Svyable/EnergyLib .energy
git -C .energy checkout a39ca4a73ca9b8eaa97ad9dd4adef1a1e736044f
lake env bash Bridges/check-fields.sh .energy
python3 -I Bridges/check-fields.py .energy
```

The script compiles the bridge with warnings as errors, withdraws each of the two EnergyLib theorems it uses and requires the unchanged bridge to fail on the missing name, withdraws an unrelated theorem and requires it to pass, restores the donor, breaks seven statements on purpose, audits the axioms of every declaration and replays the bridge in a fresh kernel.
