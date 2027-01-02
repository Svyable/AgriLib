# How to lay out a strip trial, and how much land to move to the winner

A farmer grows two varieties in strips side by side, weighs each strip and wants to know which to plant. The soil changes across the field, so a variety can look better only because it got the better side. `StripTrial.lean` says exactly which orders of strips remove that effect, how well the gain is then known, and how much land to give to each variety. Prepared with Claude assistance.

It uses AgriLib's own `rotationAverageYield` and the theorems on deciding from readings in `WaveLib.Recovery.Decision`. AgriLib's default build gets no new dependency.

## Statement

Across the field the soil adds an unknown polynomial of degree at most d in the position, with coefficients of any size: d = 0 is an even field, d = 1 a slope, d = 2 a slope and a bend. Each weighing is off by at most ε. The gain of variety A over B is the same everywhere.

* `isLeast_gainError_iff`. The gain is known within 2ε **if and only if** the field holds d + 2 strips that switch variety at every step from left to right. No layout does better than 2ε (`two_mul_le_of_recovers`), and more strips do not help.
* `exists_split_iff_switches`. With such a layout, and only then, the trial gives a split of the land whose average yield is within ε of the better variety's, whatever the soil, the gain and the weighing errors. A may cost c tonnes per hectare more.
* `exists_whole_iff_switches`. If all land must go to one variety, only a loss of at most 2ε can be promised.
* `switches_three`, `isLeast_two_blocks`, `no_bound_side_by_side`. On a slope A B A is enough. A A B B uses four strips and **doubles** the error to 4ε. A B says nothing about the gain.

## Worked example

Strips A, B, A of equal width yield 8.2, 8.5 and 9.4 t/ha, each within 0.1. The field slopes, and A costs 0.2 t/ha more.

The mean of the two A strips minus the B strip is 8.8 − 8.5 = 0.3 t/ha, and no slope can change that. So A is better by 0.3 t/ha within 0.2, before its extra cost, and by 0.1 after it. Then A may still be worse. The split is (0.1 + 0.2) / (2 · 0.2) = 3/4 of the land for A. It loses at most 0.075 t/ha against the better variety here, and at most 0.1 whatever the strips show. Without a split the loss can be 0.2, when the strips show no difference after the extra cost.

## Limits

* The bounds are for the worst case. Random errors partly cancel when a layout is repeated, and nothing is said about that here. This is why real trials use more strips.
* The trend must be a polynomial of a known degree. A wet patch under one strip is not covered.
* The gain is the same on all soils. A variety that does better only on good soil is not covered.
* That the splitting rule in the example attains the bound follows from `share_of_recovers` in the donor and is checked by the Python control.
* The example's numbers are made up.

## Sources

Systematic layouts that cancel a trend go back to D. R. Cox, *Some systematic experimental designs*, Biometrika 38 (1951), and were developed for factorial trials by H. Hill (1960) and C. Daniel and F. Wilcoxon (1966). On strips in farmers' fields see Z. Cao, A. Grose, J. Brown and S. Rakshit, arXiv 2206.09528. The split by worst-case regret is due to C. F. Manski (2007). We did not find the exact criterion on switching strips in our search; that is not a claim that it is new.

## Reproduction

```sh
python3 -I Bridges/check-strips.py
git clone https://github.com/Svyable/WaveLib .wavelib
cd .wavelib
git checkout da0da8e9f5eab0dfd6660f662bc35aed4cc20be4
lake update
lake exe cache get
lake build +WaveLib.Recovery.Decision
lake env bash ../Bridges/check-strips.sh ..
```

The script compiles the bridge with warnings as errors, withdraws each of two donor theorems and requires the unchanged bridge to fail on the missing name, withdraws an unrelated theorem and requires it to pass, restores the donor, breaks 11 statements on purpose, audits the axioms of every declaration and replays the bridge in a fresh kernel. The Python control does not use the theorem: it finds the best weights for 1,008 layouts by exact linear algebra, and plays A B A against planted soils, gains and errors.
