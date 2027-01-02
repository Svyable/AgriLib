# How high the water must be lifted, when a survey has blunders

A pump lifts water from a source to a field, and a survey says how high. Good sights are off by a few centimetres at most. A blunder, such as a misread staff or a wrong turning point, can be off by a metre, and the notebook does not say which sight it was. `SurveyedLift.lean` says how many sights repair a blunder, how well the lift is then known, and how much margin a pump needs to be approved safely. Prepared with Claude assistance.

It uses AgriLib's own `pumpEnergy` and the theorems on networks with bad links in `WaveLib.Sampling.FaultyLinks`: a station is a point of the network and a sight is a link. AgriLib's default build gets no new dependency.

## Statement

A good sight is off by at most ε, and up to k sights may show anything.

* `no_lift_from_loop`. One closed loop through all stations **cannot repair a single blunder**, however many stations it has. The misclosure shows that something is wrong, not where.
* `exists_lift_of_three_routes`. Three routes from the source to the field that share no sight are enough for one blunder. The lift is then known within ε times the number of sights on the longest route.
* `isLeast_energyError`. With all pairs among n ≥ 2k + 2 stations sighted, the pumping energy is known within the energy of lifting the water by 2ε. No method does better, and the bound does not grow with k.
* `exists_approval_iff`. Take a rule that never approves a pump whose limit is below the true lift, and always approves one with at least the margin δ to spare. Such a rule exists **if and only if** the lift can be found within δ/2.
* `exists_approval_of_all_pairs_iff`, `four_stations`. With all pairs sighted that margin is exactly 4ε. For four stations, six sights within 50 mm and at most one blunder it is 200 mm.

## Worked example

Four stations: the source, the field and two others. The lift from the source to the field is carried along three routes, in millimetres.

| Route | Sights | Sum |
|---|---|---|
| Direct | 12 940 | 12 940 |
| Over the first station | 5 030 + 6 990 | 12 020 |
| Over the second station | 3 980 + 8 050 | 12 030 |

At most one route holds the blunder, so the middle value, 12 030, lies between the values of two good routes or is one itself. It is within 100 mm of the true lift. A pump is approved if its limit is at least 12 130 mm. A loop over the first station alone gives 12 940 against 12 020 and no way to choose.

## Limits

* The bounds are for the worst case. Random errors partly cancel, and least squares uses that; nothing is said about it here.
* k is the largest number of blunders to protect against. With more than that the result can be wrong without a warning.
* The lift is the height difference only, without pipe friction or drawdown. For ordinary levelling errors the energy at stake is small, and the use is in approvals: a suction limit, a pump's rated head, or a canal that has to run downhill.
* That the middle of three routes attains the bound is shown by the Python control and the argument above, not in Lean.
* The example's numbers are made up.

## Sources

Repeating a measurement along separate routes is old surveying practice. The statistical search for a single blunder in a levelling or geodetic network is due to W. Baarda, *A testing procedure for use in geodetic networks* (1968). What the file adds is the exact worst case, checked in Lean. The sources for the theorem on networks are named in `WaveLib/Sampling/FaultyLinks.lean`.

## Reproduction

```sh
python3 -I Bridges/check-lift.py
git clone https://github.com/Svyable/WaveLib .wavelib
cd .wavelib
git checkout a317ae177348bb714ddcb95ff476f9047585fbc0
lake update
lake exe cache get
lake build +WaveLib.Sampling.FaultyLinks
lake env bash ../Bridges/check-lift.sh ..
```

The script compiles the bridge with warnings as errors, withdraws each of three donor theorems and requires the unchanged bridge to fail on the missing name, withdraws an unrelated theorem and requires it to pass, restores the donor, breaks nine statements on purpose, audits the axioms of every declaration and replays the bridge in a fresh kernel. The Python control does not use the theorem: it searches pairs of fields that leave the same record, and plays the middle of separate routes against planted blunders.
