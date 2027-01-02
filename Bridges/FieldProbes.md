# How many soil moisture probes it takes to water only where it is needed

A grower reads soil moisture at a few spots and decides which spots to irrigate. Between the probes the water in the root zone is not known, and a probe can break without anyone noticing. `FieldProbes.lean` gives the exact fewest probes for which the decision can still be right everywhere, and where to put them. Prepared with Claude assistance.

It uses AgriLib's own `rootWaterCapacity` and the theorems on spacing sensors in `WaveLib.Recovery.SensorSpacing`. AgriLib's default build gets no new dependency.

## Statement

Water in the root zone changes by at most L per metre along a row, or around the wheel track of a centre pivot. Probes are right within e, and up to k of them may show anything. Each spot gets an irrigation of depth A or none. A good rule waters every spot with less than the trigger w, and waters no spot where the root zone would then hold more than c. The room is c − A − w.

* `exists_goodRule_iff`. Such a rule exists **if and only if** the probes give the water at every spot within half of the room. So deciding right is not easier than mapping the field.
* `isLeast_probes_row`. A row of length T takes exactly (2k + 1)⌈LT / (c − A − w − 2e)⌉ probes. Putting 2k + 1 of them at each place is as good as any layout.
* `isLeast_probes_circle`. Around a circle of length T it takes ⌈(2k + 1)LT / (c − A − w − 2e)⌉, evenly spaced. That can be fewer.
* `no_goodRule`. With a room of 2e no number of probes on a row is enough. A smaller irrigation leaves more room.

## Worked example

Roots 600 mm deep in a soil that holds 15% by volume at wilting and 30% at field capacity store 90 mm (`capacity_example`). Spots below 45 mm should get 25 mm. That leaves a room of 90 − 25 − 45 = 20 mm. Probes are right within 4 mm, and the water changes by at most 0.3 mm per metre, so one place covers (20 − 8) / 0.3 = 40 m.

A row of 330 m needs 9 places, and 27 probes if one may be broken (`row_example`). Around a circle of 330 m it takes 25 (`circle_example`). On the row 25 evenly spaced probes are not enough, because the two ends are seen from one side only.

## Limits

* L must be known. A gravel patch with a sharp edge breaks the assumption, and so does a blocked emitter.
* The bounds are for the worst case, and a broken probe may show anything. If probes fail in a known way, such as reading zero, fewer are enough.
* The row and the circle are lines. Whole fields in two dimensions are covered by `exists_goodRule_iff`, but not by the counts.
* The example's numbers are made up.

## Sources

Combining sensors of which some are wrong goes back to K. Marzullo, *Tolerating failures of continuous-valued sensors*, ACM Trans. Comput. Syst. 8 (1990). Layouts as coverings are in A. G. Sukharev, *Minimax models in the theory of numerical methods* (1992). On sensors that fail at random along a line see P. Frasca, F. Garin, B. Gerencsér and J. M. Hendrickx, arXiv 1404.7711. We did not find the exact counts in our search; that is not a claim that they are new.

## Reproduction

```sh
python3 -I Bridges/check-probes.py
git clone https://github.com/Svyable/WaveLib .wavelib
cd .wavelib
git checkout 909ba8638bcc6b0a93e657b04f83748385a45f5a
lake update
lake exe cache get
lake build +WaveLib.Recovery.SensorSpacing
lake env bash ../Bridges/check-probes.sh ..
```

The script compiles the bridge with warnings as errors, withdraws each of two donor theorems and requires the unchanged bridge to fail on the missing name, withdraws an unrelated theorem and requires it to pass, restores the donor, breaks 10 statements on purpose, audits the axioms of every declaration and replays the bridge in a fresh kernel. The Python control does not use the theorem: for 280 layouts it lists every field and every set of readings and asks whether any rule can be right.
