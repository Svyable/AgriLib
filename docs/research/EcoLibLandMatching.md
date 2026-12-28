# EcoLib → AgriLib: least matching land, labor and capital

**Status: source-inspected candidate; verification pending.** Do not infer Lean compilation or project approval from this branch. A normal native PR workflow runs the source/test, 25 named axiom checks and two independent target replays on the exact submitted head. Local executor recovery is deferred; no second cache fleet is launched.

## Provenance and scope

Mathematical donor: [EcoLib v0.37.0, P8 Land Equivalent Ratio](https://github.com/jdhart81/ecolib/blob/fb6de7a1eb28086769efd61b5428ddbc86bcb422/EcoLib/Foundations/P8LandEquivalentRatio.lean), pinned commit fb6de7a1eb28086769efd61b5428ddbc86bcb422, source blob 9e6fba19956042f135294e891a3242d2169b4ab2, `least_matching` and `canonical_matches` (Viridis research, jdhart81). The donor publishes its Lean source under Apache-2.0, uses Lean 4.28.0, and identifies land-equivalent ratio as classical (Mead and Willey 1980). This independently derives generalized area-scaled mathematics in a new AgriLib formulation and extends the economic model using native AgriLib definitions; no donor source/prose is vendored or dependency added. Original candidate source is 0BSD under LibLicense, donor rights unchanged. No mathematical novelty or empirical calibration claim.

Base c9a9690ac1c3abdc998851524cf5875a167c35a3, native `AgriLib.SoilCrops.landUseSlack` (SoilCrops blob 0362a7ab708ef49d1b1ef0d833063eff59f68305), `AgriLib.Production.inputRequirement`, `productionFeasible`, `fixedVariableCost`; existing AgriLib Mathlib pin 4.36.0. Live open PR search showed no open overlap; this extends the land-use accounting definition rather than duplicating A010 or A013 grain reserves.

## Intended results

For mixture area H≥0, sole yield M_i>0, mixture yield Y_i≥0, a sole allocation matches if a_i M_i≥H Y_i. Canonical a_i*=H Y_i/M_i has equality component by component. Every matching allocation is coordinatewise no smaller. Therefore total land, every nonnegative linear resource row and every nonnegative linear operating cost are minimized simultaneously. A full three-way feasibility test (land slack, simultaneous resource capacities, and operating budget including a supplied fixed cost) succeeds iff the exact canonical assignment passes all caps. Cost difference is precisely the weighted excess allocation. This is a fixed-input, linear, divisible resource accounting model, not a prediction of biological responses.

Illustrative independent example: sole yields (6,4), mixture yields (4,3) per hectare, H=1. Least sole areas (2/3,3/4), total 17/12. Per-area prices (9,8) + fixed cost2 gives 14; labor intensities (3,4) gives 5 hours. Land17/12, budget14 and labor5 attain all boundaries together. Reducing land to1, budget to13, or labor to4 individually makes matching infeasible even if other resources are ample. LER>1 does not prove cost advantage: if mixture costs16 the matching sole cost14 is smaller. Negative unit cost breaks the cost monotonicity condition.

## Independently checked arithmetic (not Lean verification)

Exact Python Fraction sweep of 19,683 two-crop systems: all sole yields 1..3, mixture yields and plot area 0..2, cost and labor coefficients 0..2. 177,147 matching alternative allocations on local half-unit grids, 98,415 cap checks (joint equality, below each cap, all above), no mismatch in coordinate minimum, cost identity, or feasibility criterion. This test corroborates the formulas, not the Lean source. No field data or recommendation.

## Required next gate

- `lake build AgriLibTest.SoilCrops.LandMatching` on pinned 4.36.0/Mathlib, then direct `lake env lean -DwarningAsError=true` source/test and importing audit alone.
- Re-run importing `docs/research/EcoLibLandMatchingAudit.lean` and inspect named declaration axioms (only propext, Classical.choice, Quot.sound allowed).
- Sequential independent `lake env leanchecker --verbose AgriLib.SoilCrops.LandMatching` and `lake env leanchecker --verbose AgriLibTest.SoilCrops.LandMatching`.
- Verify exact published blobs and update the receipt only after observed gates. A draft PR is a verification and review surface; not a claim that the theorem is proved.

AI-assisted candidate. No merge, external outreach, or verified-proof claim. Verification runs are reported only from their actual exact-head receipts.
