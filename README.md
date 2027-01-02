# AgriLib

An open Lean 4 library for the mathematical foundations of agriculture, food systems, and resource allocation.

[Project website](https://svyable.github.io/AgriLib/) · [Build status](https://github.com/Svyable/AgriLib/actions/workflows/lean.yml) · [LibLicense](LIBLICENSE.md)

## Find a result

[Search the catalog](https://svyable.github.io/AgriLib/#catalog) by farm decision, Lean declaration, module or task ID. Each result links to the relevant source revision. Open its evidence panel for the statement, axiom dependencies and verification run. [The JSON inventory](https://svyable.github.io/AgriLib/catalog.json) separates theorems in the library, regression proofs, and definitions.

| Decision | What the model can establish | Explore |
| --- | --- | --- |
| Establish a stand | Least seed quantity that achieves a target expected stand across a specified range of germination and conditional survival | [Seed Desk](https://svyable.github.io/AgriLib/seed.html) |
| Deliver a marketable harvest | Feasibility and least input for separate parcel contracts, after grading and loss | [Yield Desk](https://svyable.github.io/AgriLib/yield.html) |
| Allocate water | Pump, electricity, budget and delivery constraints | [Irrigation plan](docs/irrigation.md) |
| Share canal water | How much total harvest a fair delivery can cost when a canal cannot serve everyone, and when no fair delivery exists | [Fair canal water](Bridges/FairWater.md) |
| Spray against a resistant pest | How many days a field stays at or below the damage threshold when it is held there, and when everything that can be killed is killed at once | [Pest containment](Bridges/PestContainment.md) |
| Plant whole fields | How little margin is lost by not splitting fields under several limits, with resource prices that prove it | [Whole fields](Bridges/WholeFields.md) |
| Share one well | The one pumping plan that no farm wants to leave, and the least pipe friction that keeps all farms pumping on every schedule | [Shared well](Bridges/SharedWell.md) |
| Survey a lift with blunders | How many sights repair a misread staff, how well the lift and the pumping energy are then known, and the margin for approving a pump safely | [Surveyed lift](Bridges/SurveyedLift.md) |
| Lay out a strip trial | Which orders of strips cancel a soil trend, how well the gain of a variety is then known, and how much land to move to it | [Strip trial](Bridges/StripTrial.md) |
| Place soil moisture probes | The fewest probes that let you water every dry spot and no full one, when a few may be broken, along a row or around a pivot | [Field probes](Bridges/FieldProbes.md) |
| Withstand dry dates | Minimum opening stock and storage capacity | [Reservoir Desk](https://svyable.github.io/AgriLib/reservoir.html) |
| Fund a crop forecast | Cost of additional reports, credit constraints and risk | [Report Budget](https://svyable.github.io/AgriLib/report-budget.html) |
| Cover minimum nutrition | Feasibility, a lower bound on repair cost and an attaining example | [Nutrition explorer](https://svyable.github.io/AgriLib/#explore) |

Lean checks the mathematics under stated hypotheses. Field measurements, parameter estimation, and the suitability of a curve for a particular crop need separate evidence. The interactive examples use hypothetical values.

## From sowing to a sales target

**Stand establishment.** In the [worked stand example](AgriLibTest/SoilEstablishment.lean), the target is 200 expected plants. At 80% germination alone the calculation gives 250 seeds. If survival after germination can fall to 50%, the least robust amount is 500. At both lower endpoints 499 seeds fall short. The [general result](AgriLib/SoilEstablishment.lean) permits every pair of rates in the given rectangle. It is an expected-count guarantee with divisible seed quantities. The browser separately rounds up for whole seeds. Run the Seed Desk test with Node on docs/test_seed.js to check both sides of the integer threshold.

**Marketable yield.** In the [five-hectare example](AgriLibTest/HarvestPlan.lean), 80% passes grade and 90% of that survives handling. A target of 21.6 tonnes requires gross yield of 6 tonnes per hectare. The assumed response is 10f/(4+f), with additional yield ceilings of 7 and 8. At f = 4, the saleable harvest is 18 tonnes. The minimum rate is f = 6, or 30 total input units. No finite rate can reach a gross yield of 10.

[HarvestPlan](AgriLib/HarvestPlan.lean) proves the budget threshold for any finite family of separate contracts. For each parcel divide its target by area, grade fraction and retained fraction to get gross yield y. With positive potential P, positive half-saturation H and positive conversion, y must fit both ceilings and satisfy y < P. The minimum total input is the sum of area × H × y / (P − y). Surplus on one parcel cannot satisfy a different contract in this model.

Run `node docs/test_yield.js` to check the browser arithmetic against direct forward calculations, including ties, total loss and the strict asymptote.

## [Reservoir Desk](https://svyable.github.io/AgriLib/reservoir.html)

Plan a season with a limited number or total cost of dry dates. [The offline calculator](docs/reservoir.html) separates minimum starting stock from minimum storage capacity. It returns the dates behind both limits, simulates daily spill and shortages, and exports a JSON record in integer litres. The [Lean model](https://github.com/Svyable/AgriLib/pull/42) treats water as divisible and permits free spill after each date's flows. Use hypothetical or locally validated inputs.

[Follow the worked irrigation plan](docs/irrigation.md) from today’s pump and tariff limits to the least farm shortage compatible with all later draws. The [irrigation verification record](docs/proof-receipts.d/irrigation.json) identifies 58 reusable results and 30 regression theorems, with historical source locations and axiom reports.

Run `node docs/test_reservoir.js` to compare the browser calculation with direct enumeration of affordable weather histories. These are independent numerical tests of the implementation.

## Finite nutrition and usable supply

For a finite collection of foods with nonnegative nutrient yields, let `A` denote the nutrient matrix, `r` the minimum requirements, `u` usable stocks, and `x` a divisible basket. The constraints are

- 0 ≤ x ≤ u,
- Ax ≥ r.

The exact physical feasibility criterion is **Au ≥ r**. A missing nutrient supplies a proof that no basket can meet these constraints. When additional nonnegative supplies are possible, a bound on their nutrient yield per unit cost supplies a certified lower bound on any restoration budget.

The two-food regression proves that one required nutrient is initially short by one unit; every adequate repair costs at least four illustrative cost units, and a concrete repair reaches that bound.

| File | Role |
| --- | --- |
| [AgriLib/Nutrition.lean](AgriLib/Nutrition.lean) | Five reusable mathematical theorems |
| [AgriLibTest/Nutrition.lean](AgriLibTest/Nutrition.lean) | Checked two-food shortage, cost certificate, and attaining repair |
| [docs](docs) | Project site and illustrative certificate explorer |

These results concern nonnegative yields, minimum-only nutrient requirements, nonnegative stocks, and independent stock limits. They are not clinical nutritional recommendations, nor a calibrated model of a real community.

## Community tasks

The ten domain modules supply 100 explicit definitions in soil and crop establishment, seasons and storage, irrigation, nutrition, farm finance, risk, yield, production, logistics and cooperative affordability. The original follow-up mathematical statements are proposals, not asserted as theorems by the manifest. It is not a live claim/completion tracker: check current issues, PRs and source before starting. The inventory has 42 starter, 44 intermediate and 14 advanced entries. Browse the [community task catalog](https://svyable.github.io/AgriLib/tasks/) and [machine-readable task manifest](docs/tasks.json). Run `python3 docs/check_tasks.py` to confirm exact declaration-to-task correspondence.

## Reproduce the checks

[The full audit](docs/library-audit.json) records a proof revision, workflow run, configuration and module hashes, and the exact axiom set for each catalog entry. [Its digest](docs/library-audit.sha256) must match the FULL AUDIT line in that run. The audit covers public, named theorem, lemma and def entries detected by [the scanner](docs/lean_inventory.py) in AgriLib and AgriLibTest. Structures, private helpers and anonymous examples are outside these counts. Lean also checks imported project code during replay.

To reproduce the historical verification, check out the proofCommit from the JSON in a clean clone before building. For the current tree use the commands below.

Requires Lean 4.36.0 and the pinned Mathlib revision. Install [Lean](https://lean-lang.org/lean4/doc/setup.html), then:

```sh
git clone https://github.com/Svyable/AgriLib.git
cd AgriLib
lake exe cache get
lake build
python3 audit/test_library.py
python3 audit/library.py --output /tmp/agrilib-audit.json
```

The audit runs named axiom checks and a fresh kernel replay of AgriLibTest. Local runs record a zero workflow ID. Compare declaration names, axiom sets and dependency hashes when replaying the same revision.

Read the [contribution guide](CONTRIBUTING.md) for the claim-first convention, worked examples, targeted cache, warning-fatal audit and fresh-replay commands. Field professionals can start from the [Lightcone Field Desk](https://svyable.github.io/lightcone/libs/field/) without Lean. Start with a narrow statement and show the economic interpretation, assumptions, and a sharp or falsifying example. Use existing Mathlib definitions, keep files modular, and distinguish a proof from a numerical experiment. CI independently checks the imports and named theorem axioms.

## Reuse and extensions

A useful contribution starts with an assumption that changes an answer. Examples include correlated losses across parcels, a shared sales contract that permits substitution between farms, or integer seed packets. State the new constraint, prove how it changes the existing threshold and exhibit a case where the old answer fails.

A related upstream research program exists in [MathEconLib](https://github.com/matheconlib/matheconlib) (e.g. [diet feasibility and prices #1522](https://github.com/matheconlib/matheconlib/pull/1522), [supply repair #1557](https://github.com/matheconlib/matheconlib/pull/1557)). Consult each linked PR for its current status. The core dependency lock is in [lake-manifest.json](lake-manifest.json).

## License

We follow the [LibLicense covenant](LIBLICENSE.md): new source code is [0BSD](LICENSE), original documentation and illustrative data are [CC0-1.0](LICENSE-CC0.md), and third-party rights remain respected. The initial MIT grant is preserved in [LICENSE-MIT-INITIAL](LICENSE-MIT-INITIAL).
