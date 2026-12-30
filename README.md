# AgriLib

An open Lean 4 library for the mathematical foundations of agriculture, food systems, and resource allocation.

[Project website](https://svyable.github.io/AgriLib/) · [Build status](https://github.com/Svyable/AgriLib/actions/workflows/lean.yml) · [LibLicense](LIBLICENSE.md)

## [Reservoir Desk](https://svyable.github.io/AgriLib/reservoir.html)

Plan a season with a limited number or total cost of dry dates. [The offline calculator](docs/reservoir.html) separates minimum starting stock from minimum storage capacity. It returns the dates behind both limits, simulates daily spill and shortages, and exports a JSON record in integer litres. The [Lean model](https://github.com/Svyable/AgriLib/pull/42) treats water as divisible and permits free spill after each date's flows. Use hypothetical or locally validated inputs.

[Follow the worked irrigation plan](docs/irrigation.md) from today’s pump and tariff limits to the least farm shortage compatible with all later draws. The [irrigation verification record](docs/proof-receipts.d/irrigation.json) identifies 58 reusable results and 30 regression theorems, with historical source locations and axiom reports.

Run `node docs/test_reservoir.js` to compare the browser calculation with direct enumeration of affordable weather histories. These are independent numerical tests of the implementation.

## First verified module: finite nutrition and usable supply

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

## Community seed: 100 definitions and 100 original proof targets

The ten new domain modules supply 100 explicit definitions in soil and crop establishment, seasons and storage, irrigation, nutrition, farm finance, risk, yield, production, logistics and cooperative affordability. The original follow-up mathematical statements are proposals, not asserted as theorems by the manifest. It is not a live claim/completion tracker: check current issues, PRs and source before starting. The inventory has 42 starter, 44 intermediate and 14 advanced entries. Browse the [community task catalog](https://svyable.github.io/AgriLib/tasks/) and [machine-readable task manifest](docs/tasks.json). Run `python3 docs/check_tasks.py` to confirm exact declaration-to-task correspondence.

## Start contributing

Requires Lean 4.36.0 and the pinned Mathlib revision. Install [Lean](https://lean-lang.org/lean4/doc/setup.html), then:

```sh
git clone https://github.com/Svyable/AgriLib.git
cd AgriLib
lake exe cache get
lake build
lake env leanchecker -v AgriLib.Nutrition
lake env leanchecker -v AgriLibTest.Nutrition
```

Read the [contribution guide](CONTRIBUTING.md) for the claim-first convention, four beginner/intermediate starting points, targeted cache, warning-fatal audit and fresh-replay commands. Field professionals can start from the [Lightcone Field Desk](https://svyable.github.io/lightcone/libs/field/) without Lean. Start with a narrow statement and show the economic interpretation, assumptions, and a sharp or falsifying example. Use existing Mathlib definitions, keep files modular, and distinguish a proof from a numerical experiment. CI independently checks the imports and named theorem axioms.

## Roadmap

1. **Nutrition:** physical feasibility and sharp supply certificates (starter module).
2. **Seasonality:** storage, spoilage, and time-dependent stocks.
3. **Production:** land, water, labor, energy, and agricultural output.
4. **Farm finance:** seasonal liquidity and procurement limits.
5. **Distribution:** transportation constraints and shared infrastructure.
6. **Integration:** use MathEconLib's native optimization/economic interfaces as they become available in released dependencies, rather than duplicating its general-purpose LP or Bellman machinery.

A related upstream research program exists in [MathEconLib](https://github.com/matheconlib/matheconlib) (e.g. [diet feasibility and prices #1522](https://github.com/matheconlib/matheconlib/pull/1522), [supply repair #1557](https://github.com/matheconlib/matheconlib/pull/1557)). These are contextual references and **not dependencies of this starter**; consult each linked PR for its actual current status.

## License

We follow the [LibLicense covenant](LIBLICENSE.md): new source code is [0BSD](LICENSE), original documentation and illustrative data are [CC0-1.0](LICENSE-CC0.md), and third-party rights remain respected. The initial MIT grant is preserved in [LICENSE-MIT-INITIAL](LICENSE-MIT-INITIAL).
