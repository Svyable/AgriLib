# Contributing

Welcome! AgriLib is an open Lean library for trustworthy, reusable agricultural mathematics. You can contribute a proof, an independent check, or a field example. The aim is a clear mathematical decision certificate, not a large PR or a claim of novelty.

## Pick your route

- **New to Lean:** [community task catalog](https://svyable.github.io/AgriLib/tasks/) → Starter. Start with one already-defined quantity and a small proof.
- **Lean practitioner:** choose an intermediate or advanced task, inspect existing Mathlib/MEL lemmas, and build a narrow downstream client rather than a parallel abstraction.
- **Agricultural, logistics or economics practitioner:** try the [nutrition explorer](https://svyable.github.io/AgriLib/#explore) or the [Lightcone Field Desk](https://svyable.github.io/lightcone/libs/field/). You do not need Lean to submit a worked decision example. Supply coherent units, the explicit assumptions, one small input table, expected output, and a boundary case. Use hypothetical, public or consented data only. A numerical illustration or field example is not a kernel-verified proof or operational assurance.

## Claim first; keep the claim advisory

The [100-seed manifest](docs/tasks.json) records original proposed proof targets. It is **not** a live availability or completion tracker. Its 42 starter, 44 intermediate and 14 advanced entries link to real definitions. A matching definition receipt checks the existing definition, not the follow-up theorem. A `source-only` inventory entry means there is no matching pinned receipt in the current catalog; it does not mean compilation failed or that the declaration is unproved. Consult exact-head CI and source provenance for later additions. A raw `open` seed label is not evidence that the work is unclaimed or unsolved.

1. Find a seed ID or a clearly scoped practical application.
2. Search [open and closed issues](https://github.com/Svyable/AgriLib/issues?q=), [open and closed PRs](https://github.com/Svyable/AgriLib/pulls?q=), and the current source for **both ID and declaration name**. In particular, check [#4](https://github.com/Svyable/AgriLib/pull/4) for A013 storage, [#6–#8](https://github.com/Svyable/AgriLib/pulls) for sharing and warnings, and [#9](https://github.com/Svyable/AgriLib/pull/9) for lossy delivery and dated liquidity. These links identify related work, not current merge status.
3. If another contributor is active, ask whether a test or a complementary theorem helps; don't start a competing proof. For a small unclaimed leaf, a short issue comment **on an existing relevant issue** or a draft PR with the task ID is enough. Avoid opening one issue per seed merely to claim it. A claim is a courtesy signal, not an exclusive reservation or permission gate; release it if plans change.
4. Substantial shared representations or new dependencies should have a scoped design issue before code, with the intended theorem, assumptions, canonical existing API, and real application. Reuse native Mathlib, MEL or AgriLib instead of duplicating definitions.

### Start from a checked example

Search [the catalog](https://svyable.github.io/AgriLib/#catalog) by seed ID. The tasks page links each target to related source theorems and regression examples separately. Read the hypotheses in the original Lean file before reusing the conclusion.

| Worked example | A question to extend it |
| --- | --- |
| [A001 · Bulk density](AgriLib/SoilEstablishment.lean) | Can a volume interval with positive lower endpoint supply sharp bounds on density? |
| [A007 and A008 · Established stand](AgriLibTest/SoilEstablishment.lean) | What is the least integer number of whole seed packets? |
| [A062 · Yield response](AgriLib/YieldResponse.lean) | What if the half-saturation parameter is known only to lie in an interval? |
| [A065 · Harvest contracts](AgriLib/HarvestPlan.lean) | How does the answer change when two parcels can satisfy a single joint order? |

## Develop and verify

Use Lean 4.36.0 from the pinned `lean-toolchain` and the committed Mathlib lock. Install [Lean](https://lean-lang.org/lean4/doc/setup.html), clone this project, and create an isolated branch. Do not regenerate the dependency lock just to prove a leaf.

```sh
git clone https://github.com/Svyable/AgriLib.git
cd AgriLib
git switch -c density-interval
lake env lean --version
# A001 imports these four Mathlib modules; fetch this narrow cache.
lake exe cache get Mathlib.Basic.Real.Basic Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Data.Finset.Lattice.Fold Mathlib.Data.Fintype.Basic
lake build AgriLib.SoilCrops
lake env lean -DwarningAsError=true AgriLib/SoilCrops.lean
lake env leanchecker --fresh -v AgriLib.SoilCrops
```

This checks the seed definitions. For the existing proofs, also build AgriLibTest.SoilEstablishment and inspect [the source](AgriLib/SoilEstablishment.lean) and [examples](AgriLibTest/SoilEstablishment.lean). For your contribution, add a small theorem module and its public import, a regression or counterexample in `AgriLibTest`, and use the corresponding module names in the commands. Fetch any extra Mathlib imports required by your new proof. Compile both source and test warning-fatal; use `#print axioms Your.Namespace.theorem` in a separate importing audit. Only standard axioms `propext`, `Classical.choice`, and `Quot.sound` are allowed. No `sorry`, `admit`, or custom axioms in certified code.

Independently replay source and test with `lake env leanchecker -v Your.Module`. For module roots that also have a directory of child modules, use `lake env leanchecker --fresh -v Your.Module` (e.g. SoilCrops and Logistics). The fresh environment preserves the gate rather than skipping a module. Do not ignore exit failures. Check exact published head CI and record the proof commit, declaration names, assumptions and replay results. An example's numerical test alone is not a theorem.

For docs-only changes, no Lean rebuild is needed:

```sh
python3 docs/check_tasks.py
python3 docs/check_manifest.py
python3 docs/check_site.py
python3 docs/test_generator.py
python3 docs/generate_catalog.py --output /tmp/agrilib-catalog.json
node docs/test_site.js /tmp/agrilib-catalog.json
node docs/test_tasks.js /tmp/agrilib-catalog.json docs/tasks.json
```

## Publish evidence after verification

1. Import each new module from the appropriate umbrella. The verification workflow checks that every project file is reachable from AgriLibTest, examines every named catalog entry with Lean and replays the combined project in a fresh kernel. A declaration docstring beginning with an existing task ID such as A007 supplies a link to its original question.
2. Run a local audit after building, using the commands in [README](README.md). For hosted evidence wait for a successful Lean verification run on the exact proof revision. The log prints a SHA-256 digest of the JSON uploaded as the library-audit artifact.
3. In a full checkout containing the audited revision, use the GitHub CLI and the numeric workflow ID to refresh the public record. This command updates only the audit JSON and its digest. It checks the hosted run, digest and historical project sources before writing.

~~~sh
python3 docs/import_audit.py RUN_ID
python3 docs/check_manifest.py
python3 docs/test_generator.py
node docs/test_seed.js
node docs/test_yield.js
node docs/test_reservoir.js
~~~

Review the two changed evidence files in a follow-up docs PR. The catalog preserves earlier independent records, counts each declaration once and withdraws the full replay match from changed modules and their transitive clients. A changed toolchain, dependency lock or audit configuration invalidates the entire full replay match. Use the proof revision and fully qualified Lean name when citing a result.

## Submit one focused contribution

Use the task ID and a descriptive title. Include the native declaration reused, the proposed mathematical statement, conditions, what the regression proves, exact source/replay/CI evidence, relevant active work, and source credit/tool-assistance disclosure. Keep unrelated changes separate. Distinguish proof, exact arithmetic testing, numerical illustration and empirical measurement. Do not mark a follow-up as accepted or claim the task is solved from a definition receipt. Maintain the existing 0BSD code / CC0 original documentation terms and preserve third-party notices.
