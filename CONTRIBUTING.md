# Contributing

Welcome! AgriLib aims to make mathematical models of agriculture trustworthy and reusable.

## Workflow

1. Search existing AgriLib, Mathlib, and MathEconLib definitions before proposing a new abstraction.
2. Open an issue for a substantial new mathematical interface. Include the decision problem, precise scope, and reusable theorem target.
3. Add a focused Lean module, its import, and a concrete test or counterexample.
4. Run `lake build`, use `#print axioms` for new public theorems, and replay the core module with `lake env leanchecker -v Your.Module`.
5. Submit a small PR with the theorem, key assumptions and why the result matters. Disclose applicable tool assistance and credit source mathematics.

Use standard Lean axioms only; do not submit `sorry`, `admit`, or custom axioms as a proved result. Label computational tests separately from kernel proofs. Prefer existing shared interfaces, and avoid implying that proposed upstream dependencies are merged.

## Suggested first contributions

- A counterexample to the minimum-only stock criterion when nutrient upper limits are imposed.
- Finite stock conservation and spoilage across harvest seasons.
- An import-compatible adapter relating a physical certificate to a future general LP module.

## 100-task seed program

Choose a task from the [community catalog](https://svyable.github.io/AgriLib/tasks/) or [task manifest](docs/tasks.json). Every task points to one actual Lean definition, supplies a proposed statement with conditions, a regression and acceptance gates. Task status `open` means the follow-up theorem has not yet been accepted; the existing definition is a model, not a proof of that statement. Use `python3 docs/check_tasks.py` to check IDs, links and the declaration inventory. Do not mark a task solved without exact verification and review.
