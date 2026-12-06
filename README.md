# lean4-hamiltonian

A self-contained, zero-`sorry`, zero-external-dependency **Lean 4** formalization of the classical 1952–1976 Hamiltonian degree-condition hierarchy:

$$\text{Dirac (1952)} \subset \text{Ore (1960)} \subset \text{Pósa (1962)} \subset \text{Chvátal (1972)} \subset \text{Bondy–Chvátal (1976)}$$

## Formalized Theorems

| Theorem | Lean Identifier | Module | Axioms |
| :--- | :--- | :--- | :--- |
| Bondy–Chvátal Closure Step (1976) | `Hamiltonian.bondy_chvatal_step` | `Hamiltonian/BondyChvatal.lean` | `propext, Classical.choice, Quot.sound` |
| Ore's Theorem (1960) | `Hamiltonian.ore_theorem` | `Hamiltonian/OreDirac.lean` | `propext, Classical.choice, Quot.sound` |
| Dirac's Theorem (1952) | `Hamiltonian.dirac_theorem` | `Hamiltonian/OreDirac.lean` | `propext, Classical.choice, Quot.sound` |
| Closure Existence | `Hamiltonian.SimpleGraph.closure_exists` | `Hamiltonian/Closure.lean` | `propext, Classical.choice, Quot.sound` |
| **Closure Uniqueness (Order Independence)** | `Hamiltonian.SimpleGraph.closure_unique` | `Hamiltonian/Closure.lean` | **`propext, Quot.sound`** (no `Classical.choice`!) |
| Bondy–Chvátal Theorem (1976) | `Hamiltonian.SimpleGraph.bondy_chvatal_theorem` | `Hamiltonian/Closure.lean` | `propext, Classical.choice, Quot.sound` |
| Chvátal's Degree-Sequence Theorem (1972) | `Hamiltonian.SimpleGraph.chvatal_theorem` | `Hamiltonian/ChvatalPosa.lean` | `propext, Classical.choice, Quot.sound` |
| Pósa's Exact Original Theorem (1962) | `Hamiltonian.SimpleGraph.posa_1962_theorem` | `Hamiltonian/ChvatalPosa.lean` | `propext, Classical.choice, Quot.sound` |
| Pósa's Strict Textbook Variant | `Hamiltonian.SimpleGraph.posa_theorem` | `Hamiltonian/ChvatalPosa.lean` | `propext, Classical.choice, Quot.sound` |

## Reproducibility & Verification

Requires Lean 4 (`leanprover/lean4:v4.33.1`, specified in `lean-toolchain`). No Mathlib download is required.

```bash
lake build
lake env lean VerifyAxioms.lean
```

Expected result: 9/9 build jobs succeed with zero warnings and zero `sorryAx`.

## Manuscript

The accompanying LaTeX Proof Pearl manuscript is located in `paper/main.tex` with bibliography `paper/references.bib`.

## License

MIT License (see `LICENSE`).
