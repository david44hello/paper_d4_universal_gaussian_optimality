<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

**Partial formalization of version 1 of the paper.** This folder assembles two independently verified Lean 4 subprojects (`part1_fcc_layers/` and `part5_four_nine_torus/`) covering **Part I** and **Part V** of version 1 of the paper (9 compared declarations in total: 7 unconditional and 2 conditional on explicit typed hypotheses), with no custom axioms and no external computer checks assumed (all finite rational and Bernstein sign-test certificates used inside Parts I and V are verified directly inside the Lean 4 kernel). **Missing results:** **Parts II–IV and Parts VI–XI of version 1 of the paper (9 of the 11 parts) are not formalized in this folder.** Within Parts I and V, no proof step of those two parts is assumed, while cited external results (`BernsteinWidderHyp` for Part I's completely monotone corollary, and the three external inputs `GTheorem2`, `LocalTheorem`, and `KissingBound` for Part V Theorem 3) are passed as explicit typed theorem hypotheses and are not proved inside this folder. The unrestricted Torquato–Stillinger conjecture remains open mathematically.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked both subprojects' proofs (v4.37.1). | Passed (both subprojects) |
| nanoda | An independent proof checker verified the exported proofs of both subprojects. | Passed (both subprojects) |
| Comparator | The proved theorems in each subproject match its independent `RegistryChallenge.lean` statements (9 declarations total). | Passed (both subprojects) |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_d4_universal_gaussian_optimality/
<!-- LIVE-LINKS-END -->

# Gaussian Optimality of D4 at Every Rate in Cases of the Torquato–Stillinger (2008) Conjecture: FCC and Triangular Layers, Local Perturbations, Separated Defect Clusters, and Selected Checkerboard Tori

Theorem numbers as in version 1 of the paper.

Copyright (C) Dave Goel 2026--now. All rights reserved. See [LICENSE](../LICENSE) and [NOTICE](../NOTICE).

The paper's link and release details are on the [front page of this repository](../README.md).

## What Is Formalized and What Is Not

Version 1 of the paper consists of eleven self-contained parts (Parts I–XI), each using local theorem and equation numbering. This folder provides verified Lean 4 proofs for **Part I** and **Part V** via two standalone subprojects, totaling 9 compared declarations (7 unconditional, 2 conditional on explicit typed hypotheses, no custom axioms, no external computer checks assumed):

- **Formalized — Part I (`part1_fcc_layers/`, 5 compared declarations: 4 unconditional, 1 conditional):** Independently placed face-centered cubic layers at strictly increasing heights of asymptotic spacing one. Covers all five parts of the Part I Main Theorem: density (`D4LayerOptimality.main_theorem_density`, unconditional), universal Gaussian lower bound for all `a > 0` (`D4LayerOptimality.main_theorem_gaussian_lower_bound`, unconditional, with the rational interval certificate checked directly inside the Lean kernel), full-rank periodic rigidity (`D4LayerOptimality.main_theorem_periodic_rigidity`, unconditional), positive Gaussian mixtures (`D4LayerOptimality.main_theorem_positive_mixture`, unconditional), and nonnegative completely monotone potentials (`D4LayerOptimality.main_theorem_completely_monotone`, conditional on the explicit typed Hausdorff–Bernstein–Widder representation hypothesis `BernsteinWidderHyp`, Widder 1941, Ch. IV, Thm. 12a).
- **Formalized — Part V (`part5_four_nine_torus/`, 4 compared declarations: 3 unconditional, 1 conditional):** Four and nine translates on the checkerboard torus and in Euclidean space. Covers Part V Theorem 1 (`Torus.theorem1`, unconditional, with the 28,679 Bernstein sign tests checked inside the Lean kernel), Theorem 2 (`Torus.theorem2`, unconditional), the Part V.5 stability Proposition (`Torus.proposition`, unconditional), and Theorem 3 (`Torus.theorem3`, conditional on three explicit typed hypotheses: `GTheorem2` for the Fourier-gap small-rate reduction, `LocalTheorem` for the common-neighborhood local universal optimality theorem, and `KissingBound` for the 4D 24-point kissing bound of de Laat, Leijenhorst, and de Muinck Keizer 2024).
- **Not formalized in this folder — Parts II–IV and Parts VI–XI (9 of the 11 parts):** Triangular layers in parallel planes (Part II), the common geometric neighborhood for all Gaussian rates (Part III), arbitrary replacement of well-separated triangles and vacancies (Part IV), sixteen translates and four-shell rigidity for twenty-five on the checkerboard torus (Part VI), four-shell stability and selection on deformed checkerboard tori (Part VII), twenty-five translates at all rates and sharp stability under smooth perturbations (Part VIII), loss of lattice optimality on deformed checkerboard tori (Part IX), separation of local and global stability radii for twenty-five points (Part X), and missing Fourier coefficients and distorted periods for twenty-five translates (Part XI) are **not formalized in this folder**.

## Statement Map (Version 1 Local Part Numbering)

| Version 1 part & result | Subdirectory | Lean declaration | Scope |
| --- | --- | --- | --- |
| Part I, Main Theorem (density `1/2` of FCC stacks) | [`part1_fcc_layers/`](part1_fcc_layers/README.md) | `D4LayerOptimality.main_theorem_density` | Unconditional (Mathlib only). |
| Part I, Main Theorem (universal Gaussian lower bound, all `a > 0`) | [`part1_fcc_layers/`](part1_fcc_layers/README.md) | `D4LayerOptimality.main_theorem_gaussian_lower_bound` | Unconditional (finite rational certificate checked in Lean kernel). |
| Part I, Main Theorem (periodic `D4` rigidity) | [`part1_fcc_layers/`](part1_fcc_layers/README.md) | `D4LayerOptimality.main_theorem_periodic_rigidity` | Unconditional (Mathlib only). |
| Part I, Main Theorem (positive Gaussian mixtures) | [`part1_fcc_layers/`](part1_fcc_layers/README.md) | `D4LayerOptimality.main_theorem_positive_mixture` | Unconditional (Mathlib only). |
| Part I, Main Theorem (completely monotone potentials) | [`part1_fcc_layers/`](part1_fcc_layers/README.md) | `D4LayerOptimality.main_theorem_completely_monotone` | Conditional on `BernsteinWidderHyp` (Widder 1941, Ch. IV, Thm. 12a). |
| Part V, Theorem 1 (all-rate torus minimizers for `m = 4, 9`) | [`part5_four_nine_torus/`](part5_four_nine_torus/README.md) | `Torus.theorem1` | Unconditional (28,679 Bernstein sign tests checked in Lean kernel). |
| Part V, Theorem 2 (two-shell quadrature & atom bound `1/9`) | [`part5_four_nine_torus/`](part5_four_nine_torus/README.md) | `Torus.theorem2` | Unconditional (Mathlib only). |
| Part V, Proposition (quantitative stability on compact rate intervals) | [`part5_four_nine_torus/`](part5_four_nine_torus/README.md) | `Torus.proposition` | Unconditional (Mathlib only). |
| Part V, Theorem 3 (all-rate Euclidean optimality for `m = 4, 9`) | [`part5_four_nine_torus/`](part5_four_nine_torus/README.md) | `Torus.theorem3` | Conditional on `GTheorem2`, `LocalTheorem`, and `KissingBound`. |

Note on inner subproject guides: each subdirectory preserves its verified `README.md`, `WHAT_TO_READ.md`, `CLAIM_MAP.tsv`, `comparator.json`, `PrintAxioms.lean`, `RegistryChallenge.lean`, and `RegistrySolution.lean` (with `part1_fcc_layers/README.md` filling the repository slug for this repository). Any standalone version number inside an inner `README.md` refers to the standalone draft of that part prior to merging into version 1 of the combined paper; local theorem statements inside Parts I and V are unchanged in version 1.

## How to Verify Each Subproject

Install Lean with [elan](https://lean-lang.org/install/), Python 3, and Bash. Both subprojects pin Lean `v4.37.1` and Mathlib via their own `lean-toolchain` and `lake-manifest.json`. From inside either `part1_fcc_layers/` or `part5_four_nine_torus/`:

```sh
lake build
lake env lean PrintAxioms.lean
lake --no-cache comparator
```

Both subdirectories also include a `scripts/check.sh` script. Each subproject's `RegistryChallenge.lean` contains intentional proof placeholders (`sorry`) for the comparison targets only; the proof libraries and `RegistrySolution.lean` files contain none and declare no custom axioms.
