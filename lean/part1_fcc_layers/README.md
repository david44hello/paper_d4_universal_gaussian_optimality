<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All five parts of the main theorem of the paper are proved, given one cited theorem from the literature (`BernsteinWidderHyp`, Widder 1941, Ch. IV, Thm. 12a) for the completely monotone corollary (zero custom Lean axioms).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | proofs accepted by Lean 4.37.1 kernel | pass |
| nanoda | independent proof checker | pass |
| Comparator | the 5 compared theorems match their stated Lean declarations in `RegistryChallenge.lean` | pass |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_d4_universal_gaussian_optimality/
<!-- LIVE-LINKS-END -->

# Universal Gaussian optimality of D4 among independently placed face-centered cubic layers

Theorem numbers as in version 2.00 of the paper.

This Lean 4 formalization covers all five parts of the main theorem of version 2.00 (4 proved unconditionally using Lean's three standard axioms, and 1 conditional on the classical Hausdorff–Bernstein–Widder representation hypothesis `BernsteinWidderHyp`, Widder 1941, Ch. IV, Thm. 12a; 0 custom Lean axioms and 0 `sorry`).

## Results proved in Lean

Every part of the main theorem in [D4LayerOptimality/Paper/Statements.lean](D4LayerOptimality/Paper/Statements.lean) is proved with zero `sorry`, zero `admit`, and zero custom `axiom` declarations:

1. **`D4LayerOptimality.main_theorem_density`** (unconditional): Every stack `S : FCCStack` of independently rotated and translated face-centered cubic (`D₃`) layers at strictly increasing heights `z_j` with `z_j / j → 1` as `j → ±∞` has finite intersections with every centered closed four-ball `B_T` and asymptotic density `|X ∩ B_T| / vol₄(B_T) → 1 / 2`.
2. **`D4LayerOptimality.main_theorem_gaussian_lower_bound`** (unconditional): For every `S : FCCStack` and every `a > 0`, the `D₄` Gaussian pair energy is summable and `d4PairEnergy (gaussianPot a) ≤ liminf_{T → ∞} orderedPairEnergy S (gaussianPot a) T` (in `ℝ≥0∞`), together with the explicit real `ε`-lower bound `∀ ε > 0, ∀ᶠ T in atTop, d4GaussianEnergy a - ε ≤ orderedGaussianEnergy S a T`. Both the steep range (`a ≥ 1.3`) and the small range (`0 < a ≤ 1.3`, including the finite rational interval verification of Section 6.3 and the Fourier positivity certificate of Section 6.1) are proved inside Lean's kernel.
3. **`D4LayerOptimality.main_theorem_periodic_rigidity`** (unconditional): For every `S : FCCStack` and every `a > 0`, if `S.points` is full-rank periodic in `ℝ⁴` and attains the `D₄` Gaussian pair-energy lower bound, then `S.points` is a rigid copy of `D₄`.
4. **`D4LayerOptimality.main_theorem_positive_mixture`** (unconditional): For every `S : FCCStack` and every positive Gaussian mixture `f(r) = ∫_{[0,∞)} exp(-a r) dμ(a)` (allowing an atom at `a = 0`, where both sides equal `∞`), `d4PairEnergy f ≤ liminf_{T → ∞} orderedPairEnergy S f T`.
5. **`D4LayerOptimality.main_theorem_completely_monotone`** (conditional on `BernsteinWidderHyp`): For every `S : FCCStack` and every nonnegative completely monotone function `f` on `(0, ∞)`, assuming the classical Hausdorff–Bernstein–Widder theorem (`BernsteinWidderHyp`, Widder 1941, *The Laplace Transform*, Ch. IV, Thm. 12a), `d4PairEnergy (fun r => ENNReal.ofReal (f r)) ≤ liminf_{T → ∞} orderedPairEnergy S (fun r => ENNReal.ofReal (f r)) T`.

## Assumptions and scope

- **No step of the paper's own proof is assumed.** All horizontal estimates, vertical tangent bounds, one-dimensional interpolation identities and decay bounds, auxiliary-function inequalities, finite rational interval checks, block-bridge summation, and rigidity arguments are proved inside Lean.
- **External classical hypothesis (one part only):** `main_theorem_completely_monotone` takes `BernsteinWidderHyp` as an explicit `Prop` hypothesis parameter (representing Widder 1941, Ch. IV, Thm. 12a: every completely monotone function on `(0, ∞)` is the Laplace transform of a positive Borel measure on `[0, ∞)`). No other theorem uses `BernsteinWidderHyp`.
- **Not formalized separately:** Sections 1–4 of the paper give an earlier equal-spacing proof (`z_j = j`) before Sections 5–6 prove the full theorem for arbitrary asymptotically unit-spaced heights `z_j`. Since equal spacing is a special case of `FCCStack`, the Lean proof proves the general arbitrary-height theorem directly for all `a > 0` (covering `a ≥ 1.3` via Section 5 and `0 < a ≤ 1.3` via Section 6) and does not duplicate the separate equal-spacing proof of Sections 2–4.

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the module-by-module proof guide, definitions, and verification details, and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the claim-by-claim map.

## How to verify

Install Lean via `elan` (the pinned toolchain is `leanprover/lean4:v4.37.1` with Mathlib `v4.37.1`), then run from this `lean/` directory:

```bash
lake exe cache get
lake build D4LayerOptimality RegistrySolution
lake env lean PrintAxioms.lean
```

Expected output of `lake env lean PrintAxioms.lean`: all five `#check` lines succeed and every `#print axioms` line reports only Lean's three standard axioms.

To compare `RegistryChallenge` against `RegistrySolution` with `lake comparator`:

```bash
lake comparator
```

## Rights

All rights reserved. Copyright (C) Dave Goel 2026–now.
