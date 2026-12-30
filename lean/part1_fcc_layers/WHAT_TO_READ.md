# Proof Guide (`WHAT_TO_READ.md`)

This guide explains the structure, definitions, proof architecture, assumptions, and verification of the Lean 4 formalization of *Universal Gaussian optimality of D4 among independently placed face-centered cubic layers* (version 2.00).

## Library comments

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Reading order

1. **[D4LayerOptimality/Defs/Basic.lean](D4LayerOptimality/Defs/Basic.lean)** — All public definitions used in the main statements: the checkerboard lattices `D3`, `D4`, Euclidean embeddings `toEuclid3`, `toEuclid4`, `embedLayer`, the structure `FCCStack` (independent rotations `O j ∈ O(3)`, translations `b j ∈ ℝ³`, strictly increasing heights `z j` with `z j / j → 1` at `±∞`), `orderedPairEnergy`, `orderedGaussianEnergy`, `d4PairEnergy`, `d4GaussianEnergy`, `gaussianPot`, `IsFullRankPeriodic`, `IsRigidCopyOfD4`, `IsPositiveGaussianMixture`, `IsCompletelyMonotoneOnIoi`, and the explicit classical hypothesis `BernsteinWidderHyp`.
2. **[D4LayerOptimality/Defs/Witness.lean](D4LayerOptimality/Defs/Witness.lean)** — Non-vacuous concrete witnesses: constructs the canonical `D₄` stack `d4Stack : FCCStack`, proves `d4Stack.points = D4Points`, `IsFullRankPeriodic d4Stack.points`, `IsRigidCopyOfD4 d4Stack.points`, and exhibits concrete positive Gaussian mixtures and completely monotone functions satisfying all hypotheses simultaneously.
3. **[D4LayerOptimality/Paper/Statements.lean](D4LayerOptimality/Paper/Statements.lean)** — The five public theorem declarations matching [RegistryChallenge.lean](RegistryChallenge.lean) and [comparator.json](comparator.json).
4. **[PrintAxioms.lean](PrintAxioms.lean)** — Checks all five main declarations and prints their axiom dependencies.

## Proof modules

- **[Proofs/Counting.lean](D4LayerOptimality/Proofs/Counting.lean)** — Proves Part 1 (`main_theorem_density`): finite ball intersections, uniform single-layer counting error `O(1 + r²)`, slice-volume Riemann sums for arbitrary asymptotically unit-spaced heights, and `|X ∩ B_T| / vol₄(B_T) → 1 / 2`.
- **[Proofs/Poisson.lean](D4LayerOptimality/Proofs/Poisson.lean)** — 1D and 3D Gaussian Poisson summation for `D₃` and `D₄`, shell decomposition `F(y) = (1/2)(π/a)^(3/2) ∑_d N_d q^d φ_d(y)`, and `D₄` energy summability.
- **[Proofs/HorizontalBounds.lean](D4LayerOptimality/Proofs/HorizontalBounds.lean)** — Horizontal shell estimates (`W_minus_gt_096`, `W_fcc_ge_section6`, inequality (6) of Section 6).
- **[Proofs/GramEngine.lean](D4LayerOptimality/Proofs/GramEngine.lean)** — Finite-window horizontal frequency Gram matrices (`gramHalf`), positive semidefiniteness (`gramHalf_psd`, `gramHalf_kernel_psd`), Fejér/even-shell bounds (`gramHalf_fejer_even_bound`), and Poisson layer-average identities (`layerAvgCos_poisson`).
- **[Proofs/BlockBridge.lean](D4LayerOptimality/Proofs/BlockBridge.lean)** — Direct finite-ball to finite-block energy bridge (`block_bridge_lower_bound`) replacing the paper's weak-limit / stationary-law step by an elementary direct finite-`T` Cesàro block estimate with uniform boundary-shell error control.
- **[Proofs/SteepPointwise.lean](D4LayerOptimality/Proofs/SteepPointwise.lean)** — Section 5 horizontal table (`1.3 ≤ a ≤ 2`, `2 ≤ a ≤ 2.6`, `a ≥ 2.6`), vertical Gaussian tangent inequalities for `n = 1` and even `n ≥ 2`, and strict positivity of the steep-range excess coefficient.
- **[Proofs/SteepRange.lean](D4LayerOptimality/Proofs/SteepRange.lean)** — Section 5 assembly proving the Gaussian lower bound and full-rank periodic rigidity for all `a ≥ 1.3`.
- **[Proofs/ScalarCert.lean](D4LayerOptimality/Proofs/ScalarCert.lean)**, **[Proofs/ScalarCertCompute.lean](D4LayerOptimality/Proofs/ScalarCertCompute.lean)**, **[Proofs/ScalarCertSound.lean](D4LayerOptimality/Proofs/ScalarCertSound.lean)** — Outward-rounded fixed-point rational interval arithmetic verifying Section 6.3's inequalities (12) on all `6 × 2048` row-interval pairs inside Lean's kernel via 28 sharded `decide` theorems, together with soundness proofs linking the integer arithmetic to real `sin`, `cos`, `exp`, and `P(u)` bounds and the `u ≥ 4` tail bound.
- **[Proofs/HhatCertCompute.lean](D4LayerOptimality/Proofs/HhatCertCompute.lean)** — 4 sharded `decide` theorems verifying outward-rounded positivity of the two-term sum `T₁(β, z) + T₂(β, z) > 0` on the compact rectangle `[1.89, 2.53] × [0.5, 1.0]` used in `h_hat_nonneg`.
- **[Proofs/Interpolant.lean](D4LayerOptimality/Proofs/Interpolant.lean)** — Section 6.1 one-dimensional Cohn–Kumar interpolation function `h_A`, its Fourier transform `h_hat A`, identities (7), lower bounds (8) and (9), nonnegativity `h_hat_nonneg` for `0 < A ≤ 5.2`, `O((1 + |x|)^{-4})` decay, and Fourier inversion.
- **[Proofs/AuxFunction.lean](D4LayerOptimality/Proofs/AuxFunction.lean)** — Section 6.2 auxiliary functions `P`, `G`, `H₀`, `J_d`, Fourier support and positivity of `H₀` and `J_d`, and the pointwise comparison (10)–(11) with strict-equality characterization.
- **[Proofs/SmallRange.lean](D4LayerOptimality/Proofs/SmallRange.lean)** — Section 6.4 periodized block summation, `D₄` sharpness, Gaussian lower bound, and full-rank periodic rigidity for `0 < a ≤ 1.3`.
- **[Proofs/MixturesGeometry.lean](D4LayerOptimality/Proofs/MixturesGeometry.lean)** — Full-rank periodic vertical-period lattice reduction, alternating-cube rigidity (`isRigidCopyOfD4_of_alternating_cube`), Fatou's lemma for positive Gaussian mixtures (Part 4a), and completely monotone reduction from `BernsteinWidderHyp` (Part 4b).
- **[Proofs/RigidityMixtures.lean](D4LayerOptimality/Proofs/RigidityMixtures.lean)** — Combines `SteepRange` (`a ≥ 1.3`), `SmallRange` (`0 < a ≤ 1.3`), and `MixturesGeometry` to produce the proofs of Parts 2, 3, 4a, and 4b.

## Alternate proof routes relative to the paper

1. **Direct finite-block bridge instead of weak limits (Sections 1, 5, 6.4):** Instead of constructing a translation-invariant probability law on marked layers via weak compactness and ergodic decomposition, `BlockBridge.lean` works directly on finite balls `B_T` and finite blocks of `M` consecutive layers via Cesàro averaging over horizontal cubes and layer indices. For full-rank periodic stacks, `SteepRange.lean` and `SmallRange.lean` use a uniform positive lower bound on non-alternating cube steps (or non-unit gaps) over periodic shifts to obtain a uniform positive excess without invoking ergodic theory.
2. **Direct arbitrary-height coverage (Sections 2–4 omitted as separate duplicates):** Sections 2–4 of the paper give an equal-spacing proof (`z_j = j`) before Sections 5–6 establish the general result for arbitrary asymptotically unit-spaced heights. The formalization proves the general result directly for all `a > 0` via Section 5 (`a ≥ 1.3`) and Section 6 (`0 < a ≤ 1.3`).
3. **Self-contained kernel-checked certificates:** Both the `6 × 2048` rational check of Section 6.3 (`ScalarCertCompute.lean` + `ScalarCertSound.lean`) and the `16 × 16` auxiliary box check in `h_hat_nonneg` (`HhatCertCompute.lean` + `Interpolant.lean`) are verified inside Lean's kernel using `decide`, with no external computation assumed.

## External inputs and cited results

- **`BernsteinWidderHyp`** (explicit `Prop` hypothesis on `main_theorem_completely_monotone` only): the classical Hausdorff–Bernstein–Widder theorem (D. V. Widder, *The Laplace Transform*, Princeton University Press, 1941, Chapter IV, Theorem 12a), stating that every nonnegative `C^∞` function `f` on `(0, ∞)` with `(-1)^k f^(k)(r) ≥ 0` is the Laplace transform of a positive Borel measure on `[0, ∞)`.
- **Mathlib (`v4.37.1`)**: standard real analysis, measure theory, Bochner and Lebesgue integration, Gaussian integrals, Poisson summation (`Real.tsum_exp_neg_mul_int_sq`), Fatou's lemma (`lintegral_liminf_le`), and Euclidean space geometry.
- **No cited Lean `axiom` declarations** are used anywhere in the repository.

## Verification

- **Lean 4 kernel:** `lake build D4LayerOptimality RegistrySolution && lake env lean PrintAxioms.lean` checks every proof and verifies that all five main theorems depend only on `[propext, Classical.choice, Quot.sound]`.
- **Comparator (`lake comparator`):** verifies that the exported declarations in `RegistrySolution` match the types and definitions in `RegistryChallenge` with only the three permitted standard axioms.
- **Independent kernel checker (`nanoda`):** independently typechecks the exported proof environment.
