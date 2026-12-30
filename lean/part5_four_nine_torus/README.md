<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All three main theorems and the proposition are proved. Only Theorem 3 uses cited results. Its three explicit hypotheses are not proved in this repository. There are zero custom Lean axioms.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The kernel accepts the proofs with the hypotheses stated below. | Passed |
| nanoda | An independent checker accepts the exported proofs. | Passed |
| Comparator | The four proved theorems match the four stated Lean targets. | Passed |

<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Gaussian energy on the four-dimensional checkerboard torus and universal optimality for nine translates

The period lattice of the torus consists of all integer four-vectors and their translates by the all-half vector. Let C be the nine classes of (s, t, s+t, s−t)/3 for s and t modulo three.

## What is proved

- **Theorem 1.** For every positive Gaussian rate the nine-point minimizers are exactly the translates of C up to coordinate symmetry. The same conclusion holds for probability measures with collision probability at least 1/9, with uniform mass on each minimizing configuration. The measure integral includes the diagonal. For four points the minimizers are exactly translates of the four classes represented by zero and vectors with two half entries and two zero entries. In both list problems only pairs with the same index are omitted.
- **Theorem 2.** A probability measure whose Fourier coefficients vanish on the shells of squared lengths two and four has no atom heavier than 1/9. After translating any atom of that weight to zero, the law is a convex combination of the eight uniform signed variants of C.
- **Proposition in Part V.5.** For collision probability at least 1/9, normalized excess is nonnegative and vanishes precisely at the nine-point minimizing laws. For small excess δ, nine distinct atoms match a translated signed variant of C. Each position error in the flat metric and each weight error is at most K√δ. The remaining mass is at most Kδ. The threshold and K can be chosen uniformly on each compact subset of the open parameter interval.
- **Theorem 3, given the three inputs below.** One positive tolerance works for every Gaussian rate and nonnegative mixture. The underlying periods are the reciprocal checkerboard scaled by √6 for nine translates or by 2 for four. Shifts are unrestricted. The determinant has absolute value one, the linear map is close to the orthogonal group in operator norm, and each displacement is small. The displacements may destroy periodicity. The lower limit of the ordered energy per occurrence in expanding centered balls is at least the checkerboard energy. In the periodic case equality requires a congruent checkerboard, with the further conditions of a nonzero measure and finite checkerboard energy for mixtures.

## Inputs to Theorem 3

[Statements.lean](Torus/Statements.lean) defines the three external inputs. [Results.lean](Torus/Results.lean) takes them as explicit hypotheses of Theorem 3. These inputs are not proved here.

1. `GTheorem2` is the small-rate criterion in Theorem 2 of *Fourier gaps and high-density crystallization for the four-dimensional Gaussian core model* (2026).
2. `LocalTheorem` uses the theorem in Section 1, the periodic equality argument in Section 5 and the uniform neighborhood in Appendix Q of *A common neighborhood for local universal optimality of the four-dimensional checkerboard lattice* (2026).
3. `KissingBound` is the four-dimensional upper bound of 24 in de Laat, Leijenhorst and de Muinck Keizer, [Optimality and uniqueness of the D4 root system](https://arxiv.org/abs/2404.18794) (2024), Theorem 5.3 and the bound in the proof of Lemma 5.1.

All four stated results are covered. Lean proves the integer sign tests of Part IV.2. No step of the present paper is assumed.

## Checking the proof

The Lean statements are in [RegistryChallenge.lean](RegistryChallenge.lean). Its four proof placeholders are the comparison targets. [RegistrySolution.lean](RegistrySolution.lean) imports the proved results. With Elan, Bash, GNU coreutils and Python 3.11 or later, run the following from this directory.

```sh
./scripts/check.sh
```

The integer certificates use large exact integers. Allow at least 8 GiB of free memory for a single Lean worker and additional memory for parallel builds. The optional independent checks can require substantially more memory.

The [reading guide](WHAT_TO_READ.md) explains the definitions and proof structure. The [claim map](CLAIM_MAP.tsv) lists the corresponding Lean declarations.

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE) and [NOTICE](../NOTICE).
