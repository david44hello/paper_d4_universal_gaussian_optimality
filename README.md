# Gaussian Optimality of D4 at Every Rate in Cases of the Torquato–Stillinger (2008) Conjecture: FCC and Triangular Layers, Local Perturbations, Separated Defect Clusters, and Selected Checkerboard Tori

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/QWTSV.WSMQG  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25771574  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25771573

## Abstract

We prove universal Gaussian optimality (at every positive parameter a, and hence for every nonnegative completely monotone function of squared distance), uniform local stability, defect resilience, and sharp torus phase-transition theorems for the four-dimensional checkerboard lattice D4 across four regimes of the Torquato–Stillinger and Cohn–Kumar–Schürmann problem. First, D4 minimizes every Gaussian energy among arbitrary stacks of independently rotated and translated face-centered cubic layers (D3 at density 1/2) at strictly increasing heights of asymptotic spacing one (with no positive lower bound on individual gaps), and among independently oriented and translated triangular layers in parallel planes at the fixed D4 scales (horizontal spacing sqrt(2) and transverse spacing 2/sqrt(3)) over a triangular transverse lattice or over arbitrary transverse sets of centered disk density sqrt(3)/2 with asymptotic placement recurrence at least one third. Second, for configurations of lower density at least 1/2, a single geometric neighborhood—defined solely by first and twenty-fourth neighbor distances off a vanishing fraction of sites, with no periodicity or lattice correspondence—gives quantitative Gaussian stability of D4 at every positive a and the energy comparison for positive mixtures; moreover, removing any finite collection of well-separated groups of up to three mutually adjacent sites (at all positive rates a, or up to four mutually adjacent sites for positive a up to 1.6) and inserting arbitrary points with repetitions strictly increases energy whenever the count is preserved and the configuration changes, with a partial-matching stability bound. Third, on the checkerboard torus R^4/D4*, the canonical subgroups of selected orders m in {4, 9, 16, 25} (1 subgroup for m = 4, 16; 8 signed-permutation subgroups for m = 9; 12 isotropic plane subgroups for m = 25) and their translates uniquely minimize every periodized Gaussian energy, extending for m = 9, 16, 25 to all probability measures with collision probability at least 1/m, with quantitative four-shell stability and sharp C^2 perturbation scales for m = 25, and all-rate Euclidean optimality for arbitrary shifts plus small nonperiodic displacements in nearby volume-preserving period neighborhoods. Fourth, under separate deformed-torus hypotheses at sufficiently steep Gaussian rates, 16-site global optimality is governed by the Hessian through its singularity throughout a neighborhood of radius at least c b^(-1/2), whereas along generic rays 25-site global optimality undergoes a first-order transition to a nonlattice strictly before losing local stability (and on any generic flat torus in dimension d at least 2, no lattice of fixed size m at least 2 minimizes sufficiently steep Gaussians); for equal-weight 25-point lists we also prove strict separation of local and global C^2 stability radii at both extreme rates and sharpen broad-Gaussian distorted-period criteria when an opposite fourth-shell pair (or, under conditioning or bounded torsion, the entire fourth shell) is omitted. The unrestricted Torquato–Stillinger conjecture remains open. Several intermediate inequalities are computer-assisted via finite exact rational and integer arithmetic checks whose complete reproducible specifications are included in the paper.

## Lean 4 verification

- **Lean 4 source:** https://github.com/david44hello/paper_d4_universal_gaussian_optimality/tree/main/lean
- **Scope (partial formalization of version 1):** Two standalone verified Lean 4 subprojects (`part1_fcc_layers/` and `part5_four_nine_torus/`) formalize **Part I** and **Part V** of version 1 of the paper (9 compared declarations in total: 7 unconditional and 2 conditional on explicit typed hypotheses), checked by Lean 4 (`v4.37.1`), `nanoda`, and `lake comparator` with no custom axioms and no external computer checks assumed inside Parts I and V (all finite rational and Bernstein sign-test certificates used inside Parts I and V are checked inside the Lean 4 kernel).
- **Missing results:** **Parts II–IV and Parts VI–XI of version 1 of the paper (9 of the 11 parts) are not formalized in this release.** Within Parts I and V, no proof step of those two parts is assumed, while cited external results (`BernsteinWidderHyp` for Part I's completely monotone corollary, and `GTheorem2`, `LocalTheorem`, and `KissingBound` for Part V Theorem 3) are taken as explicit typed theorem hypotheses and are not proved inside this folder. The unrestricted Torquato–Stillinger conjecture remains open mathematically.
- **Guide and statement map:** See [`lean/README.md`](lean/README.md) for the statement map and verification commands, and [the Lean proof page](https://mathpreprints.org/u/davegoel/lean/repo/paper_d4_universal_gaussian_optimality/) for proof news.

## Contents

- `paper/d4_universal_gaussian_optimality_v1.pdf`: the paper (v1, 132 pages).
- `paper/d4_universal_gaussian_optimality_v1.tex`: its LaTeX source.
- `lean/`: partial Lean 4 formalization covering Part I and Part V of version 1 (two standalone subprojects).
- `LICENSE` and `NOTICE`: terms and origin notice for the Lean 4 formalization and documentation.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 formalization (`lean/`) and documentation: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_d4_universal_gaussian_optimality/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_d4_universal_gaussian_optimality/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 03:52:31 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982254** (`2026-12-30 04:01:31 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_d4_universal_gaussian_optimality/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_d4_universal_gaussian_optimality/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (121 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-30 04:08:44 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 04:08 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
