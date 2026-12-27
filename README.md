# Wigner-Dyson Random-Matrix Laws Proven in the 3D Anderson Model with Uniform Disorder

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/AAOIO.BKZWW  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25679717  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25440289

## Abstract

We prove Wigner-Dyson (GOE) bulk eigenvalue statistics at fixed energy for the three-dimensional nearest-neighbor Anderson model on periodic cubes with independent uniform site potentials at sufficiently weak fixed disorder. On growing three-dimensional periodic cubes, for each fixed energy in the delocalized interval I_3 near the lower free band edge specified by OpenAI's weak-disorder absolute continuity theorem, the eigenvalue point process unfolded by the continuous positive infinite-volume density of states of the uniform model converges in distribution to the unit-intensity bulk point process of the Gaussian orthogonal ensemble. We establish convergence of all fixed-order local factorial moment measures, derive the exact limiting GOE distribution for consecutive local level spacings sampled across a fixed observation window, and identify the distinct length-biased law for the gap containing a predetermined energy; we make no claim for the whole free band, for a gap at a prescribed deterministic index, or for quantum transport. The proof combines the uniform-disorder binary-digit multiscale construction of OpenAI (September 2026) with the finite-volume Gaussian analysis of Yang and Yin (December 2026) by keeping the leading binary digits of each uniform potential, replacing only a small residual of variance comparable to N^(-7/10) by Gaussian noise, separating the conditional active-site evolution from a fresh all-site Brownian transport of the fourth-order eigenvector covariance, and transferring the microscopic statistics back to the original uniform distribution site by site on the scale of a single level spacing.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_3d-anderson-uniform-disorder-wigner-dyson/tree/main/lean

## Contents

- `paper/3d_anderson_uniform_disorder_wigner_dyson_v3.pdf`: the paper (v3, 20 pages).
- `paper/3d_anderson_uniform_disorder_wigner_dyson_v3.tex`: its LaTeX source.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-anderson-uniform-disorder-wigner-dyson/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 05:56:52 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980889** (`2026-12-20 06:06:48 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-anderson-uniform-disorder-wigner-dyson/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-anderson-uniform-disorder-wigner-dyson/blob/main/timestamps/v2/SHA256SUMS.txt) (28 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 12:22:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980926** (`2026-12-20 12:37:44 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_3d-anderson-uniform-disorder-wigner-dyson/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_3d-anderson-uniform-disorder-wigner-dyson/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 08:45:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981817** (`2026-12-27 08:51:47 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
