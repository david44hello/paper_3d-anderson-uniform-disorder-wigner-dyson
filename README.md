# Wigner-Dyson Random-Matrix Laws Proven in the 3D Anderson Model with Uniform Disorder

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 20, 2026 UTC; mathematics unchanged since `v1`; Lean 4 formalization added)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25448798](https://doi.org/10.5281/zenodo.25448798) · [Zenodo (`v1`): 10.5281/zenodo.25440290](https://doi.org/10.5281/zenodo.25440290) · [Latest version (Zenodo): 10.5281/zenodo.25440289](https://doi.org/10.5281/zenodo.25440289)  
**GitHub release tags:** [`v2`](https://github.com/david44hello/paper_3d-anderson-uniform-disorder-wigner-dyson/tree/v2) · [`v1`](https://github.com/david44hello/paper_3d-anderson-uniform-disorder-wigner-dyson/tree/v1) · **Lean 4 formalization:** [lean/](lean/) ([guide](lean/WHAT_TO_READ.md)) · **Cryptographic timestamp proofs:** [timestamps/](https://github.com/david44hello/paper_3d-anderson-uniform-disorder-wigner-dyson/tree/main/timestamps)

[Read the v2 paper](paper/3d_anderson_uniform_disorder_wigner_dyson_v2.pdf) · [v2 LaTeX source](paper/3d_anderson_uniform_disorder_wigner_dyson_v2.tex)

## Summary

We prove Wigner-Dyson (GOE) bulk eigenvalue statistics at fixed energy for the three-dimensional nearest-neighbor Anderson model on periodic cubes with independent uniform site potentials at sufficiently weak fixed disorder. On growing three-dimensional periodic cubes, for each fixed energy in the delocalized interval $`I_3 = (-6+e_2/2, -6+e_2)`$ near the lower free band edge specified by OpenAI's weak-disorder absolute continuity theorem, the eigenvalue point process unfolded by the continuous positive infinite-volume density of states $`\rho_\lambda(E)`$ of the uniform model converges in distribution to the unit-intensity bulk point process $`\mathcal{S}_1`$ of the Gaussian orthogonal ensemble.

We establish convergence of all fixed-order local factorial moment measures (Theorem 1.1), derive the exact limiting GOE distribution for consecutive local level spacings sampled across a fixed observation window, and identify the distinct length-biased law $`s\,\nu(ds)`$ for the gap containing a predetermined energy (Corollary 1.2). No claim is made for the whole free band, for a gap at a prescribed deterministic index, or for quantum transport. To the extent permitted by Mathlib, these results are verified in Lean.

## Contents

- `paper/3d_anderson_uniform_disorder_wigner_dyson_v2.pdf` — Version v2 preprint (21 pages, US Letter)
- `paper/3d_anderson_uniform_disorder_wigner_dyson_v2.tex` — Standalone LaTeX source (`amsart`) for version v2
- `lean/` — Lean 4.35.0 formalization, claim map, audit scripts, and [verification guide](lean/WHAT_TO_READ.md)
- `comparator/` — Independent `lake comparator` challenge file and configuration
- `timestamps/` — Cryptographic timestamp proofs (RFC 3161 and OpenTimestamps)
- `LICENSE` — Apache License 2.0 (applies to `lean/` and `comparator/`)
- `NOTICE` — Rights notice

## Rights

- `paper/3d_anderson_uniform_disorder_wigner_dyson_v2.pdf` and `paper/3d_anderson_uniform_disorder_wigner_dyson_v2.tex`: All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 05:56:52 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980889** (`2026-12-20 06:06:48 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (28 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 12:22:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980926** (`2026-12-20 12:37:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
