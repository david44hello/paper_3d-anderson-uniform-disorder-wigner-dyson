# Lean 4 Formalization: Wigner-Dyson Random-Matrix Laws Proven in the 3D Anderson Model with Uniform Disorder

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_3d-anderson-uniform-disorder-wigner-dyson).

This folder formalizes all main results of the paper for the three-dimensional nearest-neighbor Anderson model on periodic cubes $\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^3$ ($N = L^3$, arbitrary integer $L \to \infty$) with negative hopping and independent uniform site potentials on $[-\lambda, \lambda]$ at sufficiently weak fixed disorder $0 < \lambda < \lambda_0$, for each fixed energy $E \in I_3 = (-6 + e_2/2, -6 + e_2)$ near the lower free band edge ($e_2 \in (0, 1/100)$ from OpenAI, September 2026): Theorem 1.1(a) (continuity and positivity of the infinite-volume uniform density of states $\rho_\lambda$ on $I_3$ and vague convergence of the unfolded eigenvalue point process $\mathcal{X}_N$ to the unit-intensity GOE bulk process $\mathcal{S}_1 = \operatorname{Sine}_1 / (2\pi)$), Theorem 1.1(b) (convergence of all fixed-order $k \ge 1$ local factorial moment measures on $O \in C_c(\mathbb{R}^k)$), Corollary 1.2(a) (window-averaged consecutive local level spacing distribution converging to the GOE spacing law $\nu$), and Corollary 1.2(b) (convergence of the straddling gap containing zero to the length-biased law $s\,\nu(ds)$). No claim is made for the whole free band, for a gap at a prescribed deterministic index, or for quantum transport.

All 39 mapped declarations use only Lean's three standard kernel axioms (zero custom axioms): 6 declarations prove the four main headline parts (`Theorem 1.1(a)`, `Theorem 1.1(b)`, `Corollary 1.2(a)`, `Corollary 1.2(b)`) together with `Lemma 5.2` (auxiliary all-Gaussian bulk limit) and `Lemma 6.1` (principal-minor factorial moment induction across all deterministic mixed and Brownian comparison laws) from explicit named external and stochastic inputs (`AndersonTheory` and `PaperInputs`, crediting OpenAI's September 2026 binary-digit multiscale method, Yang and Yin's December 16, 2026 Gaussian finite-volume analysis, Landon–Sosoe–Yau `arXiv:1609.09011v4`, Valkó–Virág, Aizenman–Peled–Schenker–Shamis–Sodin, and Arratia–Garibaldi–Hales), while 33 declarations prove concrete lattice, scale, uniform-moment, Gaussian-mixture density, rectangular Schur lift, spectral delocalization, physical comparison, fourth-order covariance tensor, Hellinger affinity, free-convolution uniqueness, Sherman–Morrison, Ward, calculus derivative, measure-theoretic two-moment Taylor replacement, telescopic, and length-biasing integral-geometry cores plus consistency of the abstract hypothesis record from Mathlib and Lean's three standard axioms alone.

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the complete claim breakdown, explicit assumptions, attribution to prior work, and verification details.

## How to verify

Install Lean 4 via `elan` (matching `lean-toolchain`) and run from the `lean/` directory:

```bash
./scripts/check.sh
```

Expected final lines:

```text
Audited 39 distinct declarations across 39 mapped rows (6 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
