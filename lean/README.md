<!-- LIVE-LINKS-START -->
**Verified in Lean 4, lake comparator, and nanoda 0.4.32.**

Concrete formalization of all Section 6 proofs (`Lemma 6.1` unconditional on the concrete 3D periodic Anderson matrices and product laws; `Theorem 1.1(a)`, `Theorem 1.1(b)`, `Corollary 1.2(a)`, `Corollary 1.2(b)`, and `Lemma 5.2` deduced on the concrete model from explicit named hypotheses for published results of Valkó–Virág, Aizenman–Peled–Schenker–Shamis–Sodin, and Landon–Sosoe–Yau together with two steps of this paper's own proof — Sections 2–3 local law / uniform density of states and Sections 4–5.2 overlap transport and deformed-GOE coupling — which are not formalized in Lean).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Proofs check cleanly in the Lean 4 kernel (`v4.35.0`) | Pass |
| Comparator | Proved declarations match the stated Lean challenge signatures | Pass |
| nanoda 0.4.32 | Independent kernel re-checks the exported proof terms | Pass |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_3d-anderson-uniform-disorder-wigner-dyson/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: Wigner-Dyson Random-Matrix Laws Proven in the 3D Anderson Model with Uniform Disorder

Theorem numbers as in version 2 of the paper.

Lean 4 source: https://github.com/david44hello/paper_3d-anderson-uniform-disorder-wigner-dyson/tree/main/lean (checked with lake comparator using nanoda 0.4.32).

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_3d-anderson-uniform-disorder-wigner-dyson).

## Scope

This folder formalizes the concrete 3D periodic nearest-neighbor Anderson Hamiltonian on $\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^3$ ($N = L^3$, arbitrary integer $L \to \infty$) with negative hopping and independent uniform site potentials on $[-\lambda, \lambda]$ (together with all mixed Gaussian/uniform and Brownian comparison product laws) at weak fixed disorder $0 < \lambda < \lambda_0$ and fixed energy $E \in I_3 = (-6 + e_2/2, -6 + e_2)$ ($e_2 \in (0, 1/100)$):

- **Proved unconditionally on the concrete model:** `Lemma 6.1` (`main_lemma_6_1_factorial_counts`, uniform falling-factorial eigenvalue count bounds across all valid comparison laws and principal minors via concrete one-site spectral averaging and Cauchy interlacing), together with all supporting concrete Section 6 modules (simple spectrum, measure properties, Poisson approximation, resolvent derivatives, single-site replacement, factorial moment determinacy, void-probability grid convergence, stationarity, and Palm length-biasing) and the library's unconditional deterministic cores.
- **Proved on the concrete model from explicit named hypotheses:** `Lemma 5.2` (`main_lemma_5_2_aux_gaussian_limit`), `Theorem 1.1(a)` (`main_theorem_1_1_a`), `Theorem 1.1(b)` (`main_theorem_1_1_b`), `Corollary 1.2(a)` (`main_corollary_1_2_a`), and `Corollary 1.2(b)` (`main_corollary_1_2_b`).
- **Not formalized in Lean (supplied as explicit typed structure hypotheses):**
  - Published external theorems (`ConcreteSine1`, `ExternalRMTInputs`): Valkó–Virág (2009), Aizenman–Peled–Schenker–Shamis–Sodin (2015), and Landon–Sosoe–Yau (2019).
  - Two steps of this paper's own proof: Sections 2–3 (`Propositions 2.1, 2.2, 2.3, 3.1`, packaged in `Prop31Concrete`) and Sections 4–5.2 (`Proposition 4.1`, `Lemma 5.1`, and the Schur/Hellinger deformed-GOE coupling, packaged in `Sec5AuxCouplingConcrete`), which adapt the binary-digit stopped exploration of `[AC]` (September 2026) and Yang–Yin `[YY]` (December 2026).

No claim is made for the whole free band, for a gap at a prescribed deterministic index, or for quantum transport.

See [WHAT_TO_READ.md](WHAT_TO_READ.md) and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the complete claim breakdown, explicit assumptions, attribution to prior work, and verification details.

## How to verify

Install Lean 4 via `elan` (matching `lean-toolchain`) and run from the `lean/` directory:

```bash
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
