# What to Read: Lean 4 Formalization Guide

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

This guide summarizes what is proved in `Anderson3DGOE`, which external results and unformalized own-paper stochastic estimates enter as explicit named hypotheses, how the concrete Section 6 formalization (`Anderson3DGOE/Concrete/`) relates to the library's unconditional deterministic cores, and how the release is checked.

## 1. Main Results Verified on the Concrete 3D Anderson Model (`Anderson3DGOE/Concrete/MainStatements.lean`)

All six numbered main results of Sections 1, 5.3, and 6 are stated and proved directly on the concrete finite-volume 3D periodic Anderson matrices `andersonMatrix L V` on $\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^3$, concrete product probability measures `uniformProductLaw L lam` and `comparisonProductLaw L law lam J_cut` (uniform prefixes plus uniform or Gaussian residuals), concrete unfolded eigenvalues `unfoldedEigenvalues L E rhoE V`, concrete Bochner-integral Laplace functionals `concreteLaplace`, concrete ordered distinct-index factorial moments `concreteExpectedFactMom`, concrete window gap statistics `concreteExpectedWindowGapSum` / `concreteExpectedWindowGapCount`, and concrete straddling gap `concreteExpectedStraddlingGap`:

| Paper Result | Concrete Lean Declaration | Status | What Lean Proves |
| --- | --- | --- | --- |
| `Lemma 6.1` (`lem:counts`) | `Anderson3DGOE.Concrete.main_lemma_6_1_factorial_counts` | `PROVED UNCONDITIONALLY` | Uniform falling-factorial eigenvalue count bound $0 \le \mathbb{E}[(M_J(H_{\mathrm{law}, S}))_k] \le (4 \lvert J \rvert / (\lambda \rho))^k$ for every valid comparison law `law` (all deterministic mixed uniform/Gaussian patterns at $s = 0$ and all Brownian laws $0 \le s \le N^{-0.9}$), every principal minor $S \subseteq \Lambda_L$, every bounded interval $J$, and every $k \ge 0$; proved unconditionally on the concrete model from Mathlib via concrete one-site spectral averaging (`SpectralAveraging.lean`), Cauchy interlacing (`CauchyInterlacing.lean`), and induction on $k$ (`Lemma61.lean`). |
| `Lemma 5.2` (`lem:aux`) | `Anderson3DGOE.Concrete.main_lemma_5_2_aux_gaussian_limit` | `PROVED GIVEN ConcreteSine1, ExternalRMTInputs, Prop31Concrete, Sec5AuxCouplingConcrete` | Convergence of the concrete unfolded eigenvalue Laplace functionals of the all-Gaussian-residual comparison model `H^{[0]}` (unfolded by the uniform-model density of states $N \rho_\lambda(E)$) to `S1.laplace` on $C_c^+(\mathbb{R})$ (`Section5AuxLimit.lean`). |
| `Theorem 1.1(a)` (`thm:main` part 1) | `Anderson3DGOE.Concrete.main_theorem_1_1_a` | `PROVED GIVEN ConcreteSine1, ExternalRMTInputs, Prop31Concrete, Sec5AuxCouplingConcrete` | Existence of $\lambda_0 > 0$ such that for $0 < \lambda < \lambda_0$, the uniform DOS $\rho_\lambda$ is continuous and strictly positive on $I_3(e_2)$, and for every $E \in I_3(e_2)$ the concrete unfolded eigenvalue point process $\mathcal{X}_N$ converges vaguely in distribution (via Laplace functionals on $C_c^+(\mathbb{R})$) to `S1`; proved on the concrete model via Poisson smoothing (`PoissonApprox.lean`), concrete resolvent derivatives (`ResolventDerivs.lean`), rank-one Sherman–Morrison bounds, two-moment-matching Taylor replacement, and $N$-site telescoping (`Section6Replacement.lean`). |
| `Theorem 1.1(b)` (`thm:main` part 2) | `Anderson3DGOE.Concrete.main_theorem_1_1_b` | `PROVED GIVEN ConcreteSine1, ExternalRMTInputs, Prop31Concrete, Sec5AuxCouplingConcrete` | Convergence of all fixed-order $k \ge 1$ concrete ordered distinct-index local factorial moments $\mathbb{E}[\sum^{\ne} O(x_{i_1}, \dots, x_{i_k})]$ on $O \in C_c(\mathbb{R}^k)$ to `S1.factMom k O`; proved on the concrete model via Lemma 6.1 uniform integrability, finite-difference Laplace inversion, and Stone–Weierstrass tensor approximation (`Section6FactMom.lean`). |
| `Corollary 1.2(a)` (`cor:gaps` part 1) | `Anderson3DGOE.Concrete.main_corollary_1_2_a` | `PROVED GIVEN ConcreteSine1, ExternalRMTInputs, Prop31Concrete, Sec5AuxCouplingConcrete` | For every bounded interval $J$ of positive length and every bounded continuous $\varphi$, convergence of the normalized expected window gap sum over $x \in \mathcal{X}_N \cap J$ (omitting a last point without successor) to `S1.nuIntegral φ`; proved on the concrete model via almost-sure simple spectrum (`SimpleSpectrum.lean`), void-probability grid convergence (`GapVoidAndPalm.lean`), stationarity (`S1Palm.lean`), and Lemma 6.1 second factorial moment bounds (`Section6Gaps*.lean`). |
| `Corollary 1.2(b)` (`cor:gaps` part 2) | `Anderson3DGOE.Concrete.main_corollary_1_2_b` | `PROVED GIVEN ConcreteSine1, ExternalRMTInputs, Prop31Concrete, Sec5AuxCouplingConcrete` | For every arbitrary fallback value `missingVal` and every bounded continuous $\varphi$, convergence in law of the concrete straddling gap containing $0$ in $\mathcal{X}_N$ to the length-biased GOE spacing law `S1.nuWeightedIntegral id φ`; proved on the concrete model via void-probability survival rectangles (`GapHelpers.lean`, `Section6GapsB.lean`) and the concrete Palm length-biasing identity (`S1Palm.lean`). |

## 2. Concrete Supporting Modules & Unconditional Deterministic Cores

In addition to `Lemma 6.1` (`main_lemma_6_1_factorial_counts`), the concrete Section 6 library (`Anderson3DGOE/Concrete/`) proves all intermediate concrete probability and spectral lemmas unconditionally from Mathlib:
- `SimpleSpectrum.lean`: almost-sure simplicity of eigenvalues of `andersonMatrix L V` under `uniformProductLaw L lam`.
- `MeasureProperties.lean`: probability-measure, product-law, uniform-density, and moment-matching properties of `uniformProductLaw` and `comparisonProductLaw`.
- `CauchyInterlacing.lean`: principal-minor rank-one eigenvalue interlacing on `andersonMatrix L V`.
- `PoissonApprox.lean`: concrete resolvent-to-Poisson-kernel spectral sum identities and smoothing error bounds.
- `SpectralAveraging.lean`: concrete one-site spectral averaging (`Wegner` bound) across all valid comparison laws.
- `ResolventDerivs.lean`: concrete matrix resolvent differentiation through order 3 under single-site diagonal perturbation.
- `GapHelpers.lean`, `GapVoidAndPalm.lean`, `S1Palm.lean`: deterministic survival/void identities, finite-volume and limiting point-avoidance, void-probability and mean-count convergence, stationarity, and Palm length-biasing.

The library also retains the 32 unconditional deterministic Mathlib core declarations in `Anderson3DGOE/Proofs/` (lattice cardinality, hopping symmetry, residual scales, uniform moments, Gaussian-mixture density bound, rectangular Schur lift Eq. (3.1), eigenvector delocalization inequality, physical comparison trace Eq. (4.3), fourth-order covariance site expansion and mixing cancellation, 1D/product Hellinger affinity bounds, free-convolution UHP uniqueness, Sherman–Morrison, Ward, and Taylor bounds).

## 3. Explicit External Inputs and Unformalized Own-Paper Steps (`Anderson3DGOE/Concrete/StageInterfaces.lean`)

Zero custom axioms appear in the repository. All external citations and unformalized own-paper multiscale/stochastic steps enter as explicit typed structure parameters:

1. **`ConcreteSine1` & `ExternalRMTInputs` (Published External Results):**
   - `ConcreteSine1` models the unit-intensity GOE bulk point process $\mathcal{S}_1 = \operatorname{Sine}_1 / (2\pi)$ as a concrete probability space with locally finite simple point configurations, carrying only published properties from Valkó–Virág (2009) `[VV]` (stationarity, unit intensity, a.s. bi-infiniteness) and Aizenman–Peled–Schenker–Shamis–Sodin (2015) `[APSSS]` (uniform falling-factorial moment bounds).
   - `ExternalRMTInputs` supplies the undeformed GOE Laplace functional convergence (`[VV]` Theorem 1 + `[APSSS]` Theorem 2).
2. **`Prop31Concrete` (Not Formalized in Lean — Sections 2–3):**
   - Packages `Propositions 2.1, 2.2, 2.3, 3.1` (adapting the binary-digit stopped exploration of `[AC]` Sections 2–8, `[YY]` Sections 8.1–8.5, and Arratia–Garibaldi–Hales `[AGH]`): continuity and positive upper/lower bounds of the infinite-volume uniform density of states $\rho_\lambda$ on $I_3(e_2)$, and the overwhelming-probability local-law diagonal resolvent bound on `fullResolvent L V z x x` across both comparison families.
3. **`Sec5AuxCouplingConcrete` (Not Formalized in Lean — Sections 4–5.2 + `[LSY]`):**
   - Packages `Proposition 4.1`, `Lemma 5.1`, the Section 5.2 Schur/Hellinger deformed-GOE coupling, and the Section 5.3 free-convolution unfolding together with Landon–Sosoe–Yau (2019, `arXiv:1609.09011v4`, Theorem 2.2) `[LSY]`.

## 4. Verification

Verification is run via `./scripts/check.sh` (source scan for forbidden constructs, full `lake --no-cache build` under Lean `v4.35.0`, and `#print axioms` audit across all mapped declarations in `CLAIM_MAP.tsv`) together with `lake comparator` using `nanoda 0.4.32` on the compared main statements.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
