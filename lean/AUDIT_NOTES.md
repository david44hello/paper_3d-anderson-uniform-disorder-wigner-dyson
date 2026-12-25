# Audit Notes and Scope Clarifications

This document records the scope of the concrete Section 6 formalization in `Anderson3DGOE/Concrete/` and `Anderson3DGOE/Defs/ConcreteModel.lean`, how each explicit typed hypothesis bundle in `Anderson3DGOE/Concrete/StageInterfaces.lean` relates to the printed paper and cited sources, what remains unformalized in full, and which mathematical cores are proved unconditionally from Mathlib.

## 1. Concrete Objects and Physical Scope (`Defs/Model.lean`, `Defs/ConcreteModel.lean`)

- **Lattice and Hamiltonian (Section 1):** Three-dimensional periodic cube $\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^3$, $N = L^3$ sites for arbitrary integer $L \ge 1$ (`Torus3 L`, `torusSites L`), negative nearest-neighbor hopping $(H_0 f)(x) = -\sum_{\mathrm{dist}(x,y)=1} f(y)$ (`hoppingMatrix L`, explicitly excluding self-loops so the diagonal is zero for every $L$, including $L = 1$), and independent site potentials $V_x \sim \mathrm{Unif}[-\lambda, \lambda]$ (`andersonMatrix L V`, `uniformProductLaw L lam`).
- **Delocalized energy interval (Section 1):** $I_3 = (-6 + e_2/2, -6 + e_2)$, where $e_2 \in (0, 1/100)$ is the fixed unspecified constant of `[AC]` (September 23, 2026), Theorem 1.1 and Eq. (2). No claim is made for the whole free band $(-6, 6)$, through the mobility edge, for a gap at a prescribed deterministic index, or for quantum transport.
- **Comparison laws (Section 1.1):** `ComparisonLaw L` covers both families: (i) `ComparisonLaw.mixed gaussSites` at $s = 0$, replacing residuals on an arbitrary deterministic subset `gaussSites ⊆ Λ_L` by independent centered Gaussians of variance $v = \sigma_J \in [N^{-7/10}, 4 N^{-7/10})$ (with `∅` the original uniform law and `Finset.univ` meeting $H^{[0]}$), and (ii) `ComparisonLaw.brownian s`, using $U_x + B_x(v - s)$ on all sites with $0 \le s \le N^{-0.9}$. The concrete product measure is `comparisonProductLaw L law lam J_cut`. The valid cube-size domain `HasValidComparisonScale L lam` enforces $L \ge 1$, $N^{-7/10} \le \lambda^2/3$ (existence of cutoff $J$), and $N^{-9/10} \le N^{-7/10}/2$ ($v - s \ge v/2$).
- **Concrete unfolded observables (`Defs/ConcreteModel.lean`):**
  - `unfoldedEigenvalues L E rhoE V` unfolds the exact Mathlib Hermitian eigenvalues of `andersonMatrix L V` around `E` by $N \rho_\lambda(E)$.
  - `concreteLaplace L μ E rhoE f` is the exact Bochner integral $\int \exp(-\sum_i f(x_i))\, d\mu$ over the concrete product law $\mu$.
  - `concreteExpectedFactMom L μ E rhoE k O` is the Bochner integral of the ordered distinct-index sum `orderedDistinctSum` for $O \in C_c(\mathbb{R}^k)$.
  - `concreteExpectedWindowGapSum`, `concreteExpectedWindowGapCount`, and `concreteExpectedStraddlingGap` compute expectations directly over sorted unfolded eigenvalues on `andersonMatrix L V` (with arbitrary fallback `missingVal` when an endpoint is missing).
  - `concreteExpectedFallingCount` is backed by the proved Bochner-integrability theorem `integrable_fallingFactorial_unfoldedMinorCount` (`Concrete/Lemma61.lean`), verifying the expectation is genuine and never a silent zero.
- **Separation of stochastic evolutions (Sections 2–5):** The conditional active-site evolution used in Sections 2–4 (conditioned on a stopped binary-exploration history, evolving only active sites $A$) is strictly separate from the fresh all-site Brownian process $H_t = H_0 + \operatorname{diag}(U_x + B_x(t))$ ($v - N^{-0.9} \le t \le v$) used in Section 5, which acts on every site (including formerly terminal sites) and receives only unconditional marginal estimates.

## 2. Explicit External and Unformalized Inputs (`Concrete/StageInterfaces.lean`)

Zero custom axioms appear in the repository. All external citations and unformalized multiscale/stochastic steps enter as explicit typed structure parameters of the concrete theorems in `Anderson3DGOE/Concrete/MainStatements.lean`:

1. **`ConcreteSine1` & `ExternalRMTInputs` (Published External Results):**
   - `ConcreteSine1` models the unit-intensity GOE bulk point process $\mathcal{S}_1 = \operatorname{Sine}_1 / (2\pi)$ as a concrete probability space with locally finite simple point configurations, carrying only published properties from Valkó–Virág (2009) `[VV]` (stationarity, unit intensity, a.s. bi-infiniteness) and Aizenman–Peled–Schenker–Shamis–Sodin (2015) `[APSSS]` (uniform falling-factorial moment bounds).
   - `ExternalRMTInputs` supplies the undeformed GOE bulk Laplace functional convergence (`[VV]` Theorem 1 + `[APSSS]` Theorem 2).
   - `external_interfaces_nonvacuous` (`Concrete/Sanity.lean`) constructs the concrete stationary randomly shifted integer lattice `shiftedLatticeSine1` ($\mathbb{Z} + \operatorname{fract}(\omega)$ on $[0, 1)$) satisfying every field of `ConcreteSine1` and `ExternalRMTInputs`.
2. **`Prop31Concrete` (Not Formalized in Lean — Sections 2–3):**
   - Packages `Propositions 2.1, 2.2, 2.3, 3.1`: continuity and uniform positive upper/lower bounds of the infinite-volume uniform density of states $\rho_\lambda$ on $I_3(e_2)$, and the overwhelming-probability local-law diagonal resolvent bound on `fullResolvent L V z x x` across both comparison families.
3. **`Sec5AuxCouplingConcrete` (Not Formalized in Lean — Sections 4–5.2 + `[LSY]`):**
   - Packages `Proposition 4.1`, `Lemma 5.1`, the Section 5.2 Schur/Hellinger deformed-GOE coupling, and the Section 5.3 free-convolution unfolding together with Landon–Sosoe–Yau (2019, `arXiv:1609.09011v4`, Theorem 2.2) `[LSY]`.

## 3. Unformalized Stochastic Results and Unconditional Mathematical Cores

Six full stochastic/multiscale results in Sections 2–5 (`Proposition 2.1`, `Proposition 2.2`, `Proposition 2.3`, `Proposition 3.1`, `Proposition 4.1`, `Lemma 5.1`) depend on stochastic calculus, matrix martingale concentration, multiscale binary-digit exploration (`[AC]` Sections 2–8), BKR disjoint-occurrence witnesses (`[AGH]` Theorem 6 Eq. (21)), and finite-volume Gaussian Dyson/resolvent flows (`[YY]` Sections 8–10, adapted to uniform prefixes) not yet present in Mathlib; they are recorded honestly as `not formalized` in `CLAIM_MAP.tsv`.

In addition to `Lemma 6.1` (`main_lemma_6_1_factorial_counts`) and `integrable_fallingFactorial_unfoldedMinorCount` (both proved unconditionally on the concrete 3D Anderson model from Mathlib), the library retains 32 unconditional deterministic Mathlib core declarations in `Anderson3DGOE/Proofs/` and `Anderson3DGOE/Paper/Statements.lean`, plus the concrete non-vacuity witness `external_interfaces_nonvacuous` (`Concrete/Sanity.lean`) and the abstract consistency witness `anderson_theory_nonvacuous`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
