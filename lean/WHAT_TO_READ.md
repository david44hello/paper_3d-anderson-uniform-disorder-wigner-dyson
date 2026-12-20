# What to Read: Lean 4 Formalization Guide

This guide summarizes what is proved in `Anderson3DGOE`, which external results and stochastic estimates enter as explicit named hypotheses, where Lean differs in organization from the printed proofs, and how the release is checked.

## 1. Main Results Verified (Section 1 & Sections 5–6)

All 39 mapped Lean declarations in `Anderson3DGOE/Paper/Statements.lean` compile under Lean `v4.35.0` using only Lean's standard kernel axioms (38 declarations use `propext`, `Classical.choice`, and `Quot.sound`; `sec_6_falling_factorial_interlacing` uses `propext` and `Quot.sound`) and zero custom axioms:

| Paper Result | Lean Declaration | Status | What Lean Proves |
| --- | --- | --- | --- |
| `Theorem 1.1(a)` | `Anderson3DGOE.theorem_1_1_point_process_conv` | `PROVED GIVEN PaperInputs` | Existence of $\lambda_0 > 0$, continuity and positivity of the uniform infinite-volume density of states $\rho_\lambda$ on $I_3 = (-6 + e_2/2, -6 + e_2)$ ($e_2 \in (0, 1/100)$), and vague convergence via Laplace functionals $\mathcal{X}_N \to \mathcal{S}_1 = \operatorname{Sine}_1 / (2\pi)$ for arbitrary integer $L \to \infty$; deduced by combining `Lemma 5.2`, smoothing bounds, residual-index existence, $N$-site telescoping, scale decay $N \cdot N^{6\varepsilon} v^{3/2} \to 0$ ($\varepsilon < 1/120$), and an explicit $\varepsilon/4$ limit ($N \to \infty$, then $b \downarrow 0$). |
| `Theorem 1.1(b)` | `Anderson3DGOE.theorem_1_1_factorial_moments` | `PROVED GIVEN PaperInputs` | Convergence of all fixed-order $k \ge 1$ local factorial moment measures (expectations of sums over ordered tuples with distinct indices) on $O \in C_c(\mathbb{R}^k)$ for $0 < \lambda < \lambda_0$ and $E \in I_3$; deduced from `Theorem 1.1(a)` and `Lemma 6.1` via uniform integrability. |
| `Corollary 1.2(a)` | `Anderson3DGOE.corollary_1_2_window_spacings` | `PROVED GIVEN PaperInputs` | For any bounded interval $J$ of positive length (`0 < J.length`) and bounded continuous $\varphi$, convergence of the normalized expected count of consecutive local spacings starting in $J$ (omitting a last point without successor) to the GOE spacing law $\nu$; deduced from `Theorem 1.1(a)`, `Lemma 6.1`, and explicit quotient convergence. |
| `Corollary 1.2(b)` | `Anderson3DGOE.corollary_1_2_straddling_gap` | `PROVED GIVEN PaperInputs` | For any arbitrary fallback value assigned when an endpoint is missing, convergence in law of the gap containing $0$ in $\mathcal{X}_N$ to the length-biased distribution $s\,\nu(ds)$; deduced from `Theorem 1.1(a)`, stationary Palm weighting, and the unconditional Lebesgue integral identity $\int_{\mathbb{R}} \lvert[x, x+s] \cap [0,1]\rvert\,dx = s$. |
| `Lemma 5.2` | `Anderson3DGOE.lem_5_2_aux_gaussian_limit` | `PROVED GIVEN PaperInputs` | Convergence of the unfolded all-Gaussian comparison law $H^{[0]}$ (using the uniform-model unfolding $N\rho_\lambda(E)$) to $\mathcal{S}_1$; deduced via an $\varepsilon/3$ combination of deformed-GOE coupling & unfolding, `[LSY]` fixed-energy comparison, and `[VV]`/`[APSSS]` GOE bulk convergence. |
| `Lemma 6.1` | `Anderson3DGOE.lem_6_1_factorial_counts` | `PROVED GIVEN PaperInputs` | Uniform factorial moment bound $0 \le \mathbb{E}[(M_J)_k] \le (C_\lambda \lvert J\rvert)^k$ across all cube sizes in `HasValidComparisonScale L lam`, all valid comparison laws (every deterministic mixed Gaussian/uniform pattern at $s = 0$ and every Brownian law $0 \le s \le N^{-0.9}$), all principal minors $S \subseteq \Lambda_L$, all bounded intervals $J$ (including singletons of length $0$), and all $k \ge 1$; proved by induction on $k$ over all principal minors simultaneously. |

Six full stochastic multiscale results (`Proposition 2.1`, `Proposition 2.2`, `Proposition 2.3`, `Proposition 3.1`, `Proposition 4.1`, `Lemma 5.1`) remain `not formalized` in full because Mathlib does not yet contain multiscale binary-digit exploration, Ito calculus / matrix martingale concentration, or the product-space BKR inequality; their concrete algebraic, spectral, resolvent, scale, covariance, Hellinger, and free-convolution cores are proved unconditionally in Part III.

## 2. Unconditional Mathematical Cores Proved Directly from Mathlib (33 Declarations)

Every declaration below is proved from Mathlib and Lean's standard kernel axioms alone (zero `PaperInputs` hypotheses):

- **Concrete 3D periodic cube & comparison scales (`Proofs/ModelScales.lean`, `Proofs/ReplacementTaylor.lean`):**
  - `sec_1_torus3_card`, `sec_1_hopping_diag_zero` (excluding $L = 1$ self-loops), `sec_1_hopping_isSymm`, `sec_1_anderson_isSymm`, `sec_1_I3_subset_free_band`.
  - `sec_1_1_exists_residual_index` ($v = \sigma_J \in [N^{-7/10}, 4N^{-7/10})$), `sec_1_1_replacement_scale_bound` ($N \cdot N^{6\varepsilon} v^{3/2} \le 8 N^{6\varepsilon - 1/20}$), `sec_1_1_replacement_scale_tendsto_zero` ($\varepsilon < 1/120$), `sec_1_1_gaussian_evolution_room` ($N^{-3/4} < v$), `sec_1_1_uniform_residual_moments` (exact Lebesgue moments $0$, $v$, and $\frac{3\sqrt{3}}{4} v^{3/2}$), `sec_1_1_gauss_mixture_density_bound` (uniform-in-$N$ bound $p(x) \le 4/\lambda$), `sec_2_retained_variance_ratio` ($\vartheta \in [0.24, 0.625]$), `sec_2_prop_2_2_exponents` (both constant-mode exponent budgets).
- **Matrix lifts, spectral & resolvent engine (`Proofs/MatrixResolvent.lean`):**
  - `sec_3_rect_schur_lift` (exact block-matrix lift identity Eq. (3.1)), `sec_3_eigenvector_deloc_from_resolvent` ($w_k \le y \Im R_{xx}(\lambda_k + iy)$), `sec_4_2_physical_comparison_scalar` and `sec_4_2_physical_comparison_trace` (Eq. (4.3)), `sec_6_poisson_resolvent_identity`, `sec_6_resolvent_vertical_lipschitz_scalar`, `sec_6_sherman_morrison_diag`, `sec_6_rank_one_uniform_bound`, `sec_6_resolvent_ward_sq_bound`.
- **Fourth-order covariance, Hellinger coupling, and free convolution (`Proofs/CovarianceAndFreeConv.lean`):**
  - `sec_4_3_cov_tensor_site_expansion` (exact site-basis expansion $\langle \mathcal{D}, U^{\otimes 4} \mathcal{D}\rangle = \mathcal{V}(\psi^\top U \psi)$, using row convention `ψ i x`), `sec_4_3_cov_mixing_cancellation` (exact cancellation to $\frac{3}{4}(N/l)^2(b - c_N m^2)^2$), `sec_5_2_hellinger_affinity_1d`, `sec_5_2_hellinger_affinity_prod`, `sec_5_3_free_convolution_uhp_unique` (upper-half-plane uniqueness of the free-convolution transform).
- **Calculus derivatives, measure-theoretic Taylor, interlacing, and length-biasing (`Proofs/ReplacementTaylor.lean`, `Proofs/MainDeductions.lean`):**
  - `sec_6_exp_neg_deriv_bounds` (full `HasDerivAt` chain-rule derivatives and norm bounds for $w \mapsto \exp(-F(w))$ through order 3), `sec_6_taylor_two_moment_matching_measure` (arbitrary probability measures on $\mathbb{R}$ with unbounded-tail truncation over $\{w : |w| > r\}$, covering both uniform and Gaussian site laws), `sec_6_telescopic_replacement_bound`, `sec_6_falling_factorial_interlacing`, `cor_1_2_length_bias_integral` ($\int_{\mathbb{R}} |[x, x+s] \cap [0,1]|\,dx = s$ for all $s \ge 0$, proved via explicit piecewise interval integration on $[-s, 1]$).
- **Consistency check (`Proofs/MainDeductions.lean`):**
  - `anderson_theory_nonvacuous` exhibits a concrete model satisfying `AndersonTheory` and `PaperInputs` (attesting logical consistency of the interface, not existence of the physical infinite-volume Anderson operator).

## 3. Attribution of External Inputs and Scope Qualifications

See [AUDIT_NOTES.md](AUDIT_NOTES.md) for the full field-by-field mapping of `Defs/Inputs.lean`. Key attributions preserved verbatim:

- **OpenAI (September 23, 2026) `[AC]`:** Supplies the delocalized interval $I_3 = (-6 + e_2/2, -6 + e_2)$ ($e_2 \in (0, 1/100)$) with pure absolutely continuous spectrum (Theorem 1.1 and Eq. (2)) and the binary-digit multiscale exploration framework (Sections 2–8). Continuity and positive upper/lower bounds on the uniform density of states $\rho_\lambda$ are established in Section 3 of this paper.
- **Yang and Yin (December 16, 2026 research draft) `[YY]`:** Supplies the finite-volume Gaussian resolvent, local residual, two-point mixing, fourth-order covariance transport, and deformed-GOE analysis (Sections 8–11), adapted by this paper to uniform prefixes and the two comparison families. The conditional active-site evolution (Sections 2–4) is kept strictly separate from the fresh all-site Brownian transport $H_t$ (Section 5).
- **Arratia, Garibaldi, and Hales (2015) `[AGH]`:** Theorem 6, Eq. (21) supplies the product-space multiple-event disjoint-occurrence inequality (Section 2.2, Proposition 2.3).
- **Landon, Sosoe, and Yau (2019, `arXiv:1609.09011v4`) `[LSY]`:** Theorem 2.2 / Eq. (2.9) compares smooth fixed-$k$ tests on regular deformed backgrounds; in `AuxGaussianDeformedGOEInputs.lsy_fixed_energy_comparison`, this is combined with this paper's smooth-test-to-Laplace argument (Section 5.3) to compare the deformed GOE block (at scale $n\rho_{\mathrm{fc}}$ after centering at $E$ and dividing by $h$) against a fixed diverging undeformed GOE reference sequence `lapGOE L`.
- **Valkó and Virág (2009) `[VV]` & Aizenman–Peled–Schenker–Shamis–Sodin (2015) `[APSSS]`:** `[VV]` Theorem 1 defines the GOE bulk limit $\mathcal{S}_1 = \operatorname{Sine}_1 / (2\pi)$; `[APSSS]` Theorem 2 bounds undeformed GOE factorial moments; `[VV]` Proposition 9, Remark 10, Corollary 11, and Theorems 5 & 13 supply stationarity, simplicity, unit intensity, and bi-infinite points for `Corollary 1.2`.
- **Single-site replacement:** `ReplacementBridgeInputs.single_site_step_bound` averages over the exceptional background event of overwhelming smallness; the unconditional measure-theoretic two-moment Taylor bound with unbounded tails is proved separately in `sec_6_taylor_two_moment_matching_measure`.

## 4. Proof Routes Differing Slightly from Printed Prose

- `cor_1_2_length_bias_integral` evaluates $\int_{\mathbb{R}} |[x, x+s] \cap [0,1]|\,dx = s$ by splitting $[-s, 1]$ at $\min(0, 1 - s)$ and $\max(0, 1 - s)$ into three explicit linear interval integrals rather than invoking Tonelli/Fubini on $\mathbb{R} \times [0,1]$; the resulting identity is identical.
- `sec_5_3_free_convolution_uhp_unique` establishes equality from the vanishing sum of squared distances $\sum_i \|a_i - \overline{b_i}\|^2 = 0$ rather than invoking the Cauchy–Schwarz equality case directly.

## 5. Independent Verification Summary

All 39 mapped declarations were independently verified under Lean `v4.35.0` (toolchain commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, read-only pinned Mathlib `v4.35.0` package pool):

- **Clean build and axiom audit:** `./scripts/check.sh` passed from an empty build directory (`36.27 s`, peak RSS `3,758,380 KiB` / ~3.58 GiB, empty `git status` after completion). `lake env lean PrintAxioms.lean` and an independent 39-declaration `#print axioms` probe confirmed all 39 mapped declarations depend solely on Lean's standard axioms (`38` use `propext`, `Classical.choice`, and `Quot.sound`; `sec_6_falling_factorial_interlacing` uses `propext` and `Quot.sound`; `0` custom axioms, `0` errors). All 39 theorem signatures in `Anderson3DGOE/Paper/Statements.lean` match `comparator/Challenge.lean` with zero type differences.
- **Native compiled-module replays (distinct from exported target checks):** The root module `Anderson3DGOE` declares `0` constants. Both native `leanchecker` (`sha256: 12c38901cdbfab178f1bf6145dd30012e9a3b2c11ca695292a5884fa3cbaddb6`) and the separate native `leanchecker-paranoid` (`sha256: ca74d1e9a856149ed05acb600d8931a574dd9f465745beeaf93e3de7b7cbe274`) replayed all 9 nonempty leaf modules (`9/9 PASS` each; max module RSS `3,350,332 KiB` and `3,232,460 KiB`).
- **Split-file declaration inventory and all-module export checks:** Enumerating `.olean`, `.olean.server`, and `.olean.private` across all 10 library modules yielded `389` inventory entries representing `388` distinct safe names (`torusSites.eq_1` appears twice in the per-module inventory and once in the export) and `0` skipped `unsafe`/`partial` compiler helpers. All `388/388` distinct safe names (`389/389` inventory entries) appear in the all-module `leanexport` file (`41,819` declaration records, `0` missing; declared axioms `propext`, `Quot.sound`, `Classical.choice` only). All seven export checker runs passed on this export (representing six distinct checker modes/versions across five kernel implementations):
  1. `leanchecker --from-export`: PASS (`48.52 s`).
  2. `leanchecker-paranoid --from-export`: PASS (`61.22 s`).
  3. `lean4lean --import`: PASS (`41,816` declarations checked).
  4. `con-leche --verified`: PASS (`41,819` declarations accepted).
  5. `con-ron --verified`: PASS (`41,819` declarations accepted).
  6. Bundled `nanoda_bin` (version `0.4.19`, strict 3-axiom config): PASS (`43,726` declarations checked, `1` axiom-print diagnostic, `0` typechecker errors).
  7. Standalone `nanoda_bin` (version `0.4.32`, strict 3-axiom config): PASS (`43,726` declarations checked, `1` axiom-print diagnostic, `0` typechecker errors).
  *(Bundled NanoDa 0.4.19 and standalone NanoDa 0.4.32 are two versions of one implementation; `leanchecker` and `leanchecker-paranoid` are two executables/modes of the C++ kernel.)*
- **`lake comparator` checks on all 39 exported targets (distinct from native module replay and all-module export):**
  1. Standard `lake comparator`: PASS (`Your solution is okay!`, `2` checker invocations: bundled NanoDa `0.4.19` and Lean default kernel).
  2. `lake comparator --paranoid`: PASS (`Your solution is okay!`, `7` checker invocations: bundled NanoDa `0.4.19` twice, `leanchecker-paranoid --from-export`, `lean4lean` `41,682` decls, `con-leche --verified` `41,685` decls, `con-ron --verified` `41,685` decls, and Lean default kernel).
  3. Standalone NanoDa `0.4.32` comparator run (`enable_nanoda: false`, `external_kernels.nanoda` pointing to `nanoda_bin` `0.4.32`): PASS (`Your solution is okay!`, `2` checker invocations: standalone NanoDa `0.4.32` and Lean default kernel).
- **Source hygiene:** All 11 Lean source files passed `scripts.source_requirements.inspect_lean_sources` (`0` errors, `module` headers verified).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
