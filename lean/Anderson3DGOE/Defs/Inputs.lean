-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Defs.PointProcess

@[expose] public section

namespace Anderson3DGOE

open scoped BigOperators

/-! ### Explicit Named External and Stochastic Inputs (Zero Custom Declarations)

Every external published/preprint result (`[AC]` OpenAI Sept 23, 2026; `[YY]` Yang & Yin
Dec 16, 2026; `[LSY]` Landon, Sosoe & Yau 2019, arXiv:1609.09011v4; `[VV]` Valkó & Virág 2009;
`[APSSS]` Aizenman–Peled–Schenker–Shamis–Sodin 2015; `[AGH]` Arratia–Garibaldi–Hales 2015)
and every non-Mathlib multiscale/martingale/stochastic estimate from Sections 2–5 enters as
an explicit named field below.

None of our declared theorems (Theorem 1.1(a), Theorem 1.1(b), Corollary 1.2(a),
Corollary 1.2(b), Lemma 5.2, Lemma 6.1) is assumed here: each is deduced in Lean from
upstream inputs and our paper's deterministic steps. The full stochastic statements of
Propositions 2.1, 2.2, 2.3, 3.1, 4.1 and Lemma 5.1 are recorded honestly as not formalized
in full, while their deterministic algebraic, spectral, resolvent, scale, covariance, and
free-convolution cores are proved unconditionally. -/

/-- Infinite-volume uniform density-of-states regularity inputs from Section 3 (Proposition 3.1
of this paper, combining the adapted stopped exploration of `[AC]` Sections 2–8 with the
local law and infinite-volume coupling of Section 3; `[AC]` Theorem 1.1 alone gives pure
absolutely continuous spectrum on `I_3`, while continuity and positive upper/lower bounds
on `ρ_λ` are established in Section 3). -/
structure DensityOfStatesInputs (T : AndersonTheory) where
  /-- Continuity of the infinite-volume uniform density of states `ρ_λ` on `I_3(e_2)` for
  `0 < λ < λ_0`. -/
  rho_continuous_on : ∀ lam : ℝ, 0 < lam → lam < T.lam₀ →
    ContinuousOn (T.rho lam) (I3 T.e₂)
  /-- Uniform positive lower and upper bounds `0 < c_lo ≤ ρ_λ(E) ≤ C_hi` on `I_3(e_2)` for
  `0 < λ < λ_0`. -/
  rho_bounds : ∀ lam : ℝ, 0 < lam → lam < T.lam₀ →
    ∃ c_lo C_hi : ℝ, 0 < c_lo ∧ c_lo ≤ C_hi ∧
      ∀ E : ℝ, E ∈ I3 T.e₂ → c_lo ≤ T.rho lam E ∧ T.rho lam E ≤ C_hi

/-- Upstream inputs for deducing Lemma 5.2 (microscopic bulk limit for the all-Gaussian
comparison law `H^{[0]}`): separates the fresh all-site Brownian coupling & free-convolution
unfolding (Section 5.1–5.3, distinct from the conditional active-site evolution of Sections 2–4),
the fixed-energy deformed-GOE comparison of `[LSY]` Theorem 2.2 (arXiv:1609.09011v4), and the
undeformed GOE bulk limit of `[VV]` Theorem 1 + `[APSSS]` Theorem 2. -/
structure AuxGaussianDeformedGOEInputs (T : AndersonTheory) where
  /-- Sections 5.1–5.3 (fresh all-site Brownian transport of `𝔼[𝒱(P_h(E; H_t))]`, Schur
  eigenvalue matching to `o(N^{-1})`, Hellinger deformed-GOE coupling Eq. (5.2), and
  unfolding ratio convergence `n ρ_fc / (N h) → ρ_λ(E)`): `H^{[0]}` and the coupled deformed
  GOE block have asymptotically identical Laplace functionals for every `f ∈ C_c^+(ℝ)`. -/
  deformed_goe_coupling_and_unfolding : ∀ (lam E : ℝ) (f : ℝ → ℝ),
    0 < lam → lam < T.lam₀ → E ∈ I3 T.e₂ → IsNonnegCompactCont f →
    TendstoAtTopReal (fun L => T.lapGauss lam E L f - T.lapDeformedGOE lam E L f) 0
  /-- `[LSY]` Theorem 2.2 (arXiv:1609.09011v4, Eqs. (2.7)–(2.9)) on regular deformed
  backgrounds: the conditional deformed GOE block and the undeformed GOE of size `n(L)` have
  asymptotically identical Laplace functionals. -/
  lsy_fixed_energy_comparison : ∀ (lam E : ℝ) (f : ℝ → ℝ),
    0 < lam → lam < T.lam₀ → E ∈ I3 T.e₂ → IsNonnegCompactCont f →
    TendstoAtTopReal (fun L => T.lapDeformedGOE lam E L f - T.lapGOE L f) 0
  /-- `[VV]` Theorem 1 (convergence of GOE at zero scaled by `n / π` to `𝒮_1 = Sine_1 / (2π)`)
  combined with `[APSSS]` Theorem 2 (uniform factorial moment integrability): the undeformed
  GOE Laplace functionals converge to `lapS1`. -/
  vv_apsss_goe_limit : ∀ (f : ℝ → ℝ), IsNonnegCompactCont f →
    TendstoAtTopReal (fun L => T.lapGOE L f) (T.lapS1 f)

/-- One-site spectral averaging + Cauchy interlacing inputs for Lemma 6.1 (`lem:counts`).
Only the base case `k = 0` and the single-step principal-minor recursion (bounding the
`(k+1)`-st falling factorial of a principal minor `S ⊆ Λ_L` by the sum over `x ∈ S` of the
`k`-th falling factorial of the deleted-site minor `S \ {x}`) are supplied; the uniform bound
`𝔼[(M_J)_k] ≤ (C_λ |J|)^k` for all `k ≥ 1`, all principal minors `S`, all valid comparison
laws `law`, and all bounded intervals `J` is PROVED IN LEAN BY INDUCTION ON `k`. -/
structure InterlacingCountInputs (T : AndersonTheory) where
  /-- Uniform single-site density bound constant `C_dens(λ) > 0` across both comparison
  families (Section 1.1). -/
  C_dens : ℝ → ℝ
  hC_dens_pos : ∀ lam : ℝ, 0 < lam → lam < T.lam₀ → 0 < C_dens lam
  /-- Base normalization `(M_J)_0 = 1`, so `𝔼[(M_J)_0] = 1` for every minor and law. -/
  count_fact_zero : ∀ (L : ℕ) (law : ComparisonLaw L) (minor : Finset (Torus3 L))
    (lam E : ℝ) (J : BoundedInterval),
    T.expectedCountFact L law minor lam E J 0 = 1
  /-- One-step Cauchy interlacing + one-site spectral averaging recursion on principal minors
  (Section 6, Proof of Lemma 6.1): at each retained site `x ∈ minor`, conditional on the
  deleted-site minor `minor.erase x`, the diagonal spectral mass in the unscaled interval of
  length `|J| / (N ρ_λ(E))` is bounded by `C_dens(λ) |J| / (N ρ_λ(E))`, and interlacing gives
  `M^{(x)} ≥ M - 1`. Holds for every cube size `L` in the valid comparison-law domain
  `HasValidComparisonScale L lam` (guaranteeing cutoff `J` exists and `v - s ≥ v/2`). -/
  count_fact_minor_step : ∀ (L : ℕ) [NeZero L] (law : ComparisonLaw L)
    (minor : Finset (Torus3 L)) (lam E : ℝ) (J : BoundedInterval) (k : ℕ),
    HasValidComparisonScale L lam → law.IsValid →
    0 < lam → lam < T.lam₀ → E ∈ I3 T.e₂ → 0 < T.rho lam E →
    0 ≤ T.expectedCountFact L law minor lam E J (k + 1) ∧
    T.expectedCountFact L law minor lam E J (k + 1) ≤
      ∑ x ∈ minor,
        (C_dens lam / ((torusSites L : ℝ) * T.rho lam E)) * J.length *
          T.expectedCountFact L law (minor.erase x) lam E J k

/-- Site-by-site replacement and uniform-integrability bridge inputs for Theorem 1.1
(Section 6). The single-site smoothing approximation (`k = 1` consequence of Lemma 6.1),
the single-site two-moment-matching Taylor + Gaussian-tail replacement estimate (whose
measure-theoretic core is proved unconditionally in `sec_6_taylor_two_moment_matching_measure`),
and the uniform-integrability passage to `C_c(ℝ^k)` factorial moments enter here; the
`N`-site telescoping, residual-scale existence, exponent decay `N · N^{6ε} v^{3/2} → 0`,
and double-limit `ε/4` proof (`N → ∞` then `b ↓ 0`) are PROVED IN LEAN. -/
structure ReplacementBridgeInputs (T : AndersonTheory) where
  /-- Smoothing constant `C_smooth(λ) > 0` from Lemma 6.1 (`k = 1`). -/
  C_smooth : ℝ → ℝ
  hC_smooth_pos : ∀ lam : ℝ, 0 < lam → lam < T.lam₀ → 0 < C_smooth lam
  smooth_err_gauss : ∀ (lam E b : ℝ) (L : ℕ) (f : ℝ → ℝ),
    0 < lam → lam < T.lam₀ → E ∈ I3 T.e₂ → 0 < b → IsNonnegCompactCont f →
    |T.lapGauss lam E L f - T.lapSmoothedStep lam E L b f 0| ≤
      C_smooth lam * T.smoothingL1Err b f
  smooth_err_unif : ∀ (lam E b : ℝ) (L : ℕ) (f : ℝ → ℝ),
    0 < lam → lam < T.lam₀ → E ∈ I3 T.e₂ → 0 < b → IsNonnegCompactCont f →
    |T.lapUnif lam E L f - T.lapSmoothedStep lam E L b f (torusSites L)| ≤
      C_smooth lam * T.smoothingL1Err b f
  /-- Vanishing of the `L^1` Poisson smoothing error `‖p_b * f - f‖_1 → 0` as `b ↓ 0`
  for `f ∈ C_c^+(ℝ)`. -/
  smooth_l1_vanishes : ∀ (f : ℝ → ℝ), IsNonnegCompactCont f →
    ∀ δ : ℝ, 0 < δ → ∃ b : ℝ, 0 < b ∧ T.smoothingL1Err b f < δ
  /-- Single-site two-moment-matching Taylor + Gaussian-tail replacement bound at site `m < N`
  (Section 6, Proof of Theorem 1.1): conditioned on the background `M_0`, replacing one site's
  Gaussian residual of variance `v = σ_J` by a uniform residual of variance `v` changes
  `𝔼[exp(-F_b)]` by at most `C_{b,f,λ} N^{6ε} v^{3/2} + tailErr(L)` with `N · tailErr(L) → 0`. -/
  single_site_step_bound : ∀ (lam E b ε : ℝ) (f : ℝ → ℝ),
    0 < lam → lam < T.lam₀ → E ∈ I3 T.e₂ → 0 < b →
    0 < ε → ε < (1 : ℝ) / 120 → IsNonnegCompactCont f →
    ∃ (C_step : ℝ) (tailErr : ℕ → ℝ) (L₀ : ℕ),
      0 ≤ C_step ∧
      TendstoAtTopReal (fun L => (torusSites L : ℝ) * tailErr L) 0 ∧
      ∀ (L J : ℕ), L₀ ≤ L → IsResidualScale (torusSites L) lam J →
        ∀ m : ℕ, m < torusSites L →
          |T.lapSmoothedStep lam E L b f (m + 1) - T.lapSmoothedStep lam E L b f m| ≤
            C_step * ((torusSites L : ℝ)) ^ (6 * ε) * (sigmaJ lam J) ^ ((3 : ℝ) / 2) + tailErr L
  /-- Uniform integrability passage from vague (Laplace) convergence + uniform `k`-th
  factorial moment bounds (Lemma 6.1 on the full uniform model `ComparisonLaw.mixed ∅`,
  `Finset.univ`, for all valid large `L`) to convergence of fixed-order local factorial
  moment measures on `O ∈ C_c(ℝ^k)` (ordered distinct-index tuples). -/
  vague_and_bounds_imply_factMom : ∀ (lam E : ℝ),
    0 < lam → lam < T.lam₀ → E ∈ I3 T.e₂ →
    VagueConvViaLaplace (T.lapUnif lam E) T.lapS1 →
    (∃ C : ℝ, 0 < C ∧ ∀ (J : BoundedInterval) (k : ℕ) (L : ℕ) [NeZero L],
      HasValidComparisonScale L lam → 1 ≤ k →
      T.expectedCountFact L (ComparisonLaw.mixed ∅) Finset.univ lam E J k ≤ (C * J.length) ^ k) →
    ∀ (k : ℕ) (O : (Fin k → ℝ) → ℝ), 1 ≤ k → IsCompactContK k O →
      TendstoAtTopReal (fun L => T.factMomUnif lam E L k O) (T.factMomS1 k O)

/-- Continuity, stationarity, simplicity, and bi-infinite points inputs for Corollary 1.2
from Valkó–Virág (2009) `[VV]` Proposition 9, Remark 10, Corollary 11, and Theorems 5 & 13
(Section 6, Proof of Corollary 1.2). The quotient limit `(|J| ∫ φ dν) / |J| = ∫ φ dν` AND
the exact integral-geometry length-biasing identity `∫_ℝ |[x, x+s] ∩ [0, 1]| dx = s` are
PROVED IN LEAN! -/
structure GapContinuityInputs (T : AndersonTheory) where
  /-- From Theorem 1.1(a) + Lemma 6.1 (uniform integrability) + `[VV]` stationarity,
  simplicity, and bi-infiniteness (and almost-sure simplicity of finite spectra), the
  expected window gap sum over any bounded interval `J` of positive length converges to
  `|J| ∫ φ dν`, and the expected number counted converges to `|J|`. -/
  window_gap_sum_conv : ∀ (lam E : ℝ) (J : BoundedInterval) (φ : ℝ → ℝ),
    0 < lam → lam < T.lam₀ → E ∈ I3 T.e₂ → 0 < J.length → IsBoundedCont φ →
    VagueConvViaLaplace (T.lapUnif lam E) T.lapS1 →
    (∃ C : ℝ, 0 < C ∧ ∀ (J' : BoundedInterval) (k : ℕ) (L : ℕ) [NeZero L],
      HasValidComparisonScale L lam → 1 ≤ k →
      T.expectedCountFact L (ComparisonLaw.mixed ∅) Finset.univ lam E J' k ≤ (C * J'.length) ^ k) →
    TendstoAtTopReal (fun L => T.expectedWindowGapSum lam E L J φ)
      (J.length * T.nuIntegral φ)
  window_count_conv : ∀ (lam E : ℝ) (J : BoundedInterval),
    0 < lam → lam < T.lam₀ → E ∈ I3 T.e₂ → 0 < J.length →
    VagueConvViaLaplace (T.lapUnif lam E) T.lapS1 →
    (∃ C : ℝ, 0 < C ∧ ∀ (J' : BoundedInterval) (k : ℕ) (L : ℕ) [NeZero L],
      HasValidComparisonScale L lam → 1 ≤ k →
      T.expectedCountFact L (ComparisonLaw.mixed ∅) Finset.univ lam E J' k ≤ (C * J'.length) ^ k) →
    TendstoAtTopReal (fun L => T.expectedWindowCount lam E L J) J.length
  /-- From Theorem 1.1(a) + almost-sure continuity of the straddling gap on simple
  bi-infinite configurations (`[VV]` Proposition 9, Theorems 5 & 13), integrating over
  observation locations in `[0, 1]` by stationarity gives convergence of the straddling
  gap containing `0` (for any arbitrary fallback value `missingVal` when an endpoint is
  missing) to the Palm law weighted by `w(s) = ∫_ℝ |[x, x+s] ∩ [0, 1]| dx`. -/
  straddling_gap_conv_weighted : ∀ (lam E missingVal : ℝ) (φ : ℝ → ℝ),
    0 < lam → lam < T.lam₀ → E ∈ I3 T.e₂ → IsBoundedCont φ →
    VagueConvViaLaplace (T.lapUnif lam E) T.lapS1 →
    TendstoAtTopReal (fun L => T.expectedStraddlingGap lam E L missingVal φ)
      (T.nuWeightedIntegral (fun s => ∫ x : ℝ, overlapLength s x) φ)

/-- Complete bundled external and stochastic inputs for the 3D uniform Anderson Wigner-Dyson formalization. -/
structure PaperInputs (T : AndersonTheory) where
  dos : DensityOfStatesInputs T
  auxGauss : AuxGaussianDeformedGOEInputs T
  counts : InterlacingCountInputs T
  replacement : ReplacementBridgeInputs T
  gaps : GapContinuityInputs T

end Anderson3DGOE
