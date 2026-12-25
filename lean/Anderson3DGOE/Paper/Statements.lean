-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Defs.Model
public import Anderson3DGOE.Defs.PointProcess
public import Anderson3DGOE.Defs.Inputs
public import Anderson3DGOE.Defs.ConcreteModel
public import Anderson3DGOE.Concrete.StageInterfaces
import Anderson3DGOE.Proofs.ModelScales
import Anderson3DGOE.Proofs.MatrixResolvent
import Anderson3DGOE.Proofs.ReplacementTaylor
import Anderson3DGOE.Proofs.CovarianceAndFreeConv
import Anderson3DGOE.Proofs.MainDeductions

@[expose] public section

namespace Anderson3DGOE

open scoped BigOperators

/-! ### Part I: Main Theorems and Corollaries (Section 1) -/

/-- Theorem 1.1(a) (unfolded point-process convergence and density of states):
There is `λ_0 > 0` such that, for each fixed `0 < λ < λ_0`, the infinite-volume uniform
density of states `ρ_λ` is continuous and strictly positive on `I_3 = (-6 + e_2/2, -6 + e_2)`
(`e_2 ∈ (0, 1/100)`), and for each fixed `E ∈ I_3`, the unfolded eigenvalue point measures
`𝒳_N = ∑_{i=1}^N δ_{N ρ_λ(E) (λ_i(H) - E)}` of the 3D periodic-cube uniform Anderson model
converge in distribution for the vague topology (via Laplace functionals) to the unit-intensity
GOE bulk process `𝒮_1 = Sine_1 / (2π)` as arbitrary integer `L → ∞`. -/
theorem theorem_1_1_point_process_conv (T : AndersonTheory) (I : PaperInputs T) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ lam : ℝ, 0 < lam → lam < lam₀ →
        ContinuousOn (T.rho lam) (I3 T.e₂) ∧
        (∀ E : ℝ, E ∈ I3 T.e₂ → 0 < T.rho lam E) ∧
        (∀ E : ℝ, E ∈ I3 T.e₂ → VagueConvViaLaplace (T.lapUnif lam E) T.lapS1) :=
  Proofs.theorem_1_1_point_process_conv_of T I
    Proofs.sec_1_1_exists_residual_index
    Proofs.sec_1_1_replacement_scale_bound
    Proofs.sec_1_1_replacement_scale_tendsto_zero
    Proofs.sec_6_telescopic_replacement_bound

/-- Theorem 1.1(b) (convergence of all fixed-order local factorial moment measures):
There is `λ_0 > 0` such that, for each fixed `0 < λ < λ_0`, each fixed `E ∈ I_3`, every fixed
`k ≥ 1`, and every `O ∈ C_c(ℝ^k)`, the expected `k`-th local factorial moment sum over ordered
tuples with distinct indices converges to that of `𝒮_1`. -/
theorem theorem_1_1_factorial_moments (T : AndersonTheory) (I : PaperInputs T) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ (lam E : ℝ) (k : ℕ) (O : (Fin k → ℝ) → ℝ),
        0 < lam → lam < lam₀ → E ∈ I3 T.e₂ → 1 ≤ k → IsCompactContK k O →
        TendstoAtTopReal (fun L => T.factMomUnif lam E L k O) (T.factMomS1 k O) :=
  Proofs.theorem_1_1_factorial_moments_of T I
    (theorem_1_1_point_process_conv T I)
    (fun lam hlam0 hlam => Proofs.lem_6_1_factorial_counts_of T I lam hlam0 hlam Proofs.sec_1_torus3_card)

/-- Corollary 1.2(a) (consecutive local level spacing law):
For `0 < λ < λ_0`, `E ∈ I_3`, any bounded interval `J` of positive length (`0 < J.length`),
and any bounded continuous test `φ`, the ratio of expected gap sums over `x ∈ 𝒳_N ∩ J`
(omitting a last point without successor) to the expected number counted converges to
`∫ φ(s) ν(ds)`, the GOE nearest-neighbor spacing law. -/
theorem corollary_1_2_window_spacings (T : AndersonTheory) (I : PaperInputs T) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ (lam E : ℝ) (J : BoundedInterval) (φ : ℝ → ℝ),
        0 < lam → lam < lam₀ → E ∈ I3 T.e₂ → 0 < J.length → IsBoundedCont φ →
        TendstoAtTopReal
          (fun L => T.expectedWindowGapSum lam E L J φ / T.expectedWindowCount lam E L J)
          (T.nuIntegral φ) :=
  Proofs.corollary_1_2_window_spacings_of T I
    (theorem_1_1_point_process_conv T I)
    (fun lam hlam0 hlam => Proofs.lem_6_1_factorial_counts_of T I lam hlam0 hlam Proofs.sec_1_torus3_card)

/-- Corollary 1.2(b) (length-biased straddling gap containing zero):
For `0 < λ < λ_0`, `E ∈ I_3`, any arbitrary fallback value `missingVal` assigned when an
endpoint is missing, and any bounded continuous test `φ`, the gap containing `0` in `𝒳_N`
converges in law to the length-biased distribution `s ν(ds)`. -/
theorem corollary_1_2_straddling_gap (T : AndersonTheory) (I : PaperInputs T) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ (lam E missingVal : ℝ) (φ : ℝ → ℝ),
        0 < lam → lam < lam₀ → E ∈ I3 T.e₂ → IsBoundedCont φ →
        TendstoAtTopReal (fun L => T.expectedStraddlingGap lam E L missingVal φ)
          (T.nuWeightedIntegral (fun s => s) φ) :=
  Proofs.corollary_1_2_straddling_gap_of T I (theorem_1_1_point_process_conv T I)

/-! ### Part II: Deduced Supporting Lemmas (Sections 5–6) -/

/-- Lemma 5.2 (microscopic bulk limit for the all-Gaussian comparison law `H^{[0]}`):
For `0 < λ < λ_0` and `E ∈ I_3`, the local unfolded point process of `H^{[0]}` (with the
uniform-model unfolding `N ρ_λ(E)`) converges to `𝒮_1`. Deduced by combining deformed-GOE
coupling & unfolding, `[LSY]` Theorem 2.2, and `[VV]` Theorem 1 / `[APSSS]` Theorem 2. -/
theorem lem_5_2_aux_gaussian_limit (T : AndersonTheory) (I : PaperInputs T)
    (lam E : ℝ) (hlam0 : 0 < lam) (hlam : lam < T.lam₀) (hE : E ∈ I3 T.e₂) :
    VagueConvViaLaplace (T.lapGauss lam E) T.lapS1 :=
  Proofs.lem_5_2_aux_gaussian_limit_of T I lam E hlam0 hlam hE

/-- Lemma 6.1 (rescaled factorial moment count bound across all comparison laws and principal
minors): For `0 < λ < λ_0`, there exists `C > 0` such that for every cube side `L` in the
valid comparison-law domain (`HasValidComparisonScale L lam`, guaranteeing cutoff `J` exists
and `v - s ≥ v/2`), every valid comparison law (every deterministic mixed Gaussian/uniform
pattern at `s = 0` and every all-Gaussian Brownian law `0 ≤ s ≤ N^{-0.9}`), every principal
minor `minor ⊆ Λ_L` (in particular the full cube `Finset.univ`), every `E ∈ I_3`, every
bounded interval `J` (including singletons of length `0`), and every positive integer `k ≥ 1`,
`0 ≤ 𝔼[(M_J(H_{law, minor}))_k] ≤ (C |J|)^k`. Proved by induction on `k` over all principal
minors from one-step interlacing and one-site spectral averaging. -/
theorem lem_6_1_factorial_counts (T : AndersonTheory) (I : PaperInputs T)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam : lam < T.lam₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] (law : ComparisonLaw L) (minor : Finset (Torus3 L))
        (E : ℝ) (J : BoundedInterval) (k : ℕ),
        HasValidComparisonScale L lam → law.IsValid → E ∈ I3 T.e₂ → 1 ≤ k →
        0 ≤ T.expectedCountFact L law minor lam E J k ∧
        T.expectedCountFact L law minor lam E J k ≤ (C * J.length) ^ k :=
  Proofs.lem_6_1_factorial_counts_of T I lam hlam0 hlam Proofs.sec_1_torus3_card

/-! ### Part III: Unconditional Concrete Mathlib Core Deductions (Sections 1–6) -/

/-- Section 1: The three-dimensional periodic cube `Λ_L = (ℤ / Lℤ)^3` has `N = L^3` sites. -/
theorem sec_1_torus3_card (L : ℕ) [NeZero L] :
    Fintype.card (Torus3 L) = torusSites L :=
  Proofs.sec_1_torus3_card L

/-- Section 1: The negative-hopping nearest-neighbor kinetic operator `H_0` on `Λ_L` has zero
diagonal for every `L : ℕ` (including `L = 1`, no self-loops). -/
theorem sec_1_hopping_diag_zero (L : ℕ) (x : Torus3 L) :
    hoppingMatrix L x x = 0 :=
  Proofs.sec_1_hopping_diag_zero L x

/-- Section 1: The negative-hopping nearest-neighbor kinetic operator `H_0` on `Λ_L` is
real symmetric. -/
theorem sec_1_hopping_isSymm (L : ℕ) :
    (hoppingMatrix L).IsSymm :=
  Proofs.sec_1_hopping_isSymm L

/-- Section 1: The nearest-neighbor Anderson Hamiltonian `H = H_0 + diag(V)` on `Λ_L` is
real symmetric for every real site potential `V`. -/
theorem sec_1_anderson_isSymm (L : ℕ) (V : Torus3 L → ℝ) :
    (andersonMatrix L V).IsSymm :=
  Proofs.sec_1_anderson_isSymm L V

/-- Section 1: For every valid `e_2 ∈ (0, 1/100)`, the delocalized interval
`I_3 = (-6 + e_2/2, -6 + e_2)` is contained in the interior `(-6, 6)` of the free band. -/
theorem sec_1_I3_subset_free_band (e₂ : ℝ) (he₂ : ValidE2 e₂) :
    I3 e₂ ⊆ Set.Ioo (-6 : ℝ) 6 :=
  Proofs.sec_1_I3_subset_free_band e₂ he₂

/-- Section 1.1 Eq. (1.1): Whenever `N^{-7/10} ≤ λ^2 / 3`, there exists a binary-digit cutoff
`J : ℕ` with `v = σ_J ∈ [N^{-7/10}, 4 N^{-7/10})`. -/
theorem sec_1_1_exists_residual_index (N : ℕ) (lam : ℝ)
    (hlam : 0 < lam) (hN : 1 ≤ N) (hscale : ((N : ℝ)) ^ (-(7 : ℝ) / 10) ≤ lam ^ 2 / 3) :
    ∃ J : ℕ, IsResidualScale N lam J :=
  Proofs.sec_1_1_exists_residual_index N lam hlam hN hscale

/-- Section 1.1 & Section 6: For `v = σ_J ∈ [N^{-7/10}, 4 N^{-7/10})`, the total
`N`-site replacement factor satisfies `N · N^{6ε} · v^{3/2} ≤ 8 N^{6ε - 1/20}`. -/
theorem sec_1_1_replacement_scale_bound (N : ℕ) (lam ε : ℝ) (J : ℕ)
    (hN : 1 ≤ N) (hJ : IsResidualScale N lam J) :
    (N : ℝ) * ((N : ℝ) ^ (6 * ε)) * (sigmaJ lam J) ^ ((3 : ℝ) / 2) ≤
      8 * ((N : ℝ) ^ (6 * ε - (1 : ℝ) / 20)) :=
  Proofs.sec_1_1_replacement_scale_bound N lam ε J hN hJ

/-- Section 6: For every `ε < 1/120`, `(L^3)^{6ε - 1/20} → 0` as `L → ∞`. -/
theorem sec_1_1_replacement_scale_tendsto_zero (ε : ℝ) (hε : ε < (1 : ℝ) / 120) :
    TendstoAtTopReal (fun L => ((torusSites L : ℝ)) ^ (6 * ε - (1 : ℝ) / 20)) 0 :=
  Proofs.sec_1_1_replacement_scale_tendsto_zero ε hε

/-- Section 1.1: For `N ≥ 2` and `v = σ_J ∈ [N^{-7/10}, 4 N^{-7/10})`, the Gaussian evolution
starts strictly before Yang–Yin's scale `N^{-3/4}`: `N^{-3/4} < v`. -/
theorem sec_1_1_gaussian_evolution_room (N : ℕ) (lam : ℝ) (J : ℕ)
    (hN : 2 ≤ N) (hJ : IsResidualScale N lam J) :
    ((N : ℝ)) ^ (-(3 : ℝ) / 4) < sigmaJ lam J :=
  Proofs.sec_1_1_gaussian_evolution_room N lam J hN hJ

/-- Section 1.1: Exact moments of the uniform residual `Unif[-√(3v), √(3v)]`: mean `0`,
variance `v` (matching `𝒩(0, v)` through second order), and third absolute moment
`(3√3 / 4) v^{3/2}`. -/
theorem sec_1_1_uniform_residual_moments (v : ℝ) (hv : 0 < v) :
    (∫ x in Set.Icc (-Real.sqrt (3 * v)) (Real.sqrt (3 * v)),
      (2 * Real.sqrt (3 * v))⁻¹ * x) = 0 ∧
    (∫ x in Set.Icc (-Real.sqrt (3 * v)) (Real.sqrt (3 * v)),
      (2 * Real.sqrt (3 * v))⁻¹ * x ^ 2) = v ∧
    (∫ x in Set.Icc (-Real.sqrt (3 * v)) (Real.sqrt (3 * v)),
      (2 * Real.sqrt (3 * v))⁻¹ * |x| ^ 3) = (3 * Real.sqrt 3 / 4) * v ^ ((3 : ℝ) / 2) :=
  Proofs.sec_1_1_uniform_residual_moments v hv

/-- Section 1.1: Uniform-in-`N` single-site density bound for the Gaussian-mixture comparison
law `U_x + B_x(v - s)`: for `v = σ_J` and `0 ≤ s ≤ v/2`, `p(x) ≤ 4 / λ` for all `x ∈ ℝ`,
independently of `J` and `N`. -/
theorem sec_1_1_gauss_mixture_density_bound (lam : ℝ) (J : ℕ) (v s x : ℝ)
    (hlam : 0 < lam) (hv : v = sigmaJ lam J) (hs0 : 0 ≤ s) (hs : s ≤ v / 2) :
    gaussMixtureDensity lam J (v - s) x ≤ 4 / lam :=
  Proofs.sec_1_1_gauss_mixture_density_bound lam J v s x hlam hv hs0 hs

/-- Section 2 (Proof of Proposition 2.1): Whenever `0 ≤ s ≤ σ / 80` and `σ > 0`, the
retained variance ratio `ϑ = (σ/4 - s)/(σ - s)` stays inside `[0.24, 0.625]`. -/
theorem sec_2_retained_variance_ratio (sig s : ℝ)
    (hs0 : 0 ≤ s) (hs : s ≤ sig / 80) (hsig : 0 < sig) :
    (24 : ℝ) / 100 ≤ retainedRatio sig s ∧ retainedRatio sig s ≤ (625 : ℝ) / 1000 :=
  Proofs.sec_2_retained_variance_ratio sig s hs0 hs hsig

/-- Section 2.1 (Proof of Proposition 2.2): For `0 < a < 0.005`, `δ' = 0.85 a`, and
`κ' = 0.005 δ'`, both constant-mode exponent inequalities `(1 - a)(1 + δ' + κ') < 1` and
`δ' + κ' < (1 + δ') / 3` hold strictly. -/
theorem sec_2_prop_2_2_exponents (a : ℝ) (ha0 : 0 < a) (ha : a < (5 : ℝ) / 1000) :
    (1 - a) * (1 + (85 : ℝ) / 100 * a + (5 : ℝ) / 1000 * ((85 : ℝ) / 100 * a)) < 1 ∧
    (85 : ℝ) / 100 * a + (5 : ℝ) / 1000 * ((85 : ℝ) / 100 * a) <
      (1 + (85 : ℝ) / 100 * a) / 3 :=
  Proofs.sec_2_prop_2_2_exponents a ha0 ha

/-- Section 3 Eq. (3.1) (rectangular Schur lift identity):
For a symmetric block matrix `M` on `α ⊕ β` with inverse `G = M^{-1}` (`M * G = 1`,
`Mᵀ = M`), and a left inverse `L_B` of the terminal-column block `M_{·B}` (`L_B * M_{·B} = 1`),
setting `J = [I_α; -L_B M_{·A}]` and `W = [0; L_B]` yields the exact lift identity
`G = J G_AA Jᵀ + J (W_{·A})ᵀ + W`. -/
theorem sec_3_rect_schur_lift {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (M_AA : Matrix α α ℂ) (M_AB : Matrix α β ℂ) (M_BA : Matrix β α ℂ) (M_BB : Matrix β β ℂ)
    (G_AA : Matrix α α ℂ) (G_AB : Matrix α β ℂ) (G_BA : Matrix β α ℂ) (G_BB : Matrix β β ℂ)
    (L_A : Matrix β α ℂ) (L_B : Matrix β β ℂ)
    (hSymmM : (Matrix.fromBlocks M_AA M_AB M_BA M_BB).transpose =
      Matrix.fromBlocks M_AA M_AB M_BA M_BB)
    (hInv : Matrix.fromBlocks M_AA M_AB M_BA M_BB *
      Matrix.fromBlocks G_AA G_AB G_BA G_BB = 1)
    (hInvR : Matrix.fromBlocks G_AA G_AB G_BA G_BB *
      Matrix.fromBlocks M_AA M_AB M_BA M_BB = 1)
    (hLeftInv : L_A * M_AB + L_B * M_BB = 1) :
    let J_B : Matrix β α ℂ := -(L_A * M_AA + L_B * M_BA)
    let J_full : Matrix (α ⊕ β) α ℂ := fun i j => Sum.casesOn i (fun a => (1 : Matrix α α ℂ) a j) (fun b => J_B b j)
    let W_full : Matrix (α ⊕ β) (α ⊕ β) ℂ := Matrix.fromBlocks 0 0 L_A L_B
    let W_colA : Matrix (α ⊕ β) α ℂ := fun i j => W_full i (Sum.inl j)
    Matrix.fromBlocks G_AA G_AB G_BA G_BB =
      J_full * G_AA * J_full.transpose + J_full * W_colA.transpose + W_full :=
  Proofs.sec_3_rect_schur_lift M_AA M_AB M_BA M_BB G_AA G_AB G_BA G_BB L_A L_B hSymmM hInv hInvR hLeftInv

/-- Section 3 (Proposition 3.1 eigenvector delocalization step):
For nonnegative spectral weights `w_i = |ψ_i(x)|^2` and `y > 0`, each single eigenmode
satisfies `w_k ≤ y · Im(∑_i w_i (λ_i - λ_k - i y)^{-1})`. -/
theorem sec_3_eigenvector_deloc_from_resolvent {ι : Type*} [Fintype ι]
    (evals weights : ι → ℝ) (hw : ∀ i : ι, 0 ≤ weights i) (k : ι) (y : ℝ) (hy : 0 < y) :
    weights k ≤
      y * (∑ i : ι, (weights i : ℂ) * (((evals i - evals k : ℝ) : ℂ) - (y : ℂ) * Complex.I)⁻¹).im :=
  Proofs.sec_3_eigenvector_deloc_from_resolvent evals weights hw k y hy

/-- Section 4.2 Eq. (4.3) (scalar identity): `2 (Im z)^2 = ‖z‖^2 - Re(z^2)` for all `z ∈ ℂ`. -/
theorem sec_4_2_physical_comparison_scalar (z : ℂ) :
    2 * z.im ^ 2 = ‖z‖ ^ 2 - (z ^ 2).re :=
  Proofs.sec_4_2_physical_comparison_scalar z

/-- Section 4.2 Eq. (4.3) (trace identity): For complex symmetric `G`, `S = Im G`, and real
diagonal `D_b = diag(b)`, `2 h Tr(S D_b S D_b) = bᵀ (F - Re K) b` where `F_{ij} = h |G_{ij}|^2`
and `K_{ij} = h G_{ij}^2`. -/
theorem sec_4_2_physical_comparison_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (hSymm : G.transpose = G) (h : ℝ) (b : ι → ℝ) :
    2 * h * Matrix.trace
      (G.map Complex.im * Matrix.diagonal b * G.map Complex.im * Matrix.diagonal b) =
      ∑ i : ι, ∑ j : ι, b i * (h * ‖G i j‖ ^ 2 - h * ((G i j) ^ 2).re) * b j :=
  Proofs.sec_4_2_physical_comparison_trace G hSymm h b

/-- Section 4.3 (fourth-order covariance tensor site-basis expansion):
For any real orthonormal eigenbasis `ψ` (rows `ψ i x`) and symmetric eigenbasis matrix `U`,
the tensor contraction `⟨𝒟, U^{⊗ 4} 𝒟⟩` equals
`N^2 ∑_{i,j} V_{ij}^4 - 6 c_N N ∑_i (V^2)_{ii}^2 + 3 c_N^2 (Tr V^2)^2 + 6 c_N^2 Tr V^4`
in the site basis `V = ψᵀ U ψ`. -/
theorem sec_4_3_cov_tensor_site_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N cN : ℝ) (ψ : ι → ι → ℝ)
    (hOrtho : ∀ i j : ι, ∑ x : ι, ψ i x * ψ j x = kronDelta i j)
    (hComplete : ∀ x y : ι, ∑ i : ι, ψ i x * ψ i y = kronDelta x y)
    (U : Matrix ι ι ℝ) (hSymm : U.transpose = U) :
    covEigenContraction N cN ψ U = covSiteExpansion N cN (toSiteBasis ψ U) :=
  Proofs.sec_4_3_cov_tensor_site_expansion N cN ψ hOrtho hComplete U hSymm

/-- Section 4.3 (leading-order mixing cancellation in `𝒱(h S)`):
For `J_4 = (3/4) B_*^2`, `B_* = (N b) / l`, `2 h diag(S^2) = (N m / l) q`, and
`2 h Tr(S^2) = (N m)^2 / l`, the normalized leading three terms of `(N h)^{-2} 𝒱(h S)`
simplify algebraically to `(3/4) (N / l)^2 (b - c_N m^2)^2`. -/
theorem sec_4_3_cov_mixing_cancellation (N cN l m b : ℝ) (hN : N ≠ 0) (hl : l ≠ 0) :
    (3 : ℝ) / 4 * (N * b / l) ^ 2
      - 6 * cN / (4 * N) * (N * m / l) ^ 2 * (N * b)
      + 3 * cN ^ 2 / 4 * (N * m ^ 2 / l) ^ 2 =
    (3 : ℝ) / 4 * (N / l) ^ 2 * (b - cN * m ^ 2) ^ 2 :=
  Proofs.sec_4_3_cov_mixing_cancellation N cN l m b hN hl

/-- Section 5.2 (one-dimensional Hellinger affinity lower bound for deformed GOE coupling):
For `|u| ≤ 1/2`, the relative Gaussian Hellinger affinity satisfies
`exp(-u^2) ≤ (1 + u)^{1/4} / (1 + u/2)^{1/2}`. -/
theorem sec_5_2_hellinger_affinity_1d (u : ℝ) (hu : |u| ≤ (1 : ℝ) / 2) :
    Real.exp (-(u ^ 2)) ≤ (1 + u) ^ ((1 : ℝ) / 4) / (1 + u / 2) ^ ((1 : ℝ) / 2) :=
  Proofs.sec_5_2_hellinger_affinity_1d u hu

/-- Section 5.2 (product Hellinger affinity lower bound):
For finite relative eigenvalues `u_i` with `|u_i| ≤ 1/2`,
`exp(-∑_i u_i^2) ≤ ∏_i (1 + u_i)^{1/4} / (1 + u_i/2)^{1/2}`. -/
theorem sec_5_2_hellinger_affinity_prod {ι : Type*} [Fintype ι]
    (u : ι → ℝ) (hu : ∀ i : ι, |u i| ≤ (1 : ℝ) / 2) :
    Real.exp (-(∑ i : ι, (u i) ^ 2)) ≤
      ∏ i : ι, ((1 + u i) ^ ((1 : ℝ) / 4) / (1 + u i / 2) ^ ((1 : ℝ) / 2)) :=
  Proofs.sec_5_2_hellinger_affinity_prod u hu

/-- Section 5.3 (uniqueness of the free convolution transform in the upper half-plane):
For `T > 0`, real `D_i` and `u_0`, there is at most one solution `m ∈ ℂ_+` (`Im m > 0`) to
the free-convolution self-consistent equation `m = n^{-1} ∑_i (D_i - u_0 - T m)^{-1}`. -/
theorem sec_5_3_free_convolution_uhp_unique {ι : Type*} [Fintype ι] [Nonempty ι]
    (D : ι → ℝ) (u₀ T : ℝ) (hT : 0 < T) (m₁ m₂ : ℂ)
    (hm₁ : 0 < m₁.im) (hm₂ : 0 < m₂.im)
    (heq₁ : m₁ = ((Fintype.card ι : ℂ))⁻¹ *
      ∑ i : ι, (((D i - u₀ : ℝ) : ℂ) - (T : ℂ) * m₁)⁻¹)
    (heq₂ : m₂ = ((Fintype.card ι : ℂ))⁻¹ *
      ∑ i : ι, (((D i - u₀ : ℝ) : ℂ) - (T : ℂ) * m₂)⁻¹) :
    m₁ = m₂ :=
  Proofs.sec_5_3_free_convolution_uhp_unique D u₀ T hT m₁ m₂ hm₁ hm₂ heq₁ heq₂

/-- Section 6 (Proof of Lemma 6.1): Falling-factorial interlacing step: for `k ≥ 1` and
`m - 1 ≤ m'`, `(m)_k ≤ m · (m')_{k - 1}`. -/
theorem sec_6_falling_factorial_interlacing (m m' k : ℕ) (hk : 1 ≤ k) (hm : m - 1 ≤ m') :
    fallingFactorial m k ≤ m * fallingFactorial m' (k - 1) :=
  Proofs.sec_6_falling_factorial_interlacing m m' k hk hm

/-- Section 6 (Proof of Theorem 1.1): Exact Poisson-kernel identity for the unfolded resolvent:
`Im((λ - E - (u + i b)/(N ρ))^{-1}) / (π N ρ) = p_b(N ρ (λ - E) - u)`. -/
theorem sec_6_poisson_resolvent_identity (lam E Nrho u b : ℝ)
    (hNrho : 0 < Nrho) (hb : 0 < b) :
    ((((((lam - E : ℝ) : ℂ) - ((u : ℂ) + (b : ℂ) * Complex.I) / (Nrho : ℂ))⁻¹).im) /
      (Real.pi * Nrho)) =
    poissonKernel b (Nrho * (lam - E) - u) :=
  Proofs.sec_6_poisson_resolvent_identity lam E Nrho u b hNrho hb

/-- Section 6 (Proof of Theorem 1.1): Vertical spectral denominator ratio bound:
for `0 < η ≤ y`, `|((λ - u - iη)^{-1} - (λ - u - iy)^{-1})| ≤ (y / η) Im((λ - u - iy)^{-1})`. -/
theorem sec_6_resolvent_vertical_lipschitz_scalar (lam u η y : ℝ)
    (hη : 0 < η) (hηy : η ≤ y) :
    ‖((((lam - u : ℝ) : ℂ) - (η : ℂ) * Complex.I)⁻¹ -
      (((lam - u : ℝ) : ℂ) - (y : ℂ) * Complex.I)⁻¹)‖ ≤
    (y / η) * ((((lam - u : ℝ) : ℂ) - (y : ℂ) * Complex.I)⁻¹).im :=
  Proofs.sec_6_resolvent_vertical_lipschitz_scalar lam u η y hη hηy

/-- Section 6 (Proof of Theorem 1.1): Exact Sherman–Morrison rank-one diagonal resolvent
identity `R'_{xx} = R_{xx} / (1 + (w' - w) R_{xx})`. -/
theorem sec_6_sherman_morrison_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M₀ R R' : Matrix ι ι ℂ) (x : ι) (w w' : ℂ)
    (hR : rankOneUpdate M₀ x w * R = 1)
    (hR' : rankOneUpdate M₀ x w' * R' = 1)
    (hRL : R * rankOneUpdate M₀ x w = 1)
    (hdenom : 1 + (w' - w) * R x x ≠ 0) :
    R' x x = R x x / (1 + (w' - w) * R x x) :=
  Proofs.sec_6_sherman_morrison_diag M₀ R R' x w w' hR hR' hRL hdenom

/-- Section 6 (Proof of Theorem 1.1): Uniform-in-`w'` rank-one resolvent bound: if
`‖R_{xx}(w)‖ ≤ M` and `‖w' - w‖ · M ≤ 1/2`, then `‖R_{xx}(w')‖ ≤ 2 M`. -/
theorem sec_6_rank_one_uniform_bound (r r' w w' : ℂ) (M : ℝ)
    (hM : 0 ≤ M) (hr : ‖r‖ ≤ M) (hw : ‖w' - w‖ * M ≤ (1 : ℝ) / 2)
    (hsm : r' = r / (1 + (w' - w) * r)) :
    ‖r'‖ ≤ 2 * M :=
  Proofs.sec_6_rank_one_uniform_bound r r' w w' M hM hr hw hsm

/-- Section 6 (Proof of Theorem 1.1): Spectral Ward bound for the squared diagonal resolvent:
`|(R^2)_{xx}| = |∑_i w_i (λ_i - u - iy)^{-2}| ≤ (Im R_{xx}(u + iy)) / y` for `w_i ≥ 0`, `y > 0`. -/
theorem sec_6_resolvent_ward_sq_bound {ι : Type*} [Fintype ι]
    (evals weights : ι → ℝ) (hw : ∀ i : ι, 0 ≤ weights i) (u y : ℝ) (hy : 0 < y) :
    ‖∑ i : ι, (weights i : ℂ) * ((((evals i - u : ℝ) : ℂ) - (y : ℂ) * Complex.I)⁻¹) ^ 2‖ ≤
      (∑ i : ι, (weights i : ℂ) * (((evals i - u : ℝ) : ℂ) - (y : ℂ) * Complex.I)⁻¹).im / y :=
  Proofs.sec_6_resolvent_ward_sq_bound evals weights hw u y hy

/-- Section 6 (Proof of Theorem 1.1): Calculus `HasDerivAt` chain-rule formulas and norm
bounds for the first, second, and third derivatives of `w ↦ exp(-F(w))` when `F(w) ≥ 0`. -/
theorem sec_6_exp_neg_deriv_bounds (F d1 d2 d3 : ℝ → ℝ) (w B1 B2 B3 : ℝ)
    (hF : ∀ x : ℝ, HasDerivAt F (d1 x) x)
    (hd1 : ∀ x : ℝ, HasDerivAt d1 (d2 x) x)
    (hd2 : ∀ x : ℝ, HasDerivAt d2 (d3 x) x)
    (hFnn : 0 ≤ F w) (h1 : |d1 w| ≤ B1) (h2 : |d2 w| ≤ B2) (h3 : |d3 w| ≤ B3) :
    let g1 : ℝ → ℝ := fun x => Real.exp (-F x) * (-d1 x)
    let g2 : ℝ → ℝ := fun x => Real.exp (-F x) * (d1 x ^ 2 - d2 x)
    let g3 : ℝ → ℝ := fun x => Real.exp (-F x) * (-(d1 x ^ 3) + 3 * d1 x * d2 x - d3 x)
    HasDerivAt (fun x => Real.exp (-F x)) (g1 w) w ∧
    HasDerivAt g1 (g2 w) w ∧
    HasDerivAt g2 (g3 w) w ∧
    |g1 w| ≤ B1 ∧ |g2 w| ≤ B1 ^ 2 + B2 ∧ |g3 w| ≤ B1 ^ 3 + 3 * B1 * B2 + B3 :=
  Proofs.sec_6_exp_neg_deriv_bounds F d1 d2 d3 w B1 B2 B3 hF hd1 hd2 hFnn h1 h2 h3

/-- Section 6 (Proof of Theorem 1.1): Measure-theoretic two-moment-matching cubic Taylor
comparison bound with unbounded-tail truncation (covering both uniform and Gaussian site
residual laws): for any two probability measures `μ₁, μ₂` on `ℝ` with matching first and
second moments, any measurable `φ` bounded by `1` obeying a cubic Taylor remainder `B_3 |w|^3`
on `|w| ≤ r`, the expectation difference is bounded by the cubic moments plus the explicit
tail integrals over `|w| > r`. -/
theorem sec_6_taylor_two_moment_matching_measure
    (μ₁ μ₂ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ₁] [MeasureTheory.IsProbabilityMeasure μ₂]
    (φ : ℝ → ℝ) (a0 a1 a2 r B3 : ℝ) (hB3 : 0 ≤ B3)
    (hIntφ₁ : MeasureTheory.Integrable φ μ₁) (hIntφ₂ : MeasureTheory.Integrable φ μ₂)
    (hInt1₁ : MeasureTheory.Integrable (fun w : ℝ => w) μ₁)
    (hInt1₂ : MeasureTheory.Integrable (fun w : ℝ => w) μ₂)
    (hInt2₁ : MeasureTheory.Integrable (fun w : ℝ => w ^ 2) μ₁)
    (hInt2₂ : MeasureTheory.Integrable (fun w : ℝ => w ^ 2) μ₂)
    (hInt3₁ : MeasureTheory.Integrable (fun w : ℝ => |w| ^ 3) μ₁)
    (hInt3₂ : MeasureTheory.Integrable (fun w : ℝ => |w| ^ 3) μ₂)
    (hM1 : (∫ w : ℝ, w ∂μ₁) = ∫ w : ℝ, w ∂μ₂)
    (hM2 : (∫ w : ℝ, w ^ 2 ∂μ₁) = ∫ w : ℝ, w ^ 2 ∂μ₂)
    (hBound : ∀ w : ℝ, |φ w| ≤ 1)
    (hTaylor : ∀ w : ℝ, |w| ≤ r → |φ w - (a0 + a1 * w + a2 * w ^ 2)| ≤ B3 * |w| ^ 3) :
    |(∫ w : ℝ, φ w ∂μ₁) - (∫ w : ℝ, φ w ∂μ₂)| ≤
      B3 * ((∫ w : ℝ, |w| ^ 3 ∂μ₁) + (∫ w : ℝ, |w| ^ 3 ∂μ₂)) +
      (∫ w in {w : ℝ | r < |w|}, (1 + |a0| + |a1| * |w| + |a2| * w ^ 2) ∂μ₁) +
      (∫ w in {w : ℝ | r < |w|}, (1 + |a0| + |a1| * |w| + |a2| * w ^ 2) ∂μ₂) :=
  Proofs.sec_6_taylor_two_moment_matching_measure μ₁ μ₂ φ a0 a1 a2 r B3 hB3
    hIntφ₁ hIntφ₂ hInt1₁ hInt1₂ hInt2₁ hInt2₂ hInt3₁ hInt3₂ hM1 hM2 hBound hTaylor

/-- Section 6 (Proof of Theorem 1.1): Telescopic `N`-site replacement bound: if each single
site replacement step satisfies `|a(m + 1) - a(m)| ≤ B`, then `|a(N) - a(0)| ≤ N B`. -/
theorem sec_6_telescopic_replacement_bound (N : ℕ) (a : ℕ → ℝ) (B : ℝ)
    (hstep : ∀ m : ℕ, m < N → |a (m + 1) - a m| ≤ B) :
    |a N - a 0| ≤ (N : ℝ) * B :=
  Proofs.sec_6_telescopic_replacement_bound N a B hstep

/-- Corollary 1.2 (Proof of length-biasing): For every `s ≥ 0`,
`∫_ℝ |[x, x + s] ∩ [0, 1]| dx = s`. -/
theorem cor_1_2_length_bias_integral (s : ℝ) (hs : 0 ≤ s) :
    (∫ x : ℝ, overlapLength s x) = s :=
  Proofs.cor_1_2_length_bias_integral s hs

/-! ### Part IV: Non-Vacuity Consistency Witness -/

/-- Consistency witness: `AndersonTheory` together with `PaperInputs` is genuinely inhabited
(attests logical consistency of the abstract interface; does not construct the physical
infinite-volume Anderson model). -/
theorem anderson_theory_nonvacuous :
    ∃ T : AndersonTheory, Nonempty (PaperInputs T) :=
  Proofs.anderson_theory_nonvacuous

end Anderson3DGOE
