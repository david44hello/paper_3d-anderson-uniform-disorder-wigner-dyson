-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Defs.Model
public import Anderson3DGOE.Defs.PointProcess
public import Anderson3DGOE.Defs.Inputs
public import Anderson3DGOE.Defs.ConcreteModel
public import Anderson3DGOE.Concrete.StageInterfaces

@[expose] public section

namespace Anderson3DGOE.Concrete

/-! ### Part I: Concrete Main Paper Statements (Sections 1, 5.3, and 6) -/

/-- **Lemma 6.1 (`lem:counts`, concrete unconditional):**
Uniform falling-factorial eigenvalue count bound on every principal minor `S ⊆ Λ_L` and every
bounded interval `J` across all valid comparison laws `law`:
`𝔼[(M_J(H_{law, S}))_k] ≤ (4 |J| / (λ ρ))^k`. -/
theorem main_lemma_6_1_factorial_counts (L : ℕ) [NeZero L] (law : ComparisonLaw L)
    (lam E rhoE : ℝ) (J_cut : ℕ)
    (hlam : 0 < lam) (hscale : HasValidComparisonScale L lam)
    (hJ_cut : IsResidualScale (torusSites L) lam J_cut) (hvalid : law.IsValid)
    (hrho : 0 < rhoE) (J : BoundedInterval) (k : ℕ) (S : Finset (Torus3 L)) :
    0 ≤ concreteExpectedFallingCount L (comparisonProductLaw L law lam J_cut) S E rhoE J k ∧
    concreteExpectedFallingCount L (comparisonProductLaw L law lam J_cut) S E rhoE J k ≤
      ((4 / (lam * rhoE)) * J.length) ^ k := by
  sorry

/-- **Lemma 6.1 (integrability witness, concrete unconditional):**
Bochner integrability of `V ↦ (M_J(H_{law, S}))_k` under `comparisonProductLaw L law lam J_cut`,
confirming `concreteExpectedFallingCount` is a genuine finite expectation. -/
theorem integrable_fallingFactorial_unfoldedMinorCount (L : ℕ) [NeZero L]
    (law : ComparisonLaw L) (S : Finset (Torus3 L)) (lam E rhoE : ℝ) (J_cut : ℕ)
    (hlam : 0 < lam) (hrho : 0 < rhoE) (J : BoundedInterval) (k : ℕ) :
    MeasureTheory.Integrable (fun V : Torus3 L → ℝ =>
      (fallingFactorial (unfoldedMinorCount L S E rhoE J V) k : ℝ))
      (comparisonProductLaw L law lam J_cut) := by
  sorry

/-- **Lemma 5.2 (`lem:aux`, concrete):**
Given explicit named hypotheses `P31 : Prop31Concrete` (Sections 2–3), `S1 : ConcreteSine1`
and `ext : ExternalRMTInputs S1` (`[VV]`/`[APSSS]`), and `aux : Sec5AuxCouplingConcrete P31 S1`
(Sections 4–5.2 + `[LSY]`), the concrete unfolded eigenvalue Laplace functionals of the
all-Gaussian-residual comparison model `H^{[0]}` converge to `S1.laplace` for all
`0 < λ < P31.lam₀` and `E ∈ I_3(P31.e₂)`. -/
theorem main_lemma_5_2_aux_gaussian_limit
    (P31 : Prop31Concrete) (S1 : ConcreteSine1)
    (ext : ExternalRMTInputs S1) (aux : Sec5AuxCouplingConcrete P31 S1)
    (lam E : ℝ) (hlam0 : 0 < lam) (hlam : lam < P31.lam₀) (hE : E ∈ I3 P31.e₂) :
    VagueConvViaLaplace
      (concreteGaussLaplace lam E (P31.rho lam E) (residualIndexSeq lam)) S1.laplace := by
  sorry

/-- **Theorem 1.1(a) (`thm:main` part 1, concrete):**
Given explicit named hypotheses `P31 : Prop31Concrete` (Sections 2–3), `S1 : ConcreteSine1`
and `ext : ExternalRMTInputs S1` (`[VV]`/`[APSSS]`), and `aux : Sec5AuxCouplingConcrete P31 S1`
(Sections 4–5.2 + `[LSY]`), there exists `λ_0 > 0` such that for every `0 < λ < λ_0`, the
uniform DOS `ρ_λ` is continuous and strictly positive on `I_3(e_2)`, and for every
`E ∈ I_3(e_2)`, the concrete unfolded eigenvalue point process `𝒳_N` of the 3D uniform Anderson
model converges vaguely in distribution (via Laplace functionals on `C_c^+(ℝ)`) to `S1`. -/
theorem main_theorem_1_1_a
    (P31 : Prop31Concrete) (S1 : ConcreteSine1)
    (ext : ExternalRMTInputs S1) (aux : Sec5AuxCouplingConcrete P31 S1) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ lam : ℝ, 0 < lam → lam < lam₀ →
        ContinuousOn (P31.rho lam) (I3 P31.e₂) ∧
        (∀ E : ℝ, E ∈ I3 P31.e₂ → 0 < P31.rho lam E) ∧
        (∀ E : ℝ, E ∈ I3 P31.e₂ →
          VagueConvViaLaplace (concreteUnifLaplace lam E (P31.rho lam E)) S1.laplace) := by
  sorry

/-- **Theorem 1.1(b) (`thm:main` part 2, concrete):**
Given explicit named hypotheses `P31 : Prop31Concrete` (Sections 2–3), `S1 : ConcreteSine1`
and `ext : ExternalRMTInputs S1` (`[VV]`/`[APSSS]`), and `aux : Sec5AuxCouplingConcrete P31 S1`
(Sections 4–5.2 + `[LSY]`), there exists `λ_0 > 0` such that for every `0 < λ < λ_0`, every
`E ∈ I_3(e_2)`, every `k ≥ 1`, and every `O ∈ C_c(ℝ^k)`, the concrete ordered distinct-index
`k`-th local factorial moments converge to `S1.factMom k O`. -/
theorem main_theorem_1_1_b
    (P31 : Prop31Concrete) (S1 : ConcreteSine1)
    (ext : ExternalRMTInputs S1) (aux : Sec5AuxCouplingConcrete P31 S1) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ (lam E : ℝ) (k : ℕ) (O : (Fin k → ℝ) → ℝ),
        0 < lam → lam < lam₀ → E ∈ I3 P31.e₂ → 1 ≤ k → IsCompactContK k O →
        TendstoAtTopReal (concreteUnifFactMom lam E (P31.rho lam E) k O) (S1.factMom k O) := by
  sorry

/-- **Corollary 1.2(a) (`cor:gaps` part 1, concrete):**
Given explicit named hypotheses `P31 : Prop31Concrete` (Sections 2–3), `S1 : ConcreteSine1`
and `ext : ExternalRMTInputs S1` (`[VV]`/`[APSSS]`), and `aux : Sec5AuxCouplingConcrete P31 S1`
(Sections 4–5.2 + `[LSY]`), there exists `λ_0 > 0` such that for every `0 < λ < λ_0`, every
`E ∈ I_3(e_2)`, every bounded interval `J` of positive length, and every bounded continuous
`φ : ℝ → ℝ`, the ratio of expected concrete window gap sum to expected window gap count
converges to `S1.nuIntegral φ`. -/
theorem main_corollary_1_2_a
    (P31 : Prop31Concrete) (S1 : ConcreteSine1)
    (ext : ExternalRMTInputs S1) (aux : Sec5AuxCouplingConcrete P31 S1) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ (lam E : ℝ) (J : BoundedInterval) (φ : ℝ → ℝ),
        0 < lam → lam < lam₀ → E ∈ I3 P31.e₂ → 0 < J.length → IsBoundedCont φ →
        TendstoAtTopReal
          (fun L => concreteUnifWindowGapSum lam E (P31.rho lam E) J φ L /
            concreteUnifWindowGapCount lam E (P31.rho lam E) J L)
          (S1.nuIntegral φ) := by
  sorry

/-- **Corollary 1.2(b) (`cor:gaps` part 2, concrete):**
Given explicit named hypotheses `P31 : Prop31Concrete` (Sections 2–3), `S1 : ConcreteSine1`
and `ext : ExternalRMTInputs S1` (`[VV]`/`[APSSS]`), and `aux : Sec5AuxCouplingConcrete P31 S1`
(Sections 4–5.2 + `[LSY]`), there exists `λ_0 > 0` such that for every `0 < λ < λ_0`, every
`E ∈ I_3(e_2)`, every fallback value `missingVal : ℝ`, and every bounded continuous
`φ : ℝ → ℝ`, the concrete straddling gap containing zero converges in law to the length-biased
spacing distribution `S1.nuWeightedIntegral id φ`. -/
theorem main_corollary_1_2_b
    (P31 : Prop31Concrete) (S1 : ConcreteSine1)
    (ext : ExternalRMTInputs S1) (aux : Sec5AuxCouplingConcrete P31 S1) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ (lam E missingVal : ℝ) (φ : ℝ → ℝ),
        0 < lam → lam < lam₀ → E ∈ I3 P31.e₂ → IsBoundedCont φ →
        TendstoAtTopReal
          (concreteUnifStraddlingGap lam E (P31.rho lam E) missingVal φ)
          (S1.nuWeightedIntegral id φ) := by
  sorry

/-- **Combined Headline Theorem (`Theorem 1.1(a,b)` & `Corollary 1.2(a,b)` with shared `λ_0`):**
Given explicit named hypotheses `P31 : Prop31Concrete` (Sections 2–3), `S1 : ConcreteSine1`
and `ext : ExternalRMTInputs S1` (`[VV]`/`[APSSS]`), and `aux : Sec5AuxCouplingConcrete P31 S1`
(Sections 4–5.2 + `[LSY]`), there exists a single common `λ_0 > 0` such that for every
`0 < λ < λ_0` and every `E ∈ I_3(e_2)`, continuity and strict positivity of `ρ_λ`, vague
point-process convergence, all fixed-order local factorial moment limits, window-averaged
consecutive spacing convergence, and length-biased straddling gap convergence all hold
simultaneously on the concrete 3D uniform Anderson model. -/
theorem main_theorem_1_1_and_corollary_1_2
    (P31 : Prop31Concrete) (S1 : ConcreteSine1)
    (ext : ExternalRMTInputs S1) (aux : Sec5AuxCouplingConcrete P31 S1) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ lam : ℝ, 0 < lam → lam < lam₀ →
        ContinuousOn (P31.rho lam) (I3 P31.e₂) ∧
        (∀ E : ℝ, E ∈ I3 P31.e₂ → 0 < P31.rho lam E) ∧
        (∀ E : ℝ, E ∈ I3 P31.e₂ →
          VagueConvViaLaplace (concreteUnifLaplace lam E (P31.rho lam E)) S1.laplace) ∧
        (∀ (E : ℝ) (k : ℕ) (O : (Fin k → ℝ) → ℝ),
          E ∈ I3 P31.e₂ → 1 ≤ k → IsCompactContK k O →
          TendstoAtTopReal (concreteUnifFactMom lam E (P31.rho lam E) k O) (S1.factMom k O)) ∧
        (∀ (E : ℝ) (J : BoundedInterval) (φ : ℝ → ℝ),
          E ∈ I3 P31.e₂ → 0 < J.length → IsBoundedCont φ →
          TendstoAtTopReal
            (fun L => concreteUnifWindowGapSum lam E (P31.rho lam E) J φ L /
              concreteUnifWindowGapCount lam E (P31.rho lam E) J L)
            (S1.nuIntegral φ)) ∧
        (∀ (E missingVal : ℝ) (φ : ℝ → ℝ),
          E ∈ I3 P31.e₂ → IsBoundedCont φ →
          TendstoAtTopReal
            (concreteUnifStraddlingGap lam E (P31.rho lam E) missingVal φ)
            (S1.nuWeightedIntegral id φ)) := by
  sorry

/-! ### Part II: Concrete External-Interface Non-Vacuity Witness -/

/-- Unconditional concrete non-vacuity witness: `ConcreteSine1` and `ExternalRMTInputs` are
jointly inhabited (via the stationary shifted integer lattice on `[0, 1)`). -/
theorem external_interfaces_nonvacuous :
    Nonempty (Σ S1 : ConcreteSine1.{0}, ExternalRMTInputs S1) := by
  sorry

end Anderson3DGOE.Concrete

namespace Anderson3DGOE

open scoped BigOperators

/-! ### Part III: Unconditional Concrete Mathlib Core Deductions (Sections 1–6) -/

/-- Section 1: The three-dimensional periodic cube `Λ_L = (ℤ / Lℤ)^3` has `N = L^3` sites. -/
theorem sec_1_torus3_card (L : ℕ) [NeZero L] :
    Fintype.card (Torus3 L) = torusSites L := by
  sorry

/-- Section 1: The negative-hopping nearest-neighbor kinetic operator `H_0` on `Λ_L` has zero
diagonal for every `L : ℕ` (including `L = 1`, no self-loops). -/
theorem sec_1_hopping_diag_zero (L : ℕ) (x : Torus3 L) :
    hoppingMatrix L x x = 0 := by
  sorry

/-- Section 1: The negative-hopping nearest-neighbor kinetic operator `H_0` on `Λ_L` is
real symmetric. -/
theorem sec_1_hopping_isSymm (L : ℕ) :
    (hoppingMatrix L).IsSymm := by
  sorry

/-- Section 1: The nearest-neighbor Anderson Hamiltonian `H = H_0 + diag(V)` on `Λ_L` is
real symmetric for every real site potential `V`. -/
theorem sec_1_anderson_isSymm (L : ℕ) (V : Torus3 L → ℝ) :
    (andersonMatrix L V).IsSymm := by
  sorry

/-- Section 1: For every valid `e_2 ∈ (0, 1/100)`, the delocalized interval
`I_3 = (-6 + e_2/2, -6 + e_2)` is contained in the interior `(-6, 6)` of the free band. -/
theorem sec_1_I3_subset_free_band (e₂ : ℝ) (he₂ : ValidE2 e₂) :
    I3 e₂ ⊆ Set.Ioo (-6 : ℝ) 6 := by
  sorry

/-- Section 1.1 Eq. (1.1): Whenever `N^{-7/10} ≤ λ^2 / 3`, there exists a binary-digit cutoff
`J : ℕ` with `v = σ_J ∈ [N^{-7/10}, 4 N^{-7/10})`. -/
theorem sec_1_1_exists_residual_index (N : ℕ) (lam : ℝ)
    (hlam : 0 < lam) (hN : 1 ≤ N) (hscale : ((N : ℝ)) ^ (-(7 : ℝ) / 10) ≤ lam ^ 2 / 3) :
    ∃ J : ℕ, IsResidualScale N lam J := by
  sorry

/-- Section 1.1 & Section 6: For `v = σ_J ∈ [N^{-7/10}, 4 N^{-7/10})`, the total
`N`-site replacement factor satisfies `N · N^{6ε} · v^{3/2} ≤ 8 N^{6ε - 1/20}`. -/
theorem sec_1_1_replacement_scale_bound (N : ℕ) (lam ε : ℝ) (J : ℕ)
    (hN : 1 ≤ N) (hJ : IsResidualScale N lam J) :
    (N : ℝ) * ((N : ℝ) ^ (6 * ε)) * (sigmaJ lam J) ^ ((3 : ℝ) / 2) ≤
      8 * ((N : ℝ) ^ (6 * ε - (1 : ℝ) / 20)) := by
  sorry

/-- Section 6: For every `ε < 1/120`, `(L^3)^{6ε - 1/20} → 0` as `L → ∞`. -/
theorem sec_1_1_replacement_scale_tendsto_zero (ε : ℝ) (hε : ε < (1 : ℝ) / 120) :
    TendstoAtTopReal (fun L => ((torusSites L : ℝ)) ^ (6 * ε - (1 : ℝ) / 20)) 0 := by
  sorry

/-- Section 1.1: For `N ≥ 2` and `v = σ_J ∈ [N^{-7/10}, 4 N^{-7/10})`, the Gaussian evolution
starts strictly before Yang–Yin's scale `N^{-3/4}`: `N^{-3/4} < v`. -/
theorem sec_1_1_gaussian_evolution_room (N : ℕ) (lam : ℝ) (J : ℕ)
    (hN : 2 ≤ N) (hJ : IsResidualScale N lam J) :
    ((N : ℝ)) ^ (-(3 : ℝ) / 4) < sigmaJ lam J := by
  sorry

/-- Section 1.1: Exact moments of the uniform residual `Unif[-√(3v), √(3v)]`: mean `0`,
variance `v` (matching `𝒩(0, v)` through second order), and third absolute moment
`(3√3 / 4) v^{3/2}`. -/
theorem sec_1_1_uniform_residual_moments (v : ℝ) (hv : 0 < v) :
    (∫ x in Set.Icc (-Real.sqrt (3 * v)) (Real.sqrt (3 * v)),
      (2 * Real.sqrt (3 * v))⁻¹ * x) = 0 ∧
    (∫ x in Set.Icc (-Real.sqrt (3 * v)) (Real.sqrt (3 * v)),
      (2 * Real.sqrt (3 * v))⁻¹ * x ^ 2) = v ∧
    (∫ x in Set.Icc (-Real.sqrt (3 * v)) (Real.sqrt (3 * v)),
      (2 * Real.sqrt (3 * v))⁻¹ * |x| ^ 3) = (3 * Real.sqrt 3 / 4) * v ^ ((3 : ℝ) / 2) := by
  sorry

/-- Section 1.1: Uniform-in-`N` single-site density bound for the Gaussian-mixture comparison
law `U_x + B_x(v - s)`: for `v = σ_J` and `0 ≤ s ≤ v/2`, `p(x) ≤ 4 / λ` for all `x ∈ ℝ`,
independently of `J` and `N`. -/
theorem sec_1_1_gauss_mixture_density_bound (lam : ℝ) (J : ℕ) (v s x : ℝ)
    (hlam : 0 < lam) (hv : v = sigmaJ lam J) (hs0 : 0 ≤ s) (hs : s ≤ v / 2) :
    gaussMixtureDensity lam J (v - s) x ≤ 4 / lam := by
  sorry

/-- Section 2 (Proof of Proposition 2.1): Whenever `0 ≤ s ≤ σ / 80` and `σ > 0`, the
retained variance ratio `ϑ = (σ/4 - s)/(σ - s)` stays inside `[0.24, 0.625]`. -/
theorem sec_2_retained_variance_ratio (sig s : ℝ)
    (hs0 : 0 ≤ s) (hs : s ≤ sig / 80) (hsig : 0 < sig) :
    (24 : ℝ) / 100 ≤ retainedRatio sig s ∧ retainedRatio sig s ≤ (625 : ℝ) / 1000 := by
  sorry

/-- Section 2.1 (Proof of Proposition 2.2): For `0 < a < 0.005`, `δ' = 0.85 a`, and
`κ' = 0.005 δ'`, both constant-mode exponent inequalities `(1 - a)(1 + δ' + κ') < 1` and
`δ' + κ' < (1 + δ') / 3` hold strictly. -/
theorem sec_2_prop_2_2_exponents (a : ℝ) (ha0 : 0 < a) (ha : a < (5 : ℝ) / 1000) :
    (1 - a) * (1 + (85 : ℝ) / 100 * a + (5 : ℝ) / 1000 * ((85 : ℝ) / 100 * a)) < 1 ∧
    (85 : ℝ) / 100 * a + (5 : ℝ) / 1000 * ((85 : ℝ) / 100 * a) <
      (1 + (85 : ℝ) / 100 * a) / 3 := by
  sorry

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
      J_full * G_AA * J_full.transpose + J_full * W_colA.transpose + W_full := by
  sorry

/-- Section 3 (Proposition 3.1 eigenvector delocalization step):
For nonnegative spectral weights `w_i = |ψ_i(x)|^2` and `y > 0`, each single eigenmode
satisfies `w_k ≤ y · Im(∑_i w_i (λ_i - λ_k - i y)^{-1})`. -/
theorem sec_3_eigenvector_deloc_from_resolvent {ι : Type*} [Fintype ι]
    (evals weights : ι → ℝ) (hw : ∀ i : ι, 0 ≤ weights i) (k : ι) (y : ℝ) (hy : 0 < y) :
    weights k ≤
      y * (∑ i : ι, (weights i : ℂ) * (((evals i - evals k : ℝ) : ℂ) - (y : ℂ) * Complex.I)⁻¹).im := by
  sorry

/-- Section 4.2 Eq. (4.3) (scalar identity): `2 (Im z)^2 = ‖z‖^2 - Re(z^2)` for all `z ∈ ℂ`. -/
theorem sec_4_2_physical_comparison_scalar (z : ℂ) :
    2 * z.im ^ 2 = ‖z‖ ^ 2 - (z ^ 2).re := by
  sorry

/-- Section 4.2 Eq. (4.3) (trace identity): For complex symmetric `G`, `S = Im G`, and real
diagonal `D_b = diag(b)`, `2 h Tr(S D_b S D_b) = bᵀ (F - Re K) b` where `F_{ij} = h |G_{ij}|^2`
and `K_{ij} = h G_{ij}^2`. -/
theorem sec_4_2_physical_comparison_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (hSymm : G.transpose = G) (h : ℝ) (b : ι → ℝ) :
    2 * h * Matrix.trace
      (G.map Complex.im * Matrix.diagonal b * G.map Complex.im * Matrix.diagonal b) =
      ∑ i : ι, ∑ j : ι, b i * (h * ‖G i j‖ ^ 2 - h * ((G i j) ^ 2).re) * b j := by
  sorry

/-- Section 4.3 (fourth-order covariance tensor site-basis expansion):
For any real orthonormal eigenbasis `ψ` and symmetric eigenbasis matrix `U`, the tensor
contraction `⟨𝒟, U^{⊗ 4} 𝒟⟩` equals
`N^2 ∑_{i,j} V_{ij}^4 - 6 c_N N ∑_i (V^2)_{ii}^2 + 3 c_N^2 (Tr V^2)^2 + 6 c_N^2 Tr V^4`
in the site basis `V = ψ U ψᵀ`. -/
theorem sec_4_3_cov_tensor_site_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N cN : ℝ) (ψ : ι → ι → ℝ)
    (hOrtho : ∀ i j : ι, ∑ x : ι, ψ i x * ψ j x = kronDelta i j)
    (hComplete : ∀ x y : ι, ∑ i : ι, ψ i x * ψ i y = kronDelta x y)
    (U : Matrix ι ι ℝ) (hSymm : U.transpose = U) :
    covEigenContraction N cN ψ U = covSiteExpansion N cN (toSiteBasis ψ U) := by
  sorry

/-- Section 4.3 (leading-order mixing cancellation in `𝒱(h S)`):
For `J_4 = (3/4) B_*^2`, `B_* = (N b) / l`, `2 h diag(S^2) = (N m / l) q`, and
`2 h Tr(S^2) = (N m)^2 / l`, the normalized leading three terms of `(N h)^{-2} 𝒱(h S)`
simplify algebraically to `(3/4) (N / l)^2 (b - c_N m^2)^2`. -/
theorem sec_4_3_cov_mixing_cancellation (N cN l m b : ℝ) (hN : N ≠ 0) (hl : l ≠ 0) :
    (3 : ℝ) / 4 * (N * b / l) ^ 2
      - 6 * cN / (4 * N) * (N * m / l) ^ 2 * (N * b)
      + 3 * cN ^ 2 / 4 * (N * m ^ 2 / l) ^ 2 =
    (3 : ℝ) / 4 * (N / l) ^ 2 * (b - cN * m ^ 2) ^ 2 := by
  sorry

/-- Section 5.2 (one-dimensional Hellinger affinity lower bound for deformed GOE coupling):
For `|u| ≤ 1/2`, the relative Gaussian Hellinger affinity satisfies
`exp(-u^2) ≤ (1 + u)^{1/4} / (1 + u/2)^{1/2}`. -/
theorem sec_5_2_hellinger_affinity_1d (u : ℝ) (hu : |u| ≤ (1 : ℝ) / 2) :
    Real.exp (-(u ^ 2)) ≤ (1 + u) ^ ((1 : ℝ) / 4) / (1 + u / 2) ^ ((1 : ℝ) / 2) := by
  sorry

/-- Section 5.2 (product Hellinger affinity lower bound):
For finite relative eigenvalues `u_i` with `|u_i| ≤ 1/2`,
`exp(-∑_i u_i^2) ≤ ∏_i (1 + u_i)^{1/4} / (1 + u_i/2)^{1/2}`. -/
theorem sec_5_2_hellinger_affinity_prod {ι : Type*} [Fintype ι]
    (u : ι → ℝ) (hu : ∀ i : ι, |u i| ≤ (1 : ℝ) / 2) :
    Real.exp (-(∑ i : ι, (u i) ^ 2)) ≤
      ∏ i : ι, ((1 + u i) ^ ((1 : ℝ) / 4) / (1 + u i / 2) ^ ((1 : ℝ) / 2)) := by
  sorry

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
    m₁ = m₂ := by
  sorry

/-- Section 6 (Proof of Lemma 6.1): Falling-factorial interlacing step: for `k ≥ 1` and
`m - 1 ≤ m'`, `(m)_k ≤ m · (m')_{k - 1}`. -/
theorem sec_6_falling_factorial_interlacing (m m' k : ℕ) (hk : 1 ≤ k) (hm : m - 1 ≤ m') :
    fallingFactorial m k ≤ m * fallingFactorial m' (k - 1) := by
  sorry

/-- Section 6 (Proof of Theorem 1.1): Exact Poisson-kernel identity for the unfolded resolvent:
`Im((λ - E - (u + i b)/(N ρ))^{-1}) / (π N ρ) = p_b(N ρ (λ - E) - u)`. -/
theorem sec_6_poisson_resolvent_identity (lam E Nrho u b : ℝ)
    (hNrho : 0 < Nrho) (hb : 0 < b) :
    ((((((lam - E : ℝ) : ℂ) - ((u : ℂ) + (b : ℂ) * Complex.I) / (Nrho : ℂ))⁻¹).im) /
      (Real.pi * Nrho)) =
    poissonKernel b (Nrho * (lam - E) - u) := by
  sorry

/-- Section 6 (Proof of Theorem 1.1): Vertical spectral denominator ratio bound:
for `0 < η ≤ y`, `|((λ - u - iη)^{-1} - (λ - u - iy)^{-1})| ≤ (y / η) Im((λ - u - iy)^{-1})`. -/
theorem sec_6_resolvent_vertical_lipschitz_scalar (lam u η y : ℝ)
    (hη : 0 < η) (hηy : η ≤ y) :
    ‖((((lam - u : ℝ) : ℂ) - (η : ℂ) * Complex.I)⁻¹ -
      (((lam - u : ℝ) : ℂ) - (y : ℂ) * Complex.I)⁻¹)‖ ≤
    (y / η) * ((((lam - u : ℝ) : ℂ) - (y : ℂ) * Complex.I)⁻¹).im := by
  sorry

/-- Section 6 (Proof of Theorem 1.1): Exact Sherman–Morrison rank-one diagonal resolvent
identity `R'_{xx} = R_{xx} / (1 + (w' - w) R_{xx})`. -/
theorem sec_6_sherman_morrison_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M₀ R R' : Matrix ι ι ℂ) (x : ι) (w w' : ℂ)
    (hR : rankOneUpdate M₀ x w * R = 1)
    (hR' : rankOneUpdate M₀ x w' * R' = 1)
    (hRL : R * rankOneUpdate M₀ x w = 1)
    (hdenom : 1 + (w' - w) * R x x ≠ 0) :
    R' x x = R x x / (1 + (w' - w) * R x x) := by
  sorry

/-- Section 6 (Proof of Theorem 1.1): Uniform-in-`w'` rank-one resolvent bound: if
`‖R_{xx}(w)‖ ≤ M` and `‖w' - w‖ · M ≤ 1/2`, then `‖R_{xx}(w')‖ ≤ 2 M`. -/
theorem sec_6_rank_one_uniform_bound (r r' w w' : ℂ) (M : ℝ)
    (hM : 0 ≤ M) (hr : ‖r‖ ≤ M) (hw : ‖w' - w‖ * M ≤ (1 : ℝ) / 2)
    (hsm : r' = r / (1 + (w' - w) * r)) :
    ‖r'‖ ≤ 2 * M := by
  sorry

/-- Section 6 (Proof of Theorem 1.1): Spectral Ward bound for the squared diagonal resolvent:
`|(R^2)_{xx}| = |∑_i w_i (λ_i - u - iy)^{-2}| ≤ (Im R_{xx}(u + iy)) / y` for `w_i ≥ 0`, `y > 0`. -/
theorem sec_6_resolvent_ward_sq_bound {ι : Type*} [Fintype ι]
    (evals weights : ι → ℝ) (hw : ∀ i : ι, 0 ≤ weights i) (u y : ℝ) (hy : 0 < y) :
    ‖∑ i : ι, (weights i : ℂ) * ((((evals i - u : ℝ) : ℂ) - (y : ℂ) * Complex.I)⁻¹) ^ 2‖ ≤
      (∑ i : ι, (weights i : ℂ) * (((evals i - u : ℝ) : ℂ) - (y : ℂ) * Complex.I)⁻¹).im / y := by
  sorry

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
    |g1 w| ≤ B1 ∧ |g2 w| ≤ B1 ^ 2 + B2 ∧ |g3 w| ≤ B1 ^ 3 + 3 * B1 * B2 + B3 := by
  sorry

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
      (∫ w in {w : ℝ | r < |w|}, (1 + |a0| + |a1| * |w| + |a2| * w ^ 2) ∂μ₂) := by
  sorry

/-- Section 6 (Proof of Theorem 1.1): Telescopic `N`-site replacement bound: if each single
site replacement step satisfies `|a(m + 1) - a(m)| ≤ B`, then `|a(N) - a(0)| ≤ N B`. -/
theorem sec_6_telescopic_replacement_bound (N : ℕ) (a : ℕ → ℝ) (B : ℝ)
    (hstep : ∀ m : ℕ, m < N → |a (m + 1) - a m| ≤ B) :
    |a N - a 0| ≤ (N : ℝ) * B := by
  sorry

/-- Corollary 1.2 (Proof of length-biasing): For every `s ≥ 0`,
`∫_ℝ |[x, x + s] ∩ [0, 1]| dx = s`. -/
theorem cor_1_2_length_bias_integral (s : ℝ) (hs : 0 ≤ s) :
    (∫ x : ℝ, overlapLength s x) = s := by
  sorry

/-! ### Part IV: Abstract Interface Consistency Witness -/

/-- Consistency witness: `AndersonTheory` together with `PaperInputs` is genuinely inhabited
(attests logical consistency of the abstract interface; does not construct the physical
infinite-volume Anderson model). -/
theorem anderson_theory_nonvacuous :
    ∃ T : AndersonTheory, Nonempty (PaperInputs T) := by
  sorry

end Anderson3DGOE
