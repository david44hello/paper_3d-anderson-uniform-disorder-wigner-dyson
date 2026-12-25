-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Defs.ConcreteModel
public import Anderson3DGOE.Concrete.Lemma61
public import Anderson3DGOE.Concrete.StageInterfaces
public import Anderson3DGOE.Concrete.Section5AuxLimit
public import Anderson3DGOE.Concrete.Section6Replacement
public import Anderson3DGOE.Concrete.Section6FactMom
public import Anderson3DGOE.Concrete.Section6Gaps

@[expose] public section

namespace Anderson3DGOE.Concrete

/-! ### Concrete Main Paper Statements (3D Uniform Anderson GOE Bulk Universality)

Every theorem below is stated directly on the concrete finite-volume 3D periodic Anderson
matrices `andersonMatrix L V`, concrete product probability laws `uniformProductLaw L lam` and
`comparisonProductLaw L law lam J_cut`, concrete unfolded eigenvalues
`unfoldedEigenvalues L E rhoE V`, concrete Laplace functionals `concreteLaplace`, concrete
ordered distinct-index factorial moments `concreteExpectedFactMom`, concrete window gap
statistics `concreteExpectedWindowGapSum` / `concreteExpectedWindowGapCount`, and concrete
straddling gap `concreteExpectedStraddlingGap`.

- **Lemma 6.1 (`lem:counts`)** is proved unconditionally on the concrete model (ZERO stochastic
  interfaces assumed!).
- **Lemma 5.2 (`lem:aux`)**, **Theorem 1.1(a) & (b) (`thm:main`)**, and
  **Corollary 1.2(a) & (b) (`cor:gaps`)** are proved on the concrete model using ONLY:
  1. `ConcreteSine1` + `ExternalRMTInputs`: published external results `[VV]` (2009),
     `[APSSS]` (2015), and `[LSY]` (2019).
  2. `Prop31Concrete`: unformalized internal stochastic interface for Section 3 (`Proposition 3.1`,
     infinite-volume uniform DOS `ρ_λ` and local-law diagonal resolvent bound).
  3. `Sec5AuxCouplingConcrete`: unformalized internal stochastic interface for Sections 5.1–5.3
     (`Lemma 5.1` + Schur/Hellinger deformed-GOE coupling).

ALL Section 6 arguments (smoothing error, single-site replacement, rank-one resolvent bounds,
spectral averaging, Cauchy interlacing, factorial moment bounds, finite-difference Laplace
inversion, Stone–Weierstrass tensor approximation, simple spectrum, void-probability grid
convergence, stationarity, and Palm length-biasing) are 100% formalized from Mathlib using
only Lean's standard kernel foundations.
-/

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
      ((4 / (lam * rhoE)) * J.length) ^ k :=
  concrete_lem_6_1_factorial_counts L law lam E rhoE J_cut hlam hscale hJ_cut hvalid hrho J k S

/-- **Lemma 5.2 (`lem:aux`, concrete):**
Bulk limit of the all-Gaussian-residual comparison model `H^{[0]}` (unfolded by the uniform
density of states `ρ_λ(E)`): for all `0 < λ < λ_0` and `E ∈ I_3(e_2)`, the concrete Laplace
functionals converge to `S1.laplace`. -/
theorem main_lemma_5_2_aux_gaussian_limit
    (P31 : Prop31Concrete) (S1 : ConcreteSine1)
    (ext : ExternalRMTInputs S1) (aux : Sec5AuxCouplingConcrete P31 S1)
    (lam E : ℝ) (hlam0 : 0 < lam) (hlam : lam < P31.lam₀) (hE : E ∈ I3 P31.e₂) :
    VagueConvViaLaplace
      (concreteGaussLaplace lam E (P31.rho lam E) (residualIndexSeq lam)) S1.laplace :=
  concrete_lem_5_2_aux_gaussian_limit P31 S1 ext aux lam E hlam0 hlam hE
    (residualIndexSeq lam) (isResidualScale_residualIndexSeq hlam0)

/-- **Theorem 1.1(a) (`thm:main` part 1, concrete):**
There exists `λ_0 > 0` such that for every `0 < λ < λ_0`, the uniform DOS `ρ_λ` is continuous
and strictly positive on `I_3(e_2)`, and for every `E ∈ I_3(e_2)`, the concrete unfolded
eigenvalue point process `𝒳_N` of the 3D uniform Anderson model converges vaguely in
distribution (via Laplace functionals on `C_c^+(ℝ)`) to `𝒮_1 = Sine_1 / (2π)`. -/
theorem main_theorem_1_1_a
    (P31 : Prop31Concrete) (S1 : ConcreteSine1)
    (ext : ExternalRMTInputs S1) (aux : Sec5AuxCouplingConcrete P31 S1) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ lam : ℝ, 0 < lam → lam < lam₀ →
        ContinuousOn (P31.rho lam) (I3 P31.e₂) ∧
        (∀ E : ℝ, E ∈ I3 P31.e₂ → 0 < P31.rho lam E) ∧
        (∀ E : ℝ, E ∈ I3 P31.e₂ →
          VagueConvViaLaplace (concreteUnifLaplace lam E (P31.rho lam E)) S1.laplace) :=
  concrete_theorem_1_1_a P31 S1 ext aux

/-- **Theorem 1.1(b) (`thm:main` part 2, concrete):**
There exists `λ_0 > 0` such that for every `0 < λ < λ_0`, every `E ∈ I_3(e_2)`, every `k ≥ 1`,
and every `O ∈ C_c(ℝ^k)`, the concrete ordered distinct-index `k`-th local factorial moments
`𝔼[∑^{≠}_{i_1,...,i_k} O(x_{i_1}, ..., x_{i_k})]` converge to `S1.factMom k O`. -/
theorem main_theorem_1_1_b
    (P31 : Prop31Concrete) (S1 : ConcreteSine1)
    (ext : ExternalRMTInputs S1) (aux : Sec5AuxCouplingConcrete P31 S1) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ (lam E : ℝ) (k : ℕ) (O : (Fin k → ℝ) → ℝ),
        0 < lam → lam < lam₀ → E ∈ I3 P31.e₂ → 1 ≤ k → IsCompactContK k O →
        TendstoAtTopReal (concreteUnifFactMom lam E (P31.rho lam E) k O) (S1.factMom k O) :=
  concrete_theorem_1_1_b P31 S1 ext aux

/-- **Corollary 1.2(a) (`cor:gaps` part 1, concrete):**
There exists `λ_0 > 0` such that for every `0 < λ < λ_0`, every `E ∈ I_3(e_2)`, every bounded
interval `J` of positive length, and every bounded continuous `φ : ℝ → ℝ`, the ratio of
expected window gap sum to expected window gap count converges to the GOE nearest-neighbor
spacing integral `∫ φ(s) ν(ds)`. -/
theorem main_corollary_1_2_a
    (P31 : Prop31Concrete) (S1 : ConcreteSine1)
    (ext : ExternalRMTInputs S1) (aux : Sec5AuxCouplingConcrete P31 S1) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ (lam E : ℝ) (J : BoundedInterval) (φ : ℝ → ℝ),
        0 < lam → lam < lam₀ → E ∈ I3 P31.e₂ → 0 < J.length → IsBoundedCont φ →
        TendstoAtTopReal
          (fun L => concreteUnifWindowGapSum lam E (P31.rho lam E) J φ L /
            concreteUnifWindowGapCount lam E (P31.rho lam E) J L)
          (S1.nuIntegral φ) :=
  concrete_corollary_1_2_a P31 S1 ext aux

/-- **Corollary 1.2(b) (`cor:gaps` part 2, concrete):**
There exists `λ_0 > 0` such that for every `0 < λ < λ_0`, every `E ∈ I_3(e_2)`, every fallback
value `missingVal : ℝ`, and every bounded continuous `φ : ℝ → ℝ`, the straddling gap containing
zero converges in law to the length-biased GOE spacing distribution `s ν(ds)`. -/
theorem main_corollary_1_2_b
    (P31 : Prop31Concrete) (S1 : ConcreteSine1)
    (ext : ExternalRMTInputs S1) (aux : Sec5AuxCouplingConcrete P31 S1) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ (lam E missingVal : ℝ) (φ : ℝ → ℝ),
        0 < lam → lam < lam₀ → E ∈ I3 P31.e₂ → IsBoundedCont φ →
        TendstoAtTopReal
          (concreteUnifStraddlingGap lam E (P31.rho lam E) missingVal φ)
          (S1.nuWeightedIntegral id φ) :=
  concrete_corollary_1_2_b P31 S1 ext aux

/-- **Combined Headline Theorem (`Theorem 1.1(a,b)` & `Corollary 1.2(a,b)` with a single shared
disorder threshold `λ_0 > 0`):**
There exists a single common `λ_0 > 0` such that for every `0 < λ < λ_0` and every `E ∈ I_3(e_2)`,
all four headline assertions (continuity and positivity of `ρ_λ`, vague point-process convergence,
all fixed-order local factorial moment limits, window-averaged consecutive spacing law, and
length-biased straddling gap law) hold simultaneously on the concrete 3D uniform Anderson model. -/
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
  obtain ⟨l₁, hl₁, h₁⟩ := main_theorem_1_1_a P31 S1 ext aux
  obtain ⟨l₂, hl₂, h₂⟩ := main_theorem_1_1_b P31 S1 ext aux
  obtain ⟨l₃, hl₃, h₃⟩ := main_corollary_1_2_a P31 S1 ext aux
  obtain ⟨l₄, hl₄, h₄⟩ := main_corollary_1_2_b P31 S1 ext aux
  refine ⟨min (min l₁ l₂) (min l₃ l₄), lt_min (lt_min hl₁ hl₂) (lt_min hl₃ hl₄), ?_⟩
  intro lam hlam0 hlam
  have hlam1 : lam < l₁ := lt_of_lt_of_le hlam (le_trans (min_le_left _ _) (min_le_left _ _))
  have hlam2 : lam < l₂ := lt_of_lt_of_le hlam (le_trans (min_le_left _ _) (min_le_right _ _))
  have hlam3 : lam < l₃ := lt_of_lt_of_le hlam (le_trans (min_le_right _ _) (min_le_left _ _))
  have hlam4 : lam < l₄ := lt_of_lt_of_le hlam (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨hcont, hpos, hvag⟩ := h₁ lam hlam0 hlam1
  exact ⟨hcont, hpos, hvag,
    fun E k O hE hk hO => h₂ lam E k O hlam0 hlam2 hE hk hO,
    fun E J φ hE hJ hφ => h₃ lam E J φ hlam0 hlam3 hE hJ hφ,
    fun E m φ hE hφ => h₄ lam E m φ hlam0 hlam4 hE hφ⟩

end Anderson3DGOE.Concrete
