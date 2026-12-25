-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Defs.Model
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

namespace Anderson3DGOE.Concrete

open scoped BigOperators ENNReal NNReal
open MeasureTheory

/-! ### 1. Concrete Finite-Volume Anderson Hamiltonian, Principal Minors, and Eigenvalues -/

private theorem isUnitStep_symm {L : ℕ} {a b : ZMod L} (h : isUnitStep a b) :
    isUnitStep b a :=
  ⟨h.1.symm, h.2.symm⟩

private theorem isNeighbor3_symm {L : ℕ} {x y : Torus3 L} (h : IsNeighbor3 x y) :
    IsNeighbor3 y x := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨isUnitStep_symm h1, h2.symm, h3.symm⟩
  · exact Or.inr (Or.inl ⟨h1.symm, isUnitStep_symm h2, h3.symm⟩)
  · exact Or.inr (Or.inr ⟨h1.symm, h2.symm, isUnitStep_symm h3⟩)

theorem hoppingMatrix_isSymm (L : ℕ) : (hoppingMatrix L).IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply, hoppingMatrix, Matrix.of_apply]
  by_cases h : IsNeighbor3 y x
  · simp [h, isNeighbor3_symm h]
  · have h' : ¬ IsNeighbor3 x y := fun hxy => h (isNeighbor3_symm hxy)
    simp [h, h']

theorem andersonMatrix_isSymm (L : ℕ) (V : Torus3 L → ℝ) : (andersonMatrix L V).IsSymm :=
  (hoppingMatrix_isSymm L).add (Matrix.isSymm_diagonal V)

theorem andersonMatrix_isHermitian (L : ℕ) (V : Torus3 L → ℝ) :
    (andersonMatrix L V).IsHermitian := by
  ext x y
  simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun (andersonMatrix_isSymm L V) x) y

/-- Principal minor of the concrete Anderson Hamiltonian `H = H_0 + diag(V)` restricted
to a site subset `S ⊆ Λ_L`. -/
def principalMinorMatrix (L : ℕ) (V : Torus3 L → ℝ) (S : Finset (Torus3 L)) :
    Matrix {x // x ∈ S} {x // x ∈ S} ℝ :=
  (andersonMatrix L V).submatrix Subtype.val Subtype.val

theorem principalMinorMatrix_isHermitian (L : ℕ) (V : Torus3 L → ℝ) (S : Finset (Torus3 L)) :
    (principalMinorMatrix L V S).IsHermitian :=
  (andersonMatrix_isHermitian L V).submatrix Subtype.val

/-- Real eigenvalues of `andersonMatrix L V` on `Λ_L` (requires `[NeZero L]` for `Fintype`). -/
noncomputable def andersonEigenvalues (L : ℕ) [NeZero L] (V : Torus3 L → ℝ) : Torus3 L → ℝ :=
  (andersonMatrix_isHermitian L V).eigenvalues

/-- Real eigenvalues of the principal minor `principalMinorMatrix L V S`. -/
noncomputable def minorEigenvalues (L : ℕ) (V : Torus3 L → ℝ) (S : Finset (Torus3 L)) :
    {x // x ∈ S} → ℝ :=
  (principalMinorMatrix_isHermitian L V S).eigenvalues

/-- Concrete diagonal spectral weight `|ψ_i(x)|^2` of the `i`-th normalized eigenvector of
the principal minor `H_S` at site `x ∈ S`. -/
noncomputable def siteSpectralWeight (L : ℕ) (V : Torus3 L → ℝ) (S : Finset (Torus3 L))
    (x i : {x // x ∈ S}) : ℝ :=
  ((principalMinorMatrix_isHermitian L V S).eigenvectorBasis i x) ^ 2

/-- Concrete diagonal spectral mass `μ_{S,x}(I) = ∑_{λ_i(H_S) ∈ I} |ψ_i(x)|^2` of the
principal minor `H_S` at site `x ∈ S` in a real set `I ⊆ ℝ`. -/
noncomputable def siteSpectralMass (L : ℕ) (V : Torus3 L → ℝ) (S : Finset (Torus3 L))
    (x : {x // x ∈ S}) (I : Set ℝ) : ℝ :=
  letI := Classical.decPred (· ∈ I)
  ∑ i : {x // x ∈ S}, if minorEigenvalues L V S i ∈ I then siteSpectralWeight L V S x i else 0

/-- Number of eigenvalues of the principal minor `H_S` lying in a set `I ⊆ ℝ`. -/
noncomputable def minorEigenvalueCount (L : ℕ) (V : Torus3 L → ℝ) (S : Finset (Torus3 L))
    (I : Set ℝ) : ℕ :=
  letI := Classical.decPred (· ∈ I)
  (Finset.univ.filter fun i : {x // x ∈ S} => minorEigenvalues L V S i ∈ I).card

/-- Complexification of `principalMinorMatrix L V S`. -/
def complexMinor (L : ℕ) (V : Torus3 L → ℝ) (S : Finset (Torus3 L)) :
    Matrix {x // x ∈ S} {x // x ∈ S} ℂ :=
  (principalMinorMatrix L V S).map Complex.ofReal

/-- Concrete complex resolvent `(H_S - z I)^{-1}` of the principal minor `H_S`. -/
noncomputable def minorResolvent (L : ℕ) (V : Torus3 L → ℝ) (S : Finset (Torus3 L)) (z : ℂ) :
    Matrix {x // x ∈ S} {x // x ∈ S} ℂ :=
  (complexMinor L V S - z • (1 : Matrix {x // x ∈ S} {x // x ∈ S} ℂ))⁻¹

/-- Concrete complex resolvent `(H - z I)^{-1}` of the full torus Hamiltonian `H`. -/
noncomputable def fullResolvent (L : ℕ) [NeZero L] (V : Torus3 L → ℝ) (z : ℂ) :
    Matrix (Torus3 L) (Torus3 L) ℂ :=
  ((andersonMatrix L V).map Complex.ofReal - z • (1 : Matrix (Torus3 L) (Torus3 L) ℂ))⁻¹

/-! ### 2. Concrete Probability Measures on `ℝ` and `Λ_L → ℝ` (Sections 1 & 1.1) -/

/-- Uniform probability measure on `[a, b]` (`a < b`), normalized by `(b - a)⁻¹`. -/
noncomputable def uniformIntervalLaw (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((b - a)⁻¹) • (volume.restrict (Set.Icc a b))

/-- Single-site uniform disorder distribution `Unif[-λ, λ]`. -/
noncomputable def uniformSiteLaw (lam : ℝ) : Measure ℝ :=
  uniformIntervalLaw (-lam) lam

/-- Single-site uniform residual distribution `Unif[-√(3v), √(3v)]` of variance `v`. -/
noncomputable def uniformResidualLaw (v : ℝ) : Measure ℝ :=
  uniformIntervalLaw (-Real.sqrt (3 * v)) (Real.sqrt (3 * v))

/-- Single-site centered Gaussian residual distribution `𝒩(0, var)`. -/
noncomputable def gaussianResidualLaw (var : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal 0 (Real.toNNReal var)

/-- Discrete uniform distribution on the `2^J` prefix midpoints of `[-λ, λ]`. -/
noncomputable def prefixLaw (lam : ℝ) (J : ℕ) : Measure ℝ :=
  ENNReal.ofReal (((2 ^ J : ℝ))⁻¹) •
    ∑ m ∈ Finset.range (2 ^ J), Measure.dirac (prefixMidpoint lam J m)

/-- Additive convolution `μ * ν` of two measures on `ℝ` (pushforward under addition). -/
noncomputable def convolveMeasure (μ ν : Measure ℝ) : Measure ℝ :=
  (μ.prod ν).map (fun p : ℝ × ℝ => p.1 + p.2)

/-- Single-site law at site `x ∈ Λ_L` under comparison law `law` at disorder `λ` and
binary cutoff `J`. -/
noncomputable def siteLaw (L : ℕ) (law : ComparisonLaw L) (lam : ℝ) (J : ℕ)
    (x : Torus3 L) : Measure ℝ :=
  match law with
  | .mixed gaussSites =>
      if x ∈ gaussSites then
        convolveMeasure (prefixLaw lam J) (gaussianResidualLaw (sigmaJ lam J))
      else
        uniformSiteLaw lam
  | .brownian s =>
      convolveMeasure (prefixLaw lam J) (gaussianResidualLaw (sigmaJ lam J - s))

/-- Independent product probability law on `Λ_L → ℝ` for any comparison law `law`. -/
noncomputable def comparisonProductLaw (L : ℕ) [NeZero L] (law : ComparisonLaw L)
    (lam : ℝ) (J : ℕ) : Measure (Torus3 L → ℝ) :=
  Measure.pi (siteLaw L law lam J)

/-- Independent product uniform law `⨂_{x ∈ Λ_L} Unif[-λ, λ]` on `Λ_L → ℝ`. -/
noncomputable def uniformProductLaw (L : ℕ) [NeZero L] (lam : ℝ) : Measure (Torus3 L → ℝ) :=
  Measure.pi (fun _ : Torus3 L => uniformSiteLaw lam)

/-- Independent all-Gaussian-residual comparison law `H^{[0]}` on `Λ_L → ℝ`. -/
noncomputable def allGaussianProductLaw (L : ℕ) [NeZero L] (lam : ℝ) (J : ℕ) :
    Measure (Torus3 L → ℝ) :=
  comparisonProductLaw L (.mixed Finset.univ) lam J

/-- Hybrid site-by-site replacement law after replacing the first `m` sites (in order `order`)
from Gaussian residual to uniform residual: `m = 0` is `H^{[0]}`, `m = N` is `H`. -/
noncomputable def hybridReplacementLaw (L : ℕ) [NeZero L] (lam : ℝ) (J : ℕ)
    (order : Fin (torusSites L) ≃ Torus3 L) (m : ℕ) : Measure (Torus3 L → ℝ) :=
  comparisonProductLaw L
    (.mixed (Finset.univ.filter fun x : Torus3 L => m ≤ (order.symm x).val)) lam J

/-! ### 3. Concrete Unfolded Point Process, Laplace Functionals, Factorial Moments, and Gaps -/

/-- Unfolded eigenvalues `x_i = N ρ_λ(E) (λ_i(H) - E)` on `Λ_L`. -/
noncomputable def unfoldedEigenvalues (L : ℕ) [NeZero L] (E rhoE : ℝ)
    (V : Torus3 L → ℝ) : Torus3 L → ℝ :=
  fun i => (torusSites L : ℝ) * rhoE * (andersonEigenvalues L V i - E)

/-- Unfolded empirical point measure `𝒳_N = ∑_{i=1}^N δ_{N ρ_λ(E)(λ_i(H) - E)}`. -/
noncomputable def unfoldedPointMeasure (L : ℕ) [NeZero L] (E rhoE : ℝ)
    (V : Torus3 L → ℝ) : Measure ℝ :=
  ∑ i : Torus3 L, Measure.dirac (unfoldedEigenvalues L E rhoE V i)

/-- Unfolded eigenvalue count `M_J(H_S)` of the principal minor `H_S` in a bounded interval `J`
(using full-cube unfolding `N ρ_λ(E)`). -/
noncomputable def unfoldedMinorCount (L : ℕ) (S : Finset (Torus3 L)) (E rhoE : ℝ)
    (J : BoundedInterval) (V : Torus3 L → ℝ) : ℕ :=
  minorEigenvalueCount L V S
    {lam : ℝ | (torusSites L : ℝ) * rhoE * (lam - E) ∈ J.toSet}

/-- Expected `k`-th falling factorial `𝔼_μ[(M_J(H_S))_k]` of the unfolded minor count. -/
noncomputable def concreteExpectedFallingCount (L : ℕ) (μ : Measure (Torus3 L → ℝ))
    (S : Finset (Torus3 L)) (E rhoE : ℝ) (J : BoundedInterval) (k : ℕ) : ℝ :=
  ∫ V, (fallingFactorial (unfoldedMinorCount L S E rhoE J V) k : ℝ) ∂μ

/-- Concrete Laplace functional `𝔼_μ[exp(-∑_i f(x_i))]` of the unfolded eigenvalue process. -/
noncomputable def concreteLaplace (L : ℕ) [NeZero L] (μ : Measure (Torus3 L → ℝ))
    (E rhoE : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ V, Real.exp (-(∑ i : Torus3 L, f (unfoldedEigenvalues L E rhoE V i))) ∂μ

/-- Poisson convolution `(p_b * f)(x) = ∫ p_b(x - u) f(u) du`. -/
noncomputable def poissonConvolve (b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u : ℝ, poissonKernel b (x - u) * f u

/-- Concrete Poisson-smoothed linear statistic `F_b(H) = ∑_i (p_b * f)(x_i)` (Section 6). -/
noncomputable def smoothedFunctional (L : ℕ) [NeZero L] (E rhoE b : ℝ) (f : ℝ → ℝ)
    (V : Torus3 L → ℝ) : ℝ :=
  ∑ i : Torus3 L, poissonConvolve b f (unfoldedEigenvalues L E rhoE V i)

/-- Concrete smoothed Laplace functional `𝔼_μ[exp(-F_b(H))]`. -/
noncomputable def concreteSmoothedLaplace (L : ℕ) [NeZero L] (μ : Measure (Torus3 L → ℝ))
    (E rhoE b : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ V, Real.exp (-(smoothedFunctional L E rhoE b f V)) ∂μ

/-- Ordered distinct-index `k`-tuple sum `∑^{≠}_{i_1,...,i_k} O(x_{i_1}, ..., x_{i_k})`. -/
noncomputable def orderedDistinctSum (L : ℕ) [NeZero L] (E rhoE : ℝ)
    (k : ℕ) (O : (Fin k → ℝ) → ℝ) (V : Torus3 L → ℝ) : ℝ :=
  ∑ tup : Fin k ↪ Torus3 L, O (fun r => unfoldedEigenvalues L E rhoE V (tup r))

/-- Concrete expected `k`-th local factorial moment `𝔼_μ[∑^{≠} O(x_{i_1}, ..., x_{i_k})]`. -/
noncomputable def concreteExpectedFactMom (L : ℕ) [NeZero L] (μ : Measure (Torus3 L → ℝ))
    (E rhoE : ℝ) (k : ℕ) (O : (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ V, orderedDistinctSum L E rhoE k O V ∂μ

/-- Simple spectrum predicate: all `N = L^3` eigenvalues of `andersonMatrix L V` are distinct. -/
def HasSimpleSpectrum (L : ℕ) [NeZero L] (V : Torus3 L → ℝ) : Prop :=
  Function.Injective (andersonEigenvalues L V)

/-- Distinct points in the range of `pts` lying strictly to the right of `x`. -/
noncomputable def rightNeighbors {ι : Type*} [Fintype ι] (pts : ι → ℝ) (x : ℝ) : Finset ℝ :=
  letI := Classical.decEq ℝ
  (Finset.univ.image pts).filter (fun y => x < y)

/-- Distance `g(x, 𝒳)` from `x` to the next point to its right in `pts`, or `none` if `x`
has no successor. -/
noncomputable def successorGap {ι : Type*} [Fintype ι] (pts : ι → ℝ) (x : ℝ) : Option ℝ :=
  if h : (rightNeighbors pts x).Nonempty then
    some ((rightNeighbors pts x).min' h - x)
  else
    none

/-- Sum of `φ(g(x, 𝒳))` over distinct points `x ∈ 𝒳 ∩ J` having a successor. -/
noncomputable def windowGapSum {ι : Type*} [Fintype ι] (pts : ι → ℝ)
    (J : BoundedInterval) (φ : ℝ → ℝ) : ℝ :=
  letI := Classical.decEq ℝ
  letI := Classical.decPred (· ∈ J.toSet)
  ∑ x ∈ (Finset.univ.image pts).filter (fun x => x ∈ J.toSet),
    match successorGap pts x with
    | some g => φ g
    | none => 0

/-- Count of distinct points `x ∈ 𝒳 ∩ J` having a successor. -/
noncomputable def windowGapCount {ι : Type*} [Fintype ι] (pts : ι → ℝ)
    (J : BoundedInterval) : ℝ :=
  letI := Classical.decEq ℝ
  letI := Classical.decPred (· ∈ J.toSet)
  ∑ x ∈ (Finset.univ.image pts).filter (fun x => x ∈ J.toSet),
    if (successorGap pts x).isSome then (1 : ℝ) else 0

/-- Gap containing zero in `pts`, assigning `missingVal` if either endpoint is missing. -/
noncomputable def straddlingGap {ι : Type*} [Fintype ι] (pts : ι → ℝ) (missingVal : ℝ) : ℝ :=
  letI := Classical.decEq ℝ
  let Lset : Finset ℝ := (Finset.univ.image pts).filter (fun x => x ≤ 0)
  let Rset : Finset ℝ := (Finset.univ.image pts).filter (fun x => 0 < x)
  if h : Lset.Nonempty ∧ Rset.Nonempty then
    Rset.min' h.2 - Lset.max' h.1
  else
    missingVal

/-- Concrete expected window gap sum over `J` under `uniformProductLaw`. -/
noncomputable def concreteExpectedWindowGapSum (L : ℕ) [NeZero L]
    (μ : Measure (Torus3 L → ℝ)) (E rhoE : ℝ) (J : BoundedInterval) (φ : ℝ → ℝ) : ℝ :=
  ∫ V, windowGapSum (unfoldedEigenvalues L E rhoE V) J φ ∂μ

/-- Concrete expected window gap count over `J` under `uniformProductLaw`. -/
noncomputable def concreteExpectedWindowGapCount (L : ℕ) [NeZero L]
    (μ : Measure (Torus3 L → ℝ)) (E rhoE : ℝ) (J : BoundedInterval) : ℝ :=
  ∫ V, windowGapCount (unfoldedEigenvalues L E rhoE V) J ∂μ

/-- Concrete expected test `𝔼[φ(g_0(𝒳_N))]` of the straddling gap containing zero. -/
noncomputable def concreteExpectedStraddlingGap (L : ℕ) [NeZero L]
    (μ : Measure (Torus3 L → ℝ)) (E rhoE missingVal : ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∫ V, φ (straddlingGap (unfoldedEigenvalues L E rhoE V) missingVal) ∂μ

end Anderson3DGOE.Concrete
