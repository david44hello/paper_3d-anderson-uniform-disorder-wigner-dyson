-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support

@[expose] public section

namespace Anderson3DGOE

open scoped BigOperators

/-! ### 3D Periodic Cube and Nearest-Neighbor Anderson Hamiltonian (Section 1) -/

/-- Three-dimensional periodic discrete torus `Λ_L = (ℤ / Lℤ)^3`. -/
abbrev Torus3 (L : ℕ) := ZMod L × ZMod L × ZMod L

/-- Number of sites `N = L^3` in the three-dimensional periodic cube `Λ_L`. -/
def torusSites (L : ℕ) : ℕ := L ^ 3

/-- One-coordinate unit step on `ℤ / Lℤ`, excluding equal coordinates so `L = 1` has no
spurious self-loop. -/
def isUnitStep {L : ℕ} (a b : ZMod L) : Prop :=
  a ≠ b ∧ (b = a + 1 ∨ a = b + 1)

instance instDecidableIsUnitStep {L : ℕ} (a b : ZMod L) : Decidable (isUnitStep a b) :=
  inferInstanceAs (Decidable (a ≠ b ∧ (b = a + 1 ∨ a = b + 1)))

/-- Nearest-neighbor graph adjacency on the three-dimensional periodic cube `Λ_L`:
sites differ by `±1` (and are distinct) in exactly one coordinate and agree in the other two. -/
def IsNeighbor3 {L : ℕ} (x y : Torus3 L) : Prop :=
  (isUnitStep x.1 y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 = y.2.2) ∨
  (x.1 = y.1 ∧ isUnitStep x.2.1 y.2.1 ∧ x.2.2 = y.2.2) ∨
  (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ isUnitStep x.2.2 y.2.2)

instance instDecidableIsNeighbor3 {L : ℕ} (x y : Torus3 L) : Decidable (IsNeighbor3 x y) := by
  unfold IsNeighbor3
  infer_instance

/-- Negative-hopping discrete kinetic operator `(H_0 f)(x) = -∑_{dist(x,y)=1} f(y)`
on `Λ_L = (ℤ / Lℤ)^3`. Has zero diagonal for every `L : ℕ` (including `L = 1`). -/
def hoppingMatrix (L : ℕ) : Matrix (Torus3 L) (Torus3 L) ℝ :=
  Matrix.of fun x y => if IsNeighbor3 x y then (-1 : ℝ) else 0

/-- Nearest-neighbor Anderson Hamiltonian `H = H_0 + diag(V)` on `Λ_L`. -/
def andersonMatrix (L : ℕ) (V : Torus3 L → ℝ) : Matrix (Torus3 L) (Torus3 L) ℝ :=
  hoppingMatrix L + Matrix.diagonal V

/-! ### Bounded Real Intervals -/

/-- Any bounded real interval `J ⊆ ℝ`: open `(a, b)`, closed `[a, b]` (including singletons
`[a, a]` of length `0`), or half-open `[a, b)` / `(a, b]` with `a ≤ b`. -/
structure BoundedInterval where
  a : ℝ
  b : ℝ
  hab : a ≤ b
  leftClosed : Bool
  rightClosed : Bool

/-- Length `|J| = b - a ≥ 0` of a bounded real interval. -/
def BoundedInterval.length (J : BoundedInterval) : ℝ := J.b - J.a

/-- Underlying subset of `ℝ` represented by a `BoundedInterval`. -/
def BoundedInterval.toSet (J : BoundedInterval) : Set ℝ :=
  { x : ℝ | (if J.leftClosed then J.a ≤ x else J.a < x) ∧
            (if J.rightClosed then x ≤ J.b else x < J.b) }

/-! ### Comparison Law Families (Section 1.1) -/

/-- The two comparison families of Section 1.1 on `Λ_L`:
- `mixed gaussSites`: family (i) (`s = 0`), replacing residuals on an arbitrary deterministic
  subset `gaussSites ⊆ Λ_L` by independent centered Gaussians of variance `v`, keeping
  uniform residuals on `[-√(3v), √(3v)]` elsewhere (`gaussSites = ∅` is the original uniform
  law; `gaussSites = Finset.univ` is `H^{[0]}`).
- `brownian s`: family (ii), using `U_x + B_x(v - s)` on every site with `0 ≤ s ≤ N^{-0.9}`
  (`s = 0` meets `mixed Finset.univ` at `H^{[0]}`). -/
inductive ComparisonLaw (L : ℕ) where
  | mixed (gaussSites : Finset (Torus3 L)) : ComparisonLaw L
  | brownian (s : ℝ) : ComparisonLaw L

/-- Valid cube-size domain at fixed disorder `λ > 0`: `L ≥ 1` large enough that the binary
cutoff `J` exists (`N^{-7/10} ≤ λ^2 / 3`) and every `s ∈ [0, N^{-0.9}]` obeys `v - s ≥ v / 2`
(`N^{-9/10} ≤ N^{-7/10} / 2`). Holds for all sufficiently large `L` at any fixed `λ > 0`. -/
def HasValidComparisonScale (L : ℕ) (lam : ℝ) : Prop :=
  1 ≤ L ∧
  ((torusSites L : ℝ)) ^ (-(7 : ℝ) / 10) ≤ lam ^ 2 / 3 ∧
  ((torusSites L : ℝ)) ^ (-(9 : ℝ) / 10) ≤ ((torusSites L : ℝ)) ^ (-(7 : ℝ) / 10) / 2

/-- Validity condition for a comparison law at cube size `L`: all deterministic subsets are
permitted in family (i); family (ii) requires `0 ≤ s ≤ N^{-0.9}` (`N = L^3`). -/
def ComparisonLaw.IsValid {L : ℕ} : ComparisonLaw L → Prop
  | .mixed _ => True
  | .brownian s => 0 ≤ s ∧ s ≤ ((torusSites L : ℝ)) ^ (-(9 : ℝ) / 10)

/-! ### Delocalized Energy Interval Near the Lower Free Band Edge -/

/-- Valid range for the fixed unspecified constant `e_2 ∈ (0, 1/100)` of OpenAI (2026),
Theorem 1.1 and Eq. (2). -/
def ValidE2 (e₂ : ℝ) : Prop := 0 < e₂ ∧ e₂ < (1 : ℝ) / 100

/-- Delocalized observation energy interval `I_3 = (-6 + e_2/2, -6 + e_2)` near the
lower free band edge `-6` of the three-dimensional nearest-neighbor Laplacian. -/
def I3 (e₂ : ℝ) : Set ℝ := Set.Ioo (-6 + e₂ / 2) (-6 + e₂)

/-! ### Binary-Digit Expansion and Comparison Scales (Section 1.1 & Section 2) -/

/-- Residual variance `σ_j = (λ^2 / 3) 4^{-j}` after `j` binary digits of a
`Unif[-λ, λ]` potential. -/
noncomputable def sigmaJ (lam : ℝ) (j : ℕ) : ℝ :=
  (lam ^ 2 / 3) * ((4 : ℝ)⁻¹) ^ j

/-- Condition `v = σ_J ∈ [N^{-7/10}, 4 N^{-7/10})` selecting the cutoff digit `J`
of Eq. (1.1). -/
def IsResidualScale (N : ℕ) (lam : ℝ) (J : ℕ) : Prop :=
  (N : ℝ) ^ (-(7 : ℝ) / 10) ≤ sigmaJ lam J ∧
  sigmaJ lam J < 4 * (N : ℝ) ^ (-(7 : ℝ) / 10)

/-- Variance fraction `ϑ = (σ_k / 4 - s) / (σ_k - s)` retained in an ordinary sweep
(Section 2, proof of Proposition 2.1). -/
noncomputable def retainedRatio (sig s : ℝ) : ℝ :=
  (sig / 4 - s) / (sig - s)

/-- Midpoint `u_m = -λ + (2m + 1) λ / 2^J` of the `m`-th equal subinterval of `[-λ, λ]`
(`0 ≤ m < 2^J`). -/
noncomputable def prefixMidpoint (lam : ℝ) (J m : ℕ) : ℝ :=
  -lam + (2 * (m : ℝ) + 1) * lam / (2 ^ J : ℝ)

/-- Single-site probability density of the Gaussian-residual comparison law
`U_x + B_x(v - s)` (Section 1.1): equal-weight `2^{-J}` mixture of centered Gaussians
of variance `var` on the `2^J` subinterval midpoints of `[-λ, λ]`. -/
noncomputable def gaussMixtureDensity (lam : ℝ) (J : ℕ) (var x : ℝ) : ℝ :=
  ((2 ^ J : ℝ))⁻¹ *
    ∑ m ∈ Finset.range (2 ^ J),
      (Real.sqrt (2 * Real.pi * var))⁻¹ *
        Real.exp (-((x - prefixMidpoint lam J m) ^ 2) / (2 * var))

/-! ### Resolvent, Poisson Kernel, and Spectral Observables (Sections 3–6) -/

/-- Cauchy / Poisson kernel `p_b(x) = b / (π (x^2 + b^2))` for `b > 0`. -/
noncomputable def poissonKernel (b x : ℝ) : ℝ :=
  b / (Real.pi * (x ^ 2 + b ^ 2))

/-- Falling factorial `(m)_k = m (m - 1) ⋯ (m - k + 1)`. -/
def fallingFactorial (m k : ℕ) : ℕ := Nat.descFactorial m k

/-- Rank-one diagonal update `M_0 + w e_x e_x^⊤` over `ℂ`. -/
def rankOneUpdate {ι : Type*} [DecidableEq ι]
    (M₀ : Matrix ι ι ℂ) (x : ι) (w : ℂ) : Matrix ι ι ℂ :=
  M₀ + Matrix.of fun i j => if i = x ∧ j = x then w else 0

/-! ### Fourth-Order Eigenvector Covariance Tensor (Section 4.3) -/

/-- Kronecker delta as a real number. -/
def kronDelta {ι : Type*} [DecidableEq ι] (i j : ι) : ℝ :=
  if i = j then 1 else 0

/-- Three-pairing Wick tensor `W_{ijkl} = δ_{ij}δ_{kl} + δ_{ik}δ_{jl} + δ_{il}δ_{jk}`. -/
def wickTensor {ι : Type*} [DecidableEq ι] (i j k l : ι) : ℝ :=
  kronDelta i j * kronDelta k l +
  kronDelta i k * kronDelta j l +
  kronDelta i l * kronDelta j k

/-- Fourth-order eigenvector overlap discrepancy tensor
`𝒟_{ijkl} = N ∑_x ψ_i(x) ψ_j(x) ψ_k(x) ψ_l(x) - c_N W_{ijkl}` (Section 4.3). -/
def covTensor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N cN : ℝ) (ψ : ι → ι → ℝ) (i j k l : ι) : ℝ :=
  N * (∑ x : ι, ψ i x * ψ j x * ψ k x * ψ l x) - cN * wickTensor i j k l

/-- Site-basis expansion of the fourth-order covariance contraction
`𝒱(V) = N^2 ∑_{i,j} V_{ij}^4 - 6 c_N N ∑_i (V^2)_{ii}^2 + 3 c_N^2 (Tr V^2)^2 + 6 c_N^2 Tr V^4`. -/
def covSiteExpansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N cN : ℝ) (V : Matrix ι ι ℝ) : ℝ :=
  N ^ 2 * (∑ i : ι, ∑ j : ι, (V i j) ^ 4)
  - 6 * cN * N * (∑ i : ι, ((V * V) i i) ^ 2)
  + 3 * cN ^ 2 * (Matrix.trace (V * V)) ^ 2
  + 6 * cN ^ 2 * Matrix.trace (V * V * V * V)

/-- Eigenvector-basis tensor contraction `⟨𝒟, U^{⊗ 4} 𝒟⟩` for a matrix `U`
written in the orthonormal eigenbasis `ψ`. -/
def covEigenContraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N cN : ℝ) (ψ : ι → ι → ℝ) (U : Matrix ι ι ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
    ∑ i' : ι, ∑ j' : ι, ∑ k' : ι, ∑ l' : ι,
      covTensor N cN ψ i j k l *
      U i i' * U j j' * U k k' * U l l' *
      covTensor N cN ψ i' j' k' l'

/-- Site-basis matrix `V_{xy} = ∑_{i,j} ψ_i(x) U_{ij} ψ_j(y)` associated with
an eigenbasis matrix `U`. -/
def toSiteBasis {ι : Type*} [Fintype ι]
    (ψ : ι → ι → ℝ) (U : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun x y => ∑ i : ι, ∑ j : ι, ψ i x * U i j * ψ j y

/-- Length of intersection `|[x, x + s] ∩ [0, 1]|` for `s ≥ 0` (Corollary 1.2 length-biasing). -/
def overlapLength (s x : ℝ) : ℝ :=
  max 0 (min (x + s) 1 - max x 0)

end Anderson3DGOE
