-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Defs.Model

@[expose] public section

namespace Anderson3DGOE

open scoped BigOperators

/-! ### Test Function Classes and Convergence Predicates -/

/-- Nonnegative continuous compactly supported test function on `ℝ` (`f ∈ C_c^+(ℝ)`),
used to test Laplace functionals of point processes in Theorem 1.1. -/
def IsNonnegCompactCont (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ HasCompactSupport f ∧ ∀ x : ℝ, 0 ≤ f x

/-- Continuous compactly supported test function on `ℝ^k` (`O ∈ C_c(ℝ^k)` in Theorem 1.1(b)). -/
def IsCompactContK (k : ℕ) (O : (Fin k → ℝ) → ℝ) : Prop :=
  Continuous O ∧ HasCompactSupport O

/-- Bounded continuous test function on `ℝ` (used for weak convergence of gap laws
in Corollary 1.2). -/
def IsBoundedCont (φ : ℝ → ℝ) : Prop :=
  Continuous φ ∧ ∃ B : ℝ, ∀ x : ℝ, |φ x| ≤ B

/-- Convergence of a real sequence `a L → ℓ` as the cube side `L → ∞` (`N = L^3 → ∞`,
arbitrary integer `L`, not restricted to powers of 4). -/
def TendstoAtTopReal (a : ℕ → ℝ) (ℓ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → |a L - ℓ| < ε

/-- Vague convergence in distribution of a sequence of point processes to `𝒮_1`,
characterized by convergence of Laplace functionals `𝔼[exp(-𝒳_N(f))] → 𝔼[exp(-𝒮_1(f))]`
for every `f ∈ C_c^+(ℝ)`. -/
def VagueConvViaLaplace (lapSeq : ℕ → (ℝ → ℝ) → ℝ) (lapLim : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, IsNonnegCompactCont f → TendstoAtTopReal (fun L => lapSeq L f) (lapLim f)

/-! ### Abstract Model Interface for the 3D Uniform Anderson Point Process -/

/-- Mathematical observables of the three-dimensional periodic cube Anderson model on
`Λ_L = (ℤ / Lℤ)^3` (`N = L^3`) with negative nearest-neighbor hopping and i.i.d.
`Unif[-λ, λ]` site potentials, its comparison families `ComparisonLaw L`, and the
unit-intensity GOE bulk point process `𝒮_1 = Sine_1 / (2π)` of Valkó–Virág (2009).

Interpretation of abstract fields:
- `rho lam E` represents the continuous positive infinite-volume density of states `ρ_λ(E)`
  of the *uniform* Anderson model on `ℤ^3` (established in Section 3 of this paper).
- `lapUnif lam E L f` represents `𝔼[exp(-𝒳_N(f))]` for the unfolded point measure
  `𝒳_N = ∑_{i=1}^N δ_{N ρ_λ(E) (λ_i(H) - E)}` of the uniform model.
- `lapGauss lam E L f` represents `𝔼[exp(-𝒳_N^{[0]}(f))]` for the all-Gaussian-residual
  comparison model `H^{[0]}` unfolded by the same uniform-model factor `N ρ_λ(E)`.
- `lapS1 f` represents `𝔼[exp(-𝒮_1(f))]` for `𝒮_1 = Sine_1 / (2π)`.
- `factMomUnif lam E L k O` and `factMomS1 k O` represent the expectations of sums over
  *ordered* `k`-tuples with *distinct indices* `∑^{≠}_{x_1,...,x_k} O(x_1,...,x_k)`.
- `expectedCountFact L law minor lam E J k` represents `𝔼[(M_J(H_{law, minor}))_k]` for the
  principal minor of `H` on `minor ⊆ Λ_L`, unfolded by the full-cube factor `N ρ_λ(E)`,
  counting eigenvalues in an arbitrary bounded interval `J` of positive length.
- `expectedWindowGapSum lam E L J φ` and `expectedWindowCount lam E L J` represent the
  expected sum of `φ(g(x, 𝒳_N))` and expected count over left endpoints `x ∈ 𝒳_N ∩ J`
  omitting a last point without a successor.
- `expectedStraddlingGap lam E L missingVal φ` represents `𝔼[φ(g_0(𝒳_N))]` for the gap
  containing `0`, assigning the arbitrary fallback value `missingVal` if an endpoint is missing.
- `nuIntegral φ` represents `∫ φ(s) ν(ds)` for `ν(B) = 𝔼 ∑_{x ∈ 𝒮_1 ∩ [0,1)} 1_{g(x,𝒮_1) ∈ B}`,
  and `nuWeightedIntegral w φ` represents `∫ w(s) φ(s) ν(ds)` (so `w(s) = s` gives `s ν(ds)`). -/
structure AndersonTheory where
  /-- Fixed unspecified constant `e_2 ∈ (0, 1/100)` of OpenAI (2026), Theorem 1.1 and Eq. (2). -/
  e₂ : ℝ
  he₂ : ValidE2 e₂
  /-- Weak-disorder threshold `λ_0 > 0` of Theorem 1.1. -/
  lam₀ : ℝ
  hlam₀ : 0 < lam₀
  /-- Infinite-volume density of states `ρ_λ(E)` of the *uniform* Anderson model on `ℤ^3`. -/
  rho : ℝ → ℝ → ℝ
  /-- Unfolded Laplace functional `𝔼[exp(-𝒳_N(f))]` for the uniform model. -/
  lapUnif : ℝ → ℝ → ℕ → (ℝ → ℝ) → ℝ
  /-- Unfolded Laplace functional `𝔼[exp(-𝒳_N^{[0]}(f))]` for the all-Gaussian comparison
  model `H^{[0]}` (same uniform-model unfolding `N ρ_λ(E)`). -/
  lapGauss : ℝ → ℝ → ℕ → (ℝ → ℝ) → ℝ
  /-- Laplace functional of the deformed GOE block `A_P - t (Re d_N) P + √(c_N t / N)(√n O_n + Z_0 I_n)`
  in free-convolution normalization `n ρ_fc` (Section 5.2–5.3). -/
  lapDeformedGOE : ℝ → ℝ → ℕ → (ℝ → ℝ) → ℝ
  /-- Laplace functional of the undeformed GOE of size `n(L)` at zero scaled by `n / π`
  (Section 5.3). -/
  lapGOE : ℕ → (ℝ → ℝ) → ℝ
  /-- Limiting Laplace functional `𝔼[exp(-𝒮_1(f))]` of `𝒮_1 = Sine_1 / (2π)`. -/
  lapS1 : (ℝ → ℝ) → ℝ
  /-- Smoothed Laplace functional `𝔼[exp(-F_b(H^{(m)}))]` after replacing the first `m`
  sites' residuals from Gaussian (`m = 0`) to uniform (`m = N = L^3`) at width `b > 0`. -/
  lapSmoothedStep : ℝ → ℝ → ℕ → ℝ → (ℝ → ℝ) → ℕ → ℝ
  /-- `L^1` smoothing error `‖p_b * f - f‖_1` at smoothing width `b > 0`. -/
  smoothingL1Err : ℝ → (ℝ → ℝ) → ℝ
  /-- Fixed-order `k` local factorial moment functional (ordered distinct-index tuples)
  for the uniform model `𝒳_N`. -/
  factMomUnif : ℝ → ℝ → ℕ → (k : ℕ) → ((Fin k → ℝ) → ℝ) → ℝ
  /-- Fixed-order `k` local factorial moment functional (ordered distinct-index tuples)
  for the limiting GOE process `𝒮_1`. -/
  factMomS1 : (k : ℕ) → ((Fin k → ℝ) → ℝ) → ℝ
  /-- Expected `k`-th falling factorial `𝔼[(M_J(H_{law, minor}))_k]` of the rescaled count
  in any bounded interval `J` for any comparison law `law` and principal minor `minor ⊆ Λ_L`
  (with full-cube unfolding `N ρ_λ(E)`). -/
  expectedCountFact : (L : ℕ) → ComparisonLaw L → Finset (Torus3 L) →
    ℝ → ℝ → BoundedInterval → ℕ → ℝ
  /-- Expected sum of `φ(g(x, 𝒳_N))` over starting points `x ∈ 𝒳_N ∩ J` having a successor
  (omitting a last point without successor). -/
  expectedWindowGapSum : ℝ → ℝ → ℕ → BoundedInterval → (ℝ → ℝ) → ℝ
  /-- Expected number of starting points in `𝒳_N ∩ J` having a successor. -/
  expectedWindowCount : ℝ → ℝ → ℕ → BoundedInterval → ℝ
  /-- Integral `∫ φ(s) ν(ds)` against the limiting GOE nearest-neighbor spacing law `ν`. -/
  nuIntegral : (ℝ → ℝ) → ℝ
  /-- Expected test `𝔼[φ(g_0(𝒳_N))]` of the straddling gap containing `0` in `𝒳_N`,
  using the arbitrary fallback value `missingVal` if an endpoint is missing. -/
  expectedStraddlingGap : ℝ → ℝ → ℕ → ℝ → (ℝ → ℝ) → ℝ
  /-- Weighted gap integral `∫ w(s) φ(s) ν(ds)` against `ν`. -/
  nuWeightedIntegral : (ℝ → ℝ) → (ℝ → ℝ) → ℝ
  /-- Extensionality of `nuWeightedIntegral` on nonnegative gap lengths `s ≥ 0`. -/
  nuWeightedIntegral_congr_nonneg : ∀ (w₁ w₂ φ : ℝ → ℝ),
    (∀ s : ℝ, 0 ≤ s → w₁ s = w₂ s) →
    nuWeightedIntegral w₁ φ = nuWeightedIntegral w₂ φ

end Anderson3DGOE
