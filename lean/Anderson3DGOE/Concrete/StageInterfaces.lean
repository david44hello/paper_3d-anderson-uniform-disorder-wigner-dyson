-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Defs.ConcreteModel
public import Anderson3DGOE.Defs.PointProcess
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

@[expose] public section

namespace Anderson3DGOE.Concrete

open scoped BigOperators ENNReal
open MeasureTheory

/-! ### Concrete Limiting Process `𝒮_1 = Sine_1 / (2π)` (External `[VV]` 2009 + `[APSSS]` 2015)

We represent the limiting GOE bulk point process `𝒮_1` concretely as a probability space
`(Ω, prob)` carrying a random locally finite simple point set `pts : Ω → Set ℝ`. Every
observable (`laplace`, `factMom`, `windowGapSum`, `windowGapCount`, `straddlingGap`,
`nuIntegral`, `nuWeightedIntegral`) is defined as an actual Bochner integral on `(Ω, prob)`.
Only published external theorems from Valkó–Virág (2009) `[VV]` and
Aizenman–Peled–Schenker–Shamis–Sodin (2015) `[APSSS]` appear as fields here.
-/

/-- Helper: `BoundedInterval` for `[a, b)` (`a ≤ b`). -/
def BoundedInterval.mkIco (a b : ℝ) (hab : a ≤ b) : BoundedInterval :=
  ⟨a, b, hab, true, false⟩

/-- Helper: `BoundedInterval` for `[a, b]` (`a ≤ b`). -/
def BoundedInterval.mkIcc (a b : ℝ) (hab : a ≤ b) : BoundedInterval :=
  ⟨a, b, hab, true, true⟩

/-- Helper: `BoundedInterval` for `(a, b]` (`a ≤ b`). -/
def BoundedInterval.mkIoc (a b : ℝ) (hab : a ≤ b) : BoundedInterval :=
  ⟨a, b, hab, false, true⟩

/-- Helper: `BoundedInterval` for `(a, b)` (`a ≤ b`). -/
def BoundedInterval.mkIoo (a b : ℝ) (hab : a ≤ b) : BoundedInterval :=
  ⟨a, b, hab, false, false⟩

/-- Concrete model of the unit-intensity GOE bulk point process `𝒮_1 = Sine_1 / (2π)`
carrying ONLY genuine external published properties from `[VV]` (2009) and `[APSSS]` (2015). -/
structure ConcreteSine1 where
  Ω : Type*
  [instMeas : MeasurableSpace Ω]
  prob : Measure Ω
  [instProb : IsProbabilityMeasure prob]
  /-- Random simple locally finite configuration `Ξ(ω) ⊆ ℝ`. -/
  pts : Ω → Set ℝ
  /-- Local finiteness: `Ξ(ω) ∩ J` is finite for every bounded interval `J`. -/
  pts_finite : ∀ (ω : Ω) (J : BoundedInterval), (pts ω ∩ J.toSet).Finite
  /-- Measurability of interval point counts. -/
  measurable_count : ∀ (J : BoundedInterval),
    Measurable (fun ω : Ω => ((pts_finite ω J).toFinset.card : ℝ))
  /-- `[VV]` Proposition 9, Remark 10, Corollary 11: `𝒮_1` is stationary (translation-invariant):
  for every shift `a : ℝ`, there is a measure-preserving shift `shift a : Ω → Ω` translating all
  points by `-a` (equivalently shifting the origin to `a`). -/
  shift : ℝ → Ω → Ω
  shift_measurePreserving : ∀ a : ℝ, MeasurePreserving (shift a) prob prob
  shift_pts : ∀ (a : ℝ) (ω : Ω), pts (shift a ω) = (fun x => x - a) '' pts ω
  /-- `[VV]` Remark 10 & Corollary 11: `𝒮_1` has unit intensity `𝔼[𝒮_1(J)] = |J|` for every
  bounded interval `J`. -/
  unit_intensity : ∀ (J : BoundedInterval),
    (∫ ω, ((pts_finite ω J).toFinset.card : ℝ) ∂prob) = J.length
  /-- `[VV]` Theorems 5 & 13: `𝒮_1` almost surely has infinitely many points to both the left
  and right of every threshold `M`. -/
  ae_biinfinite : ∀ᵐ ω ∂prob, ∀ M : ℝ,
    (pts ω ∩ Set.Ioi M).Nonempty ∧ (pts ω ∩ Set.Iic (-M)).Nonempty
  /-- `[APSSS]` Theorem 2 (passed to the GOE bulk limit `[VV]` Theorem 1):
  uniform falling-factorial moment bound `𝔼[(𝒮_1(J))_k] ≤ (C_{S1} |J|)^k` for all `k ≥ 1`. -/
  C_S1 : ℝ
  hC_S1_pos : 0 < C_S1
  factorial_bound : ∀ (J : BoundedInterval) (k : ℕ), 1 ≤ k →
    Integrable (fun ω : Ω => (fallingFactorial (pts_finite ω J).toFinset.card k : ℝ)) prob ∧
    (∫ ω, (fallingFactorial (pts_finite ω J).toFinset.card k : ℝ) ∂prob) ≤
      (C_S1 * J.length) ^ k

attribute [instance] ConcreteSine1.instMeas ConcreteSine1.instProb

namespace ConcreteSine1

variable (S1 : ConcreteSine1)

/-- Point count `𝒮_1(J)` of `S1` in a bounded interval `J`. -/
noncomputable def count (ω : S1.Ω) (J : BoundedInterval) : ℕ :=
  (S1.pts_finite ω J).toFinset.card

/-- Linear statistic `𝒮_1(f) = ∑_{x ∈ Ξ(ω)} f(x)` for a compactly supported function `f`. -/
noncomputable def linearStat (f : ℝ → ℝ) (ω : S1.Ω) : ℝ :=
  ∑' x : {x : ℝ // x ∈ S1.pts ω}, f x.1

/-- Concrete Laplace functional `𝔼[exp(-𝒮_1(f))]` of `𝒮_1`. -/
noncomputable def laplace (f : ℝ → ℝ) : ℝ :=
  ∫ ω, Real.exp (-(S1.linearStat f ω)) ∂S1.prob

/-- Ordered distinct-index `k`-tuple sum `∑^{≠}_{x_1,...,x_k ∈ Ξ(ω) ∩ [-R, R]} O(x_1,...,x_k)`
for a compactly supported `O : (Fin k → ℝ) → ℝ` (independent of `R` once `supp O ⊆ [-R, R]^k`). -/
noncomputable def orderedSumIn (R : ℝ) (hR : 0 ≤ R) (k : ℕ) (O : (Fin k → ℝ) → ℝ)
    (ω : S1.Ω) : ℝ :=
  let fin := (S1.pts_finite ω (BoundedInterval.mkIcc (-R) R (by linarith))).toFinset
  ∑ tup : Fin k ↪ {x : ℝ // x ∈ fin}, O (fun r => (tup r).1)

/-- Concrete `k`-th local factorial moment `𝔼[∑^{≠} O(x_1,...,x_k)]` of `𝒮_1`
for `O ∈ C_c(ℝ^k)` (defined via `tsum` over distinct `k`-tuples in `S1.pts ω`). -/
noncomputable def orderedSum (k : ℕ) (O : (Fin k → ℝ) → ℝ) (ω : S1.Ω) : ℝ :=
  ∑' tup : Fin k ↪ {x : ℝ // x ∈ S1.pts ω}, O (fun r => (tup r).1)

noncomputable def factMom (k : ℕ) (O : (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ ω, S1.orderedSum k O ω ∂S1.prob

/-- Nearest successor gap `g(x, Ξ(ω)) = inf (Ξ(ω) ∩ (x, ∞)) - x` (or `none` if empty). -/
noncomputable def successorGap (ω : S1.Ω) (x : ℝ) : Option ℝ :=
  letI := Classical.dec (S1.pts ω ∩ Set.Ioi x).Nonempty
  if _h : (S1.pts ω ∩ Set.Ioi x).Nonempty then
    some (sInf (S1.pts ω ∩ Set.Ioi x) - x)
  else
    none

/-- Nearest-neighbor spacing law integral `∫ φ(s) ν(ds) = 𝔼[∑_{x ∈ Ξ ∩ [0,1)} φ(g(x, Ξ))]`. -/
noncomputable def nuIntegral (φ : ℝ → ℝ) : ℝ :=
  ∫ ω, (∑ x ∈ (S1.pts_finite ω (BoundedInterval.mkIco 0 1 (by norm_num))).toFinset,
    match S1.successorGap ω x with
    | some g => φ g
    | none => 0) ∂S1.prob

/-- Weighted nearest-neighbor spacing integral `∫ w(s) φ(s) ν(ds)`. -/
noncomputable def nuWeightedIntegral (w φ : ℝ → ℝ) : ℝ :=
  ∫ ω, (∑ x ∈ (S1.pts_finite ω (BoundedInterval.mkIco 0 1 (by norm_num))).toFinset,
    match S1.successorGap ω x with
    | some g => w g * φ g
    | none => 0) ∂S1.prob

/-- Concrete straddling gap containing `0` in `𝒮_1`, assigning `missingVal` if an endpoint is missing. -/
noncomputable def straddlingGap (ω : S1.Ω) (missingVal : ℝ) : ℝ :=
  letI := Classical.dec ((S1.pts ω ∩ Set.Iic 0).Nonempty ∧ (S1.pts ω ∩ Set.Ioi 0).Nonempty)
  if _h : (S1.pts ω ∩ Set.Iic 0).Nonempty ∧ (S1.pts ω ∩ Set.Ioi 0).Nonempty then
    sInf (S1.pts ω ∩ Set.Ioi 0) - sSup (S1.pts ω ∩ Set.Iic 0)
  else
    missingVal

end ConcreteSine1

/-! ### External Published Inputs for Section 5.3 (`[LSY]` 2019 + `[VV]` 2009 / `[APSSS]` 2015) -/

/-- External published random-matrix universality inputs (`[LSY]` Theorem 2.2, `[VV]` Theorem 1,
`[APSSS]` Theorem 2) connecting the deformed GOE block to undeformed GOE and `𝒮_1`. -/
structure ExternalRMTInputs (S1 : ConcreteSine1) where
  /-- Laplace functional of the undeformed GOE of size `n(L)` at zero scaled by `n / π`. -/
  lapGOE : ℕ → (ℝ → ℝ) → ℝ
  /-- `[VV]` Theorem 1 + `[APSSS]` Theorem 2: undeformed GOE bulk Laplace functionals converge
  to `S1.laplace`. -/
  vv_apsss_goe_limit : ∀ f : ℝ → ℝ, IsNonnegCompactCont f →
    TendstoAtTopReal (fun L => lapGOE L f) (S1.laplace f)

/-! ### Unformalized Internal Stochastic Interfaces (Sections 3 & 5, Concrete Real Objects)

Every item below corresponds to a multiscale/stochastic proposition of the paper
(stated directly on the concrete matrices `andersonMatrix L V`, concrete resolvents
`fullResolvent L V z`, and concrete product laws `comparisonProductLaw L law lam J_cut`).
Nothing from Section 6 (`Lemma 6.1`, `Theorem 1.1(a)`, `Theorem 1.1(b)`, `Corollary 1.2(a)`,
`Corollary 1.2(b)`) is assumed here.
-/

/-- Concrete Section 3 interface (`Proposition 3.1`, `prop:profile`):
Infinite-volume uniform density of states `ρ_λ` and high-probability local law diagonal
resolvent bound on `fullResolvent L V z x x` across both comparison families. -/
structure Prop31Concrete where
  e₂ : ℝ
  he₂ : ValidE2 e₂
  lam₀ : ℝ
  hlam₀ : 0 < lam₀
  /-- Infinite-volume density of states `ρ_λ(E)` of the uniform 3D Anderson model. -/
  rho : ℝ → ℝ → ℝ
  /-- Continuity of `ρ_λ` on `I_3(e_2)` for `0 < λ < λ_0` (Proposition 3.1). -/
  rho_continuous_on : ∀ lam : ℝ, 0 < lam → lam < lam₀ →
    ContinuousOn (rho lam) (I3 e₂)
  /-- Uniform positive lower and upper bounds `0 < c_lo ≤ ρ_λ(E) ≤ C_hi` on `I_3(e_2)`
  (Proposition 3.1). -/
  rho_bounds : ∀ lam : ℝ, 0 < lam → lam < lam₀ →
    ∃ c_lo C_hi : ℝ, 0 < c_lo ∧ c_lo ≤ C_hi ∧
      ∀ E : ℝ, E ∈ I3 e₂ → c_lo ≤ rho lam E ∧ rho lam E ≤ C_hi
  /-- High-probability local law diagonal resolvent bound at height `y = N^{-1+ε}` uniformly
  over `u ∈ [-R, R]` and over both comparison families `law` and all sites `x ∈ Λ_L`
  (Proposition 3.1, used directly in Section 6 single-site replacement). -/
  diag_resolvent_high_prob : ∀ (lam E ε R : ℝ),
    0 < lam → lam < lam₀ → E ∈ I3 e₂ → 0 < ε → ε < (1 : ℝ) / 120 → 0 < R →
    ∃ (L₀ : ℕ) (badProb : ℕ → ℝ),
      (∀ L, 0 ≤ badProb L) ∧
      TendstoAtTopReal (fun L => (torusSites L : ℝ) * badProb L) 0 ∧
      ∀ (L J_cut : ℕ) [NeZero L] (law : ComparisonLaw L) (x : Torus3 L),
        L₀ ≤ L → HasValidComparisonScale L lam → IsResidualScale (torusSites L) lam J_cut →
        law.IsValid →
        let N : ℝ := (torusSites L : ℝ)
        let y : ℝ := N ^ (-(1 : ℝ) + ε)
        comparisonProductLaw L law lam J_cut
          {V : Torus3 L → ℝ | ∃ u ∈ Set.Icc (-R) R,
            N ^ ε < ‖fullResolvent L V
              ((E : ℂ) + ((u / (N * rho lam E) : ℝ) : ℂ) + (y : ℂ) * Complex.I) x x‖} ≤
          ENNReal.ofReal (badProb L)

/-- Concrete Section 5.1–5.3 interface (`Lemma 5.1` + Schur/Hellinger deformed-GOE coupling
and free-convolution unfolding for the all-Gaussian comparison model `allGaussianProductLaw`).
Combined with external `[LSY]` + `[VV]`/`[APSSS]`, this yields concrete `Lemma 5.2`! -/
structure Sec5AuxCouplingConcrete (P31 : Prop31Concrete) (S1 : ConcreteSine1) where
  /-- Deformed GOE block Laplace functional at cube size `L` (Section 5.2 Eq. (5.2)). -/
  lapDeformedGOE : ℝ → ℝ → ℕ → (ℝ → ℝ) → ℝ
  /-- Sections 5.1–5.3 (Lemma 5.1 + Schur eigenvalue matching + Hellinger TV coupling +
  free-convolution unfolding `n ρ_fc / (N h) → ρ_λ(E)`): the concrete all-Gaussian-residual
  Laplace functional `concreteLaplace L (allGaussianProductLaw L lam J_cut)` agrees
  asymptotically with `lapDeformedGOE`. -/
  gauss_to_deformed_goe : ∀ (lam E : ℝ) (f : ℝ → ℝ) (J_seq : ℕ → ℕ),
    0 < lam → lam < P31.lam₀ → E ∈ I3 P31.e₂ → IsNonnegCompactCont f →
    (∀ L : ℕ, HasValidComparisonScale L lam → IsResidualScale (torusSites L) lam (J_seq L)) →
    TendstoAtTopReal
      (fun L => if h : L = 0 then 0 else
        haveI : NeZero L := ⟨h⟩
        concreteLaplace L (allGaussianProductLaw L lam (J_seq L)) E (P31.rho lam E) f -
          lapDeformedGOE lam E L f) 0
  /-- `[LSY]` Theorem 2.2 applied to the regular deformed background of Section 5.3
  (coupled with `ext.lapGOE`). -/
  deformed_goe_to_goe : ∀ (ext : ExternalRMTInputs S1) (lam E : ℝ) (f : ℝ → ℝ),
    0 < lam → lam < P31.lam₀ → E ∈ I3 P31.e₂ → IsNonnegCompactCont f →
    TendstoAtTopReal (fun L => lapDeformedGOE lam E L f - ext.lapGOE L f) 0

/-! ### Concrete Finite-Volume Sequence Observables (`L : ℕ → ℝ`) -/

/-- Canonical cutoff-index sequence `J(L)` satisfying `IsResidualScale (torusSites L) lam (J L)`
whenever such a cutoff index exists (`0` otherwise). -/
noncomputable def residualIndexSeq (lam : ℝ) (L : ℕ) : ℕ :=
  letI := Classical.dec (∃ J : ℕ, IsResidualScale (torusSites L) lam J)
  if h : ∃ J : ℕ, IsResidualScale (torusSites L) lam J then
    Classical.choose h
  else
    0

/-- Concrete Laplace functional of the all-Gaussian-residual comparison model `H^{[0]}`
at cube size `L` (`0` for the degenerate case `L = 0`). -/
noncomputable def concreteGaussLaplace (lam E rhoE : ℝ) (J_seq : ℕ → ℕ)
    (L : ℕ) (f : ℝ → ℝ) : ℝ :=
  if h : L = 0 then 0 else
    haveI : NeZero L := ⟨h⟩
    concreteLaplace L (allGaussianProductLaw L lam (J_seq L)) E rhoE f

/-- Concrete Laplace functional of the uniform Anderson model `H` at cube size `L`
(`0` for the degenerate case `L = 0`). -/
noncomputable def concreteUnifLaplace (lam E rhoE : ℝ) (L : ℕ) (f : ℝ → ℝ) : ℝ :=
  if h : L = 0 then 0 else
    haveI : NeZero L := ⟨h⟩
    concreteLaplace L (uniformProductLaw L lam) E rhoE f

/-- Concrete `k`-th factorial moment sequence of the uniform Anderson model (`0` for `L = 0`). -/
noncomputable def concreteUnifFactMom (lam E rhoE : ℝ) (k : ℕ) (O : (Fin k → ℝ) → ℝ) (L : ℕ) : ℝ :=
  if h : L = 0 then 0 else
    haveI : NeZero L := ⟨h⟩
    concreteExpectedFactMom L (uniformProductLaw L lam) E rhoE k O

/-- Concrete expected window gap sum sequence (`0` for `L = 0`). -/
noncomputable def concreteUnifWindowGapSum (lam E rhoE : ℝ) (J : BoundedInterval)
    (φ : ℝ → ℝ) (L : ℕ) : ℝ :=
  if h : L = 0 then 0 else
    haveI : NeZero L := ⟨h⟩
    concreteExpectedWindowGapSum L (uniformProductLaw L lam) E rhoE J φ

/-- Concrete expected window gap count sequence (`0` for `L = 0`). -/
noncomputable def concreteUnifWindowGapCount (lam E rhoE : ℝ) (J : BoundedInterval) (L : ℕ) : ℝ :=
  if h : L = 0 then 0 else
    haveI : NeZero L := ⟨h⟩
    concreteExpectedWindowGapCount L (uniformProductLaw L lam) E rhoE J

/-- Concrete expected straddling gap test sequence (`0` for `L = 0`). -/
noncomputable def concreteUnifStraddlingGap (lam E rhoE missingVal : ℝ)
    (φ : ℝ → ℝ) (L : ℕ) : ℝ :=
  if h : L = 0 then 0 else
    haveI : NeZero L := ⟨h⟩
    concreteExpectedStraddlingGap L (uniformProductLaw L lam) E rhoE missingVal φ

end Anderson3DGOE.Concrete
