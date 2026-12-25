-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Defs.ConcreteModel
import Anderson3DGOE.Proofs.ModelScales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic

@[expose] public section

namespace Anderson3DGOE.Concrete

open scoped BigOperators ENNReal NNReal
open MeasureTheory

/-! ### Concrete Probability Measure Properties, Binary Decomposition, Density Bounds, and Gaussian Moments -/

theorem isProbabilityMeasure_uniformIntervalLaw {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (uniformIntervalLaw a b) := by
  constructor
  have hsub : 0 < b - a := sub_pos.mpr hab
  simp only [uniformIntervalLaw, Measure.smul_apply, Measure.restrict_apply_univ,
    Real.volume_Icc, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hsub.le), inv_mul_cancel₀ hsub.ne', ENNReal.ofReal_one]

theorem isProbabilityMeasure_uniformSiteLaw {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (uniformSiteLaw lam) := by
  unfold uniformSiteLaw
  exact isProbabilityMeasure_uniformIntervalLaw (by linarith)

theorem isProbabilityMeasure_uniformResidualLaw {v : ℝ} (hv : 0 < v) :
    IsProbabilityMeasure (uniformResidualLaw v) := by
  unfold uniformResidualLaw
  have hpos : 0 < Real.sqrt (3 * v) := Real.sqrt_pos.mpr (by linarith)
  exact isProbabilityMeasure_uniformIntervalLaw (by linarith)

theorem isProbabilityMeasure_prefixLaw (lam : ℝ) (J : ℕ) :
    IsProbabilityMeasure (prefixLaw lam J) := by
  constructor
  have hpow : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
  simp only [prefixLaw, Measure.smul_apply, Measure.finsetSum_apply,
    (fun a : ℝ => Measure.dirac_apply_of_mem (Set.mem_univ a)), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, smul_eq_mul]
  have hcast : ((2 ^ J : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ J) := by
    rw [← ENNReal.ofReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcast, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hpow.ne', ENNReal.ofReal_one]

theorem isProbabilityMeasure_gaussianResidualLaw (var : ℝ) :
    IsProbabilityMeasure (gaussianResidualLaw var) := by
  unfold gaussianResidualLaw
  infer_instance

theorem isProbabilityMeasure_convolveMeasure (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (convolveMeasure μ ν) := by
  unfold convolveMeasure
  infer_instance

theorem isProbabilityMeasure_siteLaw (L : ℕ) [NeZero L] (law : ComparisonLaw L)
    (lam : ℝ) (J : ℕ) (hlam : 0 < lam) (x : Torus3 L) :
    IsProbabilityMeasure (siteLaw L law lam J x) := by
  cases law with
  | mixed gaussSites =>
      simp only [siteLaw]
      split_ifs
      · haveI := isProbabilityMeasure_prefixLaw lam J
        haveI := isProbabilityMeasure_gaussianResidualLaw (sigmaJ lam J)
        exact isProbabilityMeasure_convolveMeasure _ _
      · exact isProbabilityMeasure_uniformSiteLaw hlam
  | brownian s =>
      simp only [siteLaw]
      haveI := isProbabilityMeasure_prefixLaw lam J
      haveI := isProbabilityMeasure_gaussianResidualLaw (sigmaJ lam J - s)
      exact isProbabilityMeasure_convolveMeasure _ _

theorem isProbabilityMeasure_comparisonProductLaw (L : ℕ) [NeZero L] (law : ComparisonLaw L)
    (lam : ℝ) (J : ℕ) (hlam : 0 < lam) :
    IsProbabilityMeasure (comparisonProductLaw L law lam J) := by
  unfold comparisonProductLaw
  haveI : ∀ x : Torus3 L, IsProbabilityMeasure (siteLaw L law lam J x) :=
    fun x => isProbabilityMeasure_siteLaw L law lam J hlam x
  infer_instance

theorem isProbabilityMeasure_uniformProductLaw (L : ℕ) [NeZero L] (lam : ℝ) (hlam : 0 < lam) :
    IsProbabilityMeasure (uniformProductLaw L lam) := by
  unfold uniformProductLaw
  haveI : IsProbabilityMeasure (uniformSiteLaw lam) := isProbabilityMeasure_uniformSiteLaw hlam
  infer_instance

private lemma convolveMeasure_eq_conv (μ ν : Measure ℝ) :
    convolveMeasure μ ν = μ ∗ ν := rfl

private lemma finsetSum_dirac_conv {ι : Type*} (S : Finset ι) (u : ι → ℝ)
    (ν : Measure ℝ) [SFinite ν] :
    (∑ m ∈ S, Measure.dirac (u m)) ∗ ν = ∑ m ∈ S, ν.map (fun y : ℝ => u m + y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
      rw [Finset.sum_insert ha, Measure.add_conv, Measure.dirac_conv, ih, Finset.sum_insert ha]

private lemma prefixLaw_convolve (lam : ℝ) (J : ℕ) (ν : Measure ℝ) [SFinite ν] :
    convolveMeasure (prefixLaw lam J) ν =
      ENNReal.ofReal (((2 ^ J : ℝ))⁻¹) •
        ∑ m ∈ Finset.range (2 ^ J), ν.map (fun y : ℝ => prefixMidpoint lam J m + y) := by
  rw [convolveMeasure_eq_conv, prefixLaw, Measure.conv_smul_left, finsetSum_dirac_conv]

private lemma uniformIntervalLaw_map_add (a b u : ℝ) :
    (uniformIntervalLaw a b).map (fun y : ℝ => u + y) =
      ENNReal.ofReal ((b - a)⁻¹) • (volume.restrict (Set.Ico (u + a) (u + b))) := by
  refine Measure.ext fun s hs => ?_
  rw [uniformIntervalLaw, Measure.map_apply (measurable_const_add u) hs, Measure.smul_apply,
    Measure.smul_apply, restrict_Ico_eq_restrict_Icc,
    Measure.restrict_apply ((measurable_const_add u) hs), Measure.restrict_apply hs]
  congr 1
  have hpre : (fun y : ℝ => u + y) ⁻¹' s ∩ Set.Icc a b =
      (fun y : ℝ => u + y) ⁻¹' (s ∩ Set.Icc (u + a) (u + b)) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
    constructor
    · rintro ⟨hy, ha, hb⟩
      exact ⟨hy, by linarith, by linarith⟩
    · rintro ⟨hy, ha, hb⟩
      exact ⟨hy, by linarith, by linarith⟩
  rw [hpre, measure_preimage_add]

private lemma sum_restrict_Ico {a : ℕ → ℝ} (ha : Monotone a) (μ : Measure ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range n, μ.restrict (Set.Ico (a m) (a (m + 1))) =
      μ.restrict (Set.Ico (a 0) (a n)) := by
  induction n with
  | zero =>
      simp [Set.Ico_self, Measure.restrict_empty]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, ← Measure.restrict_union _ measurableSet_Ico,
        Set.Ico_union_Ico_eq_Ico (ha (Nat.zero_le n)) (ha (Nat.le_succ n))]
      exact Set.disjoint_left.mpr fun _ hx1 hx2 => not_lt_of_ge hx2.1 hx1.2

/-- Exact Section 1.1 binary-digit decomposition: `Unif[-λ, λ]` equals the convolution of the
discrete uniform law on the `2^J` subinterval midpoints with `Unif[-√(3 σ_J), √(3 σ_J)]`. -/
theorem uniformSiteLaw_eq_prefix_conv_residual (lam : ℝ) (hlam : 0 < lam) (J : ℕ) :
    uniformSiteLaw lam = convolveMeasure (prefixLaw lam J) (uniformResidualLaw (sigmaJ lam J)) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
  have hsig : 0 < sigmaJ lam J := by
    unfold sigmaJ
    positivity
  haveI : IsProbabilityMeasure (uniformResidualLaw (sigmaJ lam J)) :=
    isProbabilityMeasure_uniformResidualLaw hsig
  let δ : ℝ := lam / (2 ^ J : ℝ)
  have hδ_pos : 0 < δ := div_pos hlam hpow
  have hsqrt : Real.sqrt (3 * sigmaJ lam J) = δ := by
    have hsq : 3 * sigmaJ lam J = δ ^ 2 := by
      unfold sigmaJ
      have h4 : ((4 : ℝ)⁻¹) ^ J = (((2 : ℝ) ^ J) ^ 2)⁻¹ := by
        rw [inv_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 J, pow_mul]
      dsimp only [δ]
      rw [h4, div_pow, div_eq_mul_inv]
      ring
    rw [hsq, Real.sqrt_sq hδ_pos.le]
  rw [prefixLaw_convolve]
  unfold uniformResidualLaw
  rw [hsqrt]
  let a : ℕ → ℝ := fun m => -lam + 2 * (m : ℝ) * δ
  have ha_mono : Monotone a := by
    intro i j hij
    have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    dsimp only [a]
    nlinarith
  have hterm : ∀ m : ℕ, (uniformIntervalLaw (-δ) δ).map (fun y : ℝ => prefixMidpoint lam J m + y) =
      ENNReal.ofReal ((δ - (-δ))⁻¹) • volume.restrict (Set.Ico (a m) (a (m + 1))) := by
    intro m
    rw [uniformIntervalLaw_map_add]
    have h1 : prefixMidpoint lam J m + (-δ) = a m := by
      unfold prefixMidpoint
      dsimp only [a, δ]
      ring
    have h2 : prefixMidpoint lam J m + δ = a (m + 1) := by
      unfold prefixMidpoint
      dsimp only [a, δ]
      push_cast
      ring
    rw [h1, h2]
  simp_rw [hterm, ← Finset.smul_sum, sum_restrict_Ico ha_mono volume (2 ^ J)]
  have ha0 : a 0 = -lam := by
    dsimp only [a]
    ring
  have haN : a (2 ^ J) = lam := by
    dsimp only [a, δ]
    rw [Nat.cast_pow, Nat.cast_ofNat]
    field_simp [hpow.ne']
    ring
  rw [ha0, haN, restrict_Ico_eq_restrict_Icc, smul_smul,
    ← ENNReal.ofReal_mul (by positivity)]
  unfold uniformSiteLaw uniformIntervalLaw
  have hcoef : (lam - -lam)⁻¹ = ((2 ^ J : ℝ))⁻¹ * (δ - -δ)⁻¹ := by
    have hsub1 : lam - -lam = 2 * lam := by ring
    have hsub2 : δ - -δ = (2 * lam) / (2 ^ J : ℝ) := by dsimp only [δ]; ring
    rw [hsub1, hsub2, inv_div, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hpow.ne', one_mul]
  rw [hcoef]

private lemma gaussMixture_conv_le_const_mul_volume (lam : ℝ) (J : ℕ) (s_param : ℝ)
    (hlam : 0 < lam) (hs0 : 0 ≤ s_param) (hs : s_param ≤ sigmaJ lam J / 2) :
    convolveMeasure (prefixLaw lam J) (gaussianResidualLaw (sigmaJ lam J - s_param)) ≤
      ENNReal.ofReal (4 / lam) • (volume : Measure ℝ) := by
  have hsig : 0 < sigmaJ lam J := by
    unfold sigmaJ
    positivity
  let var : ℝ := sigmaJ lam J - s_param
  have hvar : 0 < var := by
    dsimp only [var]
    linarith
  let vnn : ℝ≥0 := Real.toNNReal var
  have hv_coe : (vnn : ℝ) = var := Real.coe_toNNReal var hvar.le
  have hvnn_ne : vnn ≠ 0 := (Real.toNNReal_pos.mpr hvar).ne'
  have hconv : convolveMeasure (prefixLaw lam J) (gaussianResidualLaw var) =
      ENNReal.ofReal (((2 ^ J : ℝ))⁻¹) •
        ∑ m ∈ Finset.range (2 ^ J),
          ProbabilityTheory.gaussianReal (prefixMidpoint lam J m) vnn := by
    haveI : IsProbabilityMeasure (gaussianResidualLaw var) :=
      isProbabilityMeasure_gaussianResidualLaw var
    rw [prefixLaw_convolve]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold gaussianResidualLaw
    change (ProbabilityTheory.gaussianReal 0 vnn).map (fun y : ℝ => prefixMidpoint lam J m + y) =
      ProbabilityTheory.gaussianReal (prefixMidpoint lam J m) vnn
    rw [ProbabilityTheory.gaussianReal_map_const_add, zero_add]
  change convolveMeasure (prefixLaw lam J) (gaussianResidualLaw var) ≤
    ENNReal.ofReal (4 / lam) • (volume : Measure ℝ)
  rw [hconv, Measure.le_iff]
  intro s _
  simp only [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  simp_rw [ProbabilityTheory.gaussianReal_apply _ hvnn_ne s]
  rw [← lintegral_finsetSum _ (fun m _ => ProbabilityTheory.measurable_gaussianPDF _ _),
    ← lintegral_const_mul _
      (Finset.measurable_sum _ (fun m _ => ProbabilityTheory.measurable_gaussianPDF _ _))]
  calc ∫⁻ y in s, ENNReal.ofReal (((2 ^ J : ℝ))⁻¹) *
        ∑ m ∈ Finset.range (2 ^ J), ProbabilityTheory.gaussianPDF (prefixMidpoint lam J m) vnn y
    _ ≤ ∫⁻ _ in s, ENNReal.ofReal (4 / lam) := by
        refine lintegral_mono fun y => ?_
        simp only [ProbabilityTheory.gaussianPDF]
        rw [← ENNReal.ofReal_sum_of_nonneg
            (fun m _ => ProbabilityTheory.gaussianPDFReal_nonneg _ _ y),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hdens : ((2 ^ J : ℝ))⁻¹ *
            ∑ m ∈ Finset.range (2 ^ J),
              ProbabilityTheory.gaussianPDFReal (prefixMidpoint lam J m) vnn y =
            gaussMixtureDensity lam J var y := by
          unfold ProbabilityTheory.gaussianPDFReal gaussMixtureDensity
          simp_rw [hv_coe]
        rw [hdens]
        exact Proofs.sec_1_1_gauss_mixture_density_bound lam J (sigmaJ lam J) s_param y
          hlam rfl hs0 hs
    _ = ENNReal.ofReal (4 / lam) * volume s := setLIntegral_const s (ENNReal.ofReal (4 / lam))

/-- Uniform-in-`N` single-site Lebesgue density upper bound `siteLaw ≤ (4 / λ) · volume` across
both comparison families (using `sec_1_1_gauss_mixture_density_bound`). -/
theorem siteLaw_le_const_mul_volume (L : ℕ) [NeZero L] (law : ComparisonLaw L)
    (lam : ℝ) (J : ℕ) (hlam : 0 < lam)
    (hscale : HasValidComparisonScale L lam) (hJ : IsResidualScale (torusSites L) lam J)
    (hlaw : law.IsValid) (x : Torus3 L) :
    siteLaw L law lam J x ≤ ENNReal.ofReal (4 / lam) • (volume : Measure ℝ) := by
  cases law with
  | mixed gaussSites =>
      simp only [siteLaw]
      split_ifs
      · have hsig0 : (0 : ℝ) ≤ sigmaJ lam J / 2 := by
          unfold sigmaJ
          positivity
        simpa only [sub_zero] using
          gaussMixture_conv_le_const_mul_volume lam J 0 hlam le_rfl hsig0
      · rw [Measure.le_iff]
        intro s hs
        simp only [uniformSiteLaw, uniformIntervalLaw, Measure.smul_apply, smul_eq_mul,
          Measure.restrict_apply hs]
        have hcoef : (lam - -lam)⁻¹ ≤ 4 / lam := by
          rw [show lam - -lam = 2 * lam by ring, ← one_div,
            div_le_div_iff₀ (by positivity) hlam]
          linarith
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef) (measure_mono Set.inter_subset_left)
  | brownian s_param =>
      simp only [siteLaw]
      have hs0 : 0 ≤ s_param := hlaw.1
      have hs_half : s_param ≤ sigmaJ lam J / 2 := by
        linarith [hlaw.2, hscale.2.2, hJ.1]
      exact gaussMixture_conv_le_const_mul_volume lam J s_param hlam hs0 hs_half

private lemma tendsto_pow_mul_exp_neg_div_sq (k : ℕ) {v : ℝ} (hv : 0 < v) :
    Filter.Tendsto (fun w : ℝ => w ^ k * Real.exp (-(w ^ 2) / (2 * v)))
      Filter.atTop (nhds 0) := by
  have hb : 0 < (2 * v)⁻¹ := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) (2 * v)⁻¹ hb) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with w hw
    positivity
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with w hw
    have hw0 : 0 ≤ w := by linarith
    rw [← Real.rpow_natCast w k]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hw0 _)
    have hw2 : w ≤ w ^ 2 := by nlinarith
    have h1 : -(w ^ 2) / (2 * v) = -(2 * v)⁻¹ * w ^ 2 := by ring
    rw [h1]
    nlinarith

private lemma hasDerivAt_exp_neg_div_sq {v : ℝ} (hv : 0 < v) (w : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2) / (2 * v)))
      (-(w / v) * Real.exp (-(w ^ 2) / (2 * v))) w := by
  convert ((hasDerivAt_pow 2 w).fun_neg.div_const (2 * v)).exp using 1
  push_cast
  field_simp [hv.ne']

private lemma hasDerivAt_antideriv_one {v : ℝ} (hv : 0 < v) (w : ℝ) :
    HasDerivAt (fun x : ℝ => -v * Real.exp (-(x ^ 2) / (2 * v)))
      (w * Real.exp (-(w ^ 2) / (2 * v))) w := by
  convert (hasDerivAt_exp_neg_div_sq hv w).const_mul (-v) using 1
  field_simp [hv.ne']

private lemma hasDerivAt_antideriv_two {v : ℝ} (hv : 0 < v) (w : ℝ) :
    HasDerivAt (fun x : ℝ => (-v * x) * Real.exp (-(x ^ 2) / (2 * v)))
      ((w ^ 2 - v) * Real.exp (-(w ^ 2) / (2 * v))) w := by
  convert ((hasDerivAt_id' w).const_mul (-v)).fun_mul (hasDerivAt_exp_neg_div_sq hv w) using 1
  field_simp [hv.ne']
  ring

private lemma hasDerivAt_antideriv_three {v : ℝ} (hv : 0 < v) (w : ℝ) :
    HasDerivAt (fun x : ℝ => (-(v * x ^ 2) - 2 * v ^ 2) * Real.exp (-(x ^ 2) / (2 * v)))
      (w ^ 3 * Real.exp (-(w ^ 2) / (2 * v))) w := by
  have hpoly : HasDerivAt (fun x : ℝ => -(v * x ^ 2) - 2 * v ^ 2)
      (-(v * (((2 : ℕ) : ℝ) * w ^ (2 - 1)))) w :=
    (((hasDerivAt_pow 2 w).const_mul v).fun_neg).sub_const (2 * v ^ 2)
  convert hpoly.fun_mul (hasDerivAt_exp_neg_div_sq hv w) using 1
  push_cast
  field_simp [hv.ne']
  ring

/-- Exact first, second, and third absolute moment bounds for `gaussianResidualLaw v` (`v > 0`). -/
theorem gaussianResidualLaw_moments (v : ℝ) (hv : 0 < v) :
    Integrable (fun w : ℝ => w) (gaussianResidualLaw v) ∧
    Integrable (fun w : ℝ => w ^ 2) (gaussianResidualLaw v) ∧
    Integrable (fun w : ℝ => |w| ^ 3) (gaussianResidualLaw v) ∧
    (∫ w : ℝ, w ∂gaussianResidualLaw v) = 0 ∧
    (∫ w : ℝ, w ^ 2 ∂gaussianResidualLaw v) = v ∧
    (∫ w : ℝ, |w| ^ 3 ∂gaussianResidualLaw v) ≤ 2 * v ^ ((3 : ℝ) / 2) := by
  let vnn : ℝ≥0 := Real.toNNReal v
  have hv_coe : (vnn : ℝ) = v := Real.coe_toNNReal v hv.le
  have hvnn_ne : vnn ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  have hint1 : Integrable (fun w : ℝ => w) (gaussianResidualLaw v) := by
    unfold gaussianResidualLaw
    exact memLp_one_iff_integrable.mp
      (ProbabilityTheory.memLp_id_gaussianReal' 1 ENNReal.one_ne_top)
  have hint2 : Integrable (fun w : ℝ => w ^ 2) (gaussianResidualLaw v) := by
    unfold gaussianResidualLaw
    have h := (ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := vnn)
      ((2 : ℕ) : ℝ≥0∞) (ENNReal.natCast_ne_top 2)).integrable_norm_pow'
    simpa only [id_eq, Real.norm_eq_abs, sq_abs] using h
  have hint3 : Integrable (fun w : ℝ => |w| ^ 3) (gaussianResidualLaw v) := by
    unfold gaussianResidualLaw
    have h := (ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := vnn)
      ((3 : ℕ) : ℝ≥0∞) (ENNReal.natCast_ne_top 3)).integrable_norm_pow'
    simpa only [id_eq, Real.norm_eq_abs] using h
  have hm1 : (∫ w : ℝ, w ∂gaussianResidualLaw v) = 0 := by
    unfold gaussianResidualLaw
    exact ProbabilityTheory.integral_id_gaussianReal
  have hm2 : (∫ w : ℝ, w ^ 2 ∂gaussianResidualLaw v) = v := by
    unfold gaussianResidualLaw
    change (∫ w : ℝ, w ^ 2 ∂ProbabilityTheory.gaussianReal 0 vnn) = v
    rw [← ProbabilityTheory.variance_of_integral_eq_zero measurable_id'.aemeasurable
      ProbabilityTheory.integral_id_gaussianReal,
      ProbabilityTheory.variance_fun_id_gaussianReal, hv_coe]
  have hint_Ioi3 : ∫ u in Set.Ioi (0 : ℝ), u ^ 3 * Real.exp (-(u ^ 2) / (2 * v)) = 2 * v ^ 2 := by
    have htend : Filter.Tendsto
        (fun x : ℝ => (-(v * x ^ 2) - 2 * v ^ 2) * Real.exp (-(x ^ 2) / (2 * v)))
        Filter.atTop (nhds 0) := by
      have h1 := (tendsto_pow_mul_exp_neg_div_sq 2 hv).const_mul (-v)
      have h2 := (tendsto_pow_mul_exp_neg_div_sq 0 hv).const_mul (-2 * v ^ 2)
      convert h1.add h2 using 1
      · ext x; ring
      · ring
    have hftc := integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun x _ => hasDerivAt_antideriv_three hv x)
      (fun x hx => by
        have hx0 : (0 : ℝ) < x := hx
        positivity)
      htend
    rw [hftc]
    have h0 : -((0 : ℝ) ^ 2) / (2 * v) = 0 := by ring
    rw [h0, Real.exp_zero]
    ring
  have hm3_eq : (∫ w : ℝ, |w| ^ 3 ∂gaussianResidualLaw v) =
      2 * ((Real.sqrt (2 * Real.pi * v))⁻¹ * (2 * v ^ 2)) := by
    unfold gaussianResidualLaw
    change (∫ w : ℝ, |w| ^ 3 ∂ProbabilityTheory.gaussianReal 0 vnn) = _
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hvnn_ne]
    let ψ : ℝ → ℝ := fun u =>
      (Real.sqrt (2 * Real.pi * v))⁻¹ * (u ^ 3 * Real.exp (-(u ^ 2) / (2 * v)))
    have hrew : (fun w : ℝ => ProbabilityTheory.gaussianPDFReal 0 vnn w • |w| ^ 3) =
        fun w : ℝ => ψ |w| := by
      ext w
      dsimp only [ψ]
      unfold ProbabilityTheory.gaussianPDFReal
      simp only [smul_eq_mul, sub_zero, hv_coe, sq_abs]
      ring
    rw [hrew, integral_comp_abs]
    dsimp only [ψ]
    rw [integral_const_mul, hint_Ioi3]
  have hm3 : (∫ w : ℝ, |w| ^ 3 ∂gaussianResidualLaw v) ≤ 2 * v ^ ((3 : ℝ) / 2) := by
    rw [hm3_eq]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    refine le_of_sq_le_sq ?_ (by positivity)
    have hB2 : (v ^ ((3 : ℝ) / 2)) ^ 2 = v ^ 3 := by
      rw [← Real.rpow_natCast (v ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hv.le,
        show ((3 : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hB2, mul_pow, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * v)]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hdiv : 2 / Real.pi ≤ 1 := (div_le_one hpi).mpr Real.two_le_pi
    have hsimp : (2 * Real.pi * v)⁻¹ * (2 * v ^ 2) ^ 2 = (2 / Real.pi) * v ^ 3 := by
      field_simp [hpi.ne', hv.ne']
    rw [hsimp]
    calc (2 / Real.pi) * v ^ 3 ≤ 1 * v ^ 3 :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = v ^ 3 := one_mul _
  exact ⟨hint1, hint2, hint3, hm1, hm2, hm3⟩

/-- Exponential Gaussian tail bound for quadratic test functions over `{w | r < |w|}` (`r > 0`, `v > 0`),
used in the Section 6 site-by-site replacement Taylor remainder. -/
theorem gaussianResidualLaw_quad_tail_bound (v r a0 a1 a2 : ℝ) (hv : 0 < v) (hr : 0 < r) :
    (∫ w in {w : ℝ | r < |w|}, (1 + |a0| + |a1| * |w| + |a2| * w ^ 2) ∂gaussianResidualLaw v) ≤
      2 * (1 + |a0| + |a1| * (r + 2 * v / r) + |a2| * (r ^ 2 + 4 * v)) *
        Real.exp (-(r ^ 2) / (4 * v)) := by
  let vnn : ℝ≥0 := Real.toNNReal v
  have hv_coe : (vnn : ℝ) = v := Real.coe_toNNReal v hv.le
  have hvnn_ne : vnn ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  let C : ℝ := (Real.sqrt (2 * Real.pi * v))⁻¹
  have hs_meas : MeasurableSet {w : ℝ | r < |w|} :=
    measurableSet_Ioi.preimage continuous_abs.measurable
  have hsymm :
      (∫ w in {w : ℝ | r < |w|}, (1 + |a0| + |a1| * |w| + |a2| * w ^ 2) ∂gaussianResidualLaw v) =
        2 * ∫ u in Set.Ioi r, C * Real.exp (-(u ^ 2) / (2 * v)) *
          (1 + |a0| + |a1| * u + |a2| * u ^ 2) := by
    unfold gaussianResidualLaw
    change (∫ w in {w : ℝ | r < |w|},
        (1 + |a0| + |a1| * |w| + |a2| * w ^ 2) ∂ProbabilityTheory.gaussianReal 0 vnn) = _
    rw [← integral_indicator hs_meas,
      ProbabilityTheory.integral_gaussianReal_eq_integral_smul hvnn_ne]
    let Φ : ℝ → ℝ := fun u =>
      (Set.Ioi r).indicator
        (fun u => C * Real.exp (-(u ^ 2) / (2 * v)) * (1 + |a0| + |a1| * u + |a2| * u ^ 2)) u
    have hrew : (fun w : ℝ => ProbabilityTheory.gaussianPDFReal 0 vnn w •
        ({w : ℝ | r < |w|}).indicator (fun w => 1 + |a0| + |a1| * |w| + |a2| * w ^ 2) w) =
        fun w : ℝ => Φ |w| := by
      ext w
      dsimp only [Φ, C]
      unfold ProbabilityTheory.gaussianPDFReal
      by_cases hw : r < |w|
      · have hw1 : w ∈ {w : ℝ | r < |w|} := hw
        have hw2 : |w| ∈ Set.Ioi r := hw
        rw [Set.indicator_of_mem hw1, Set.indicator_of_mem hw2]
        simp only [smul_eq_mul, sub_zero, hv_coe, sq_abs]
      · have hw1 : w ∉ {w : ℝ | r < |w|} := hw
        have hw2 : |w| ∉ Set.Ioi r := hw
        rw [Set.indicator_of_notMem hw1, Set.indicator_of_notMem hw2, smul_zero]
    rw [hrew, integral_comp_abs]
    dsimp only [Φ]
    rw [setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hr.le)]
  have hE0_int : Integrable (fun u : ℝ => Real.exp (-(u ^ 2) / (2 * v))) := by
    refine (integrable_exp_neg_mul_sq (b := (2 * v)⁻¹) (by positivity)).congr
      (Filter.Eventually.of_forall fun u => ?_)
    congr 1; ring
  have hE1_int : Integrable (fun u : ℝ => u * Real.exp (-(u ^ 2) / (2 * v))) := by
    refine (integrable_mul_exp_neg_mul_sq (b := (2 * v)⁻¹) (by positivity)).congr
      (Filter.Eventually.of_forall fun u => ?_)
    congr 2; ring
  have hE2_int : Integrable (fun u : ℝ => u ^ 2 * Real.exp (-(u ^ 2) / (2 * v))) := by
    refine (integrable_rpow_mul_exp_neg_mul_sq (b := (2 * v)⁻¹) (by positivity)
      (s := (2 : ℝ)) (by norm_num)).congr (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    have hexp_eq : -(2 * v)⁻¹ * u ^ 2 = -(u ^ 2) / (2 * v) := by ring
    rw [Real.rpow_two, hexp_eq]
  let I0 : ℝ := ∫ u in Set.Ioi r, Real.exp (-(u ^ 2) / (2 * v))
  let I1 : ℝ := ∫ u in Set.Ioi r, u * Real.exp (-(u ^ 2) / (2 * v))
  let I2 : ℝ := ∫ u in Set.Ioi r, u ^ 2 * Real.exp (-(u ^ 2) / (2 * v))
  have hsplit :
      2 * (∫ u in Set.Ioi r, C * Real.exp (-(u ^ 2) / (2 * v)) *
          (1 + |a0| + |a1| * u + |a2| * u ^ 2)) =
        (1 + |a0|) * (2 * C * I0) + |a1| * (2 * C * I1) + |a2| * (2 * C * I2) := by
    have h0 : IntegrableOn (fun u : ℝ => ((1 + |a0|) * C) * Real.exp (-(u ^ 2) / (2 * v)))
        (Set.Ioi r) :=
      hE0_int.integrableOn.const_mul ((1 + |a0|) * C)
    have h1 : IntegrableOn (fun u : ℝ => (|a1| * C) * (u * Real.exp (-(u ^ 2) / (2 * v))))
        (Set.Ioi r) :=
      hE1_int.integrableOn.const_mul (|a1| * C)
    have h2 : IntegrableOn (fun u : ℝ => (|a2| * C) * (u ^ 2 * Real.exp (-(u ^ 2) / (2 * v))))
        (Set.Ioi r) :=
      hE2_int.integrableOn.const_mul (|a2| * C)
    have h01 : IntegrableOn (fun u : ℝ =>
        ((1 + |a0|) * C) * Real.exp (-(u ^ 2) / (2 * v)) +
        (|a1| * C) * (u * Real.exp (-(u ^ 2) / (2 * v)))) (Set.Ioi r) :=
      h0.fun_add h1
    have hint_sum :
        (∫ u in Set.Ioi r, C * Real.exp (-(u ^ 2) / (2 * v)) *
            (1 + |a0| + |a1| * u + |a2| * u ^ 2)) =
          ((1 + |a0|) * C) * I0 + (|a1| * C) * I1 + (|a2| * C) * I2 := by
      calc (∫ u in Set.Ioi r, C * Real.exp (-(u ^ 2) / (2 * v)) *
              (1 + |a0| + |a1| * u + |a2| * u ^ 2))
        _ = ∫ u in Set.Ioi r,
              (((1 + |a0|) * C) * Real.exp (-(u ^ 2) / (2 * v)) +
                (|a1| * C) * (u * Real.exp (-(u ^ 2) / (2 * v)))) +
              (|a2| * C) * (u ^ 2 * Real.exp (-(u ^ 2) / (2 * v))) := by
            refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
            ring
        _ = (∫ u in Set.Ioi r,
              ((1 + |a0|) * C) * Real.exp (-(u ^ 2) / (2 * v)) +
              (|a1| * C) * (u * Real.exp (-(u ^ 2) / (2 * v)))) +
            (∫ u in Set.Ioi r,
              (|a2| * C) * (u ^ 2 * Real.exp (-(u ^ 2) / (2 * v)))) :=
            integral_add h01 h2
        _ = ((∫ u in Set.Ioi r, ((1 + |a0|) * C) * Real.exp (-(u ^ 2) / (2 * v))) +
              (∫ u in Set.Ioi r, (|a1| * C) * (u * Real.exp (-(u ^ 2) / (2 * v))))) +
            (∫ u in Set.Ioi r, (|a2| * C) * (u ^ 2 * Real.exp (-(u ^ 2) / (2 * v)))) :=
            congrArg (· + ∫ u in Set.Ioi r, (|a2| * C) * (u ^ 2 * Real.exp (-(u ^ 2) / (2 * v))))
              (integral_add h0 h1)
        _ = ((1 + |a0|) * C) * I0 + (|a1| * C) * I1 + (|a2| * C) * I2 := by
            dsimp only [I0, I1, I2]
            rw [integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hint_sum]
    ring
  have hexp_le : Real.exp (-(r ^ 2) / (2 * v)) ≤ Real.exp (-(r ^ 2) / (4 * v)) := by
    refine Real.exp_le_exp.mpr ?_
    have hdiff : -(r ^ 2) / (4 * v) - (-(r ^ 2) / (2 * v)) = r ^ 2 / (4 * v) := by
      field_simp [hv.ne']
      ring
    have hpos : 0 ≤ r ^ 2 / (4 * v) := by positivity
    linarith
  have hB0 : 2 * C * I0 ≤ 2 * Real.exp (-(r ^ 2) / (4 * v)) := by
    have hE4_int : Integrable (fun u : ℝ => Real.exp (-(4 * v)⁻¹ * u ^ 2)) :=
      integrable_exp_neg_mul_sq (by positivity : 0 < (4 * v)⁻¹)
    have hI0_le1 : I0 ≤ ∫ u in Set.Ioi r,
        Real.exp (-(r ^ 2) / (4 * v)) * Real.exp (-(4 * v)⁻¹ * u ^ 2) := by
      refine setIntegral_mono_on hE0_int.integrableOn
        (hE4_int.integrableOn.const_mul (Real.exp (-(r ^ 2) / (4 * v))))
        measurableSet_Ioi fun u hu => ?_
      have hur : r < u := hu
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hdiff : (-(r ^ 2) / (4 * v) + -(4 * v)⁻¹ * u ^ 2) - (-(u ^ 2) / (2 * v)) =
          (u ^ 2 - r ^ 2) / (4 * v) := by
        field_simp [hv.ne']
        ring
      have hsq : r ^ 2 ≤ u ^ 2 := by nlinarith
      have hdiv_nonneg : 0 ≤ (u ^ 2 - r ^ 2) / (4 * v) :=
        div_nonneg (sub_nonneg.mpr hsq) (by positivity)
      linarith
    have hI0_le2 : (∫ u in Set.Ioi r,
        Real.exp (-(r ^ 2) / (4 * v)) * Real.exp (-(4 * v)⁻¹ * u ^ 2)) ≤
        ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-(r ^ 2) / (4 * v)) * Real.exp (-(4 * v)⁻¹ * u ^ 2) := by
      exact setIntegral_mono_set
        (hE4_int.integrableOn.const_mul (Real.exp (-(r ^ 2) / (4 * v))))
        (Filter.Eventually.of_forall fun u => by positivity)
        (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi hr.le))
    have hI0_eval : (∫ u in Set.Ioi (0 : ℝ),
        Real.exp (-(r ^ 2) / (4 * v)) * Real.exp (-(4 * v)⁻¹ * u ^ 2)) =
        Real.exp (-(r ^ 2) / (4 * v)) * (Real.sqrt (Real.pi / (4 * v)⁻¹) / 2) := by
      rw [integral_const_mul, integral_gaussian_Ioi]
    have hI0_bound : I0 ≤ Real.exp (-(r ^ 2) / (4 * v)) *
        (Real.sqrt (Real.pi / (4 * v)⁻¹) / 2) :=
      (hI0_le1.trans hI0_le2).trans_eq hI0_eval
    have hM_le : 2 * C * (Real.sqrt (Real.pi / (4 * v)⁻¹) / 2) ≤ 2 := by
      refine le_of_sq_le_sq ?_ zero_le_two
      have hsimp1 : 2 * C * (Real.sqrt (Real.pi / (4 * v)⁻¹) / 2) =
          C * Real.sqrt (4 * Real.pi * v) := by
        have harg : Real.pi / (4 * v)⁻¹ = 4 * Real.pi * v := by
          field_simp [hv.ne']
        rw [harg]
        ring
      rw [hsimp1, mul_pow]
      dsimp only [C]
      rw [inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * v),
        Real.sq_sqrt (by positivity : 0 ≤ 4 * Real.pi * v)]
      have hpi : 0 < Real.pi := Real.pi_pos
      have hval : (2 * Real.pi * v)⁻¹ * (4 * Real.pi * v) = 2 := by
        field_simp [hpi.ne', hv.ne']
        ring
      rw [hval]
      norm_num
    calc 2 * C * I0
      _ ≤ 2 * C * (Real.exp (-(r ^ 2) / (4 * v)) * (Real.sqrt (Real.pi / (4 * v)⁻¹) / 2)) :=
          mul_le_mul_of_nonneg_left hI0_bound (by positivity)
      _ = (2 * C * (Real.sqrt (Real.pi / (4 * v)⁻¹) / 2)) * Real.exp (-(r ^ 2) / (4 * v)) := by
          ring
      _ ≤ 2 * Real.exp (-(r ^ 2) / (4 * v)) :=
          mul_le_mul_of_nonneg_right hM_le (Real.exp_pos _).le
  have hI1_eq : I1 = v * Real.exp (-(r ^ 2) / (2 * v)) := by
    have htend : Filter.Tendsto (fun x : ℝ => -v * Real.exp (-(x ^ 2) / (2 * v)))
        Filter.atTop (nhds 0) := by
      convert (tendsto_pow_mul_exp_neg_div_sq 0 hv).const_mul (-v) using 1
      · ext x; simp
      · ring
    have hftc := integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun x _ => hasDerivAt_antideriv_one hv x)
      (fun x hx => by
        have hxr : r < x := hx
        have hx0 : 0 < x := lt_trans hr hxr
        positivity)
      htend
    dsimp only [I1]
    rw [hftc]
    ring
  have hB1 : 2 * C * I1 ≤ 2 * (r + 2 * v / r) * Real.exp (-(r ^ 2) / (4 * v)) := by
    rw [hI1_eq]
    have hCv : C * v ≤ r + 2 * v / r := by
      refine le_of_sq_le_sq ?_ (by positivity)
      dsimp only [C]
      rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * v)]
      have hpi : 0 < Real.pi := Real.pi_pos
      have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have h1 : (2 * Real.pi * v)⁻¹ * v ^ 2 = (2 * Real.pi)⁻¹ * v := by
        field_simp [hpi.ne', hv.ne']
      have h2 : (2 * Real.pi)⁻¹ ≤ 1 := by
        rw [← one_div, div_le_one (by positivity)]
        linarith
      have h3 : (2 * Real.pi)⁻¹ * v ≤ 4 * v := by
        calc (2 * Real.pi)⁻¹ * v ≤ 1 * v := mul_le_mul_of_nonneg_right h2 hv.le
          _ ≤ 4 * v := by linarith
      have h4 : 4 * v ≤ (r + 2 * v / r) ^ 2 := by
        have hexpand : (r + 2 * v / r) ^ 2 - 4 * v = r ^ 2 + (2 * v / r) ^ 2 := by
          field_simp [hr.ne']
          ring
        have hnn : 0 ≤ r ^ 2 + (2 * v / r) ^ 2 := by positivity
        linarith
      linarith
    calc 2 * C * (v * Real.exp (-(r ^ 2) / (2 * v)))
      _ = 2 * (C * v) * Real.exp (-(r ^ 2) / (2 * v)) := by ring
      _ ≤ 2 * (r + 2 * v / r) * Real.exp (-(r ^ 2) / (4 * v)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hCv zero_le_two) hexp_le
            (Real.exp_pos _).le (by positivity)
  have hI2_eq : I2 = v * r * Real.exp (-(r ^ 2) / (2 * v)) + v * I0 := by
    have htend : Filter.Tendsto (fun x : ℝ => (-v * x) * Real.exp (-(x ^ 2) / (2 * v)))
        Filter.atTop (nhds 0) := by
      convert (tendsto_pow_mul_exp_neg_div_sq 1 hv).const_mul (-v) using 1
      · ext x; ring
      · ring
    have hint_diff : IntegrableOn
        (fun u : ℝ => (u ^ 2 - v) * Real.exp (-(u ^ 2) / (2 * v))) (Set.Ioi r) := by
      exact ((hE2_int.sub' (hE0_int.const_mul v)).congr
        (Filter.Eventually.of_forall fun u => by dsimp only; ring)).integrableOn
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun x _ => hasDerivAt_antideriv_two hv x)
      hint_diff
      htend
    have hsplit2 : I2 =
        (∫ u in Set.Ioi r, (u ^ 2 - v) * Real.exp (-(u ^ 2) / (2 * v))) + v * I0 := by
      dsimp only [I2, I0]
      rw [← integral_const_mul, ← integral_add hint_diff (hE0_int.integrableOn.const_mul v)]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      ring
    rw [hsplit2, hftc]
    ring
  have hB2 : 2 * C * I2 ≤ 2 * (r ^ 2 + 4 * v) * Real.exp (-(r ^ 2) / (4 * v)) := by
    rw [hI2_eq]
    have h2Cvr : 2 * C * v * r ≤ r ^ 2 + v := by
      refine le_of_sq_le_sq ?_ (by positivity)
      dsimp only [C]
      rw [mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * v)]
      have hpi : 0 < Real.pi := Real.pi_pos
      have hdiv : 2 / Real.pi ≤ 1 := (div_le_one hpi).mpr Real.two_le_pi
      have h1 : 2 ^ 2 * (2 * Real.pi * v)⁻¹ * v ^ 2 * r ^ 2 = (2 / Real.pi) * (v * r ^ 2) := by
        field_simp [hpi.ne', hv.ne']
      have h2 : (2 / Real.pi) * (v * r ^ 2) ≤ 1 * (v * r ^ 2) :=
        mul_le_mul_of_nonneg_right hdiv (by positivity)
      have h3 : 4 * (v * r ^ 2) ≤ (r ^ 2 + v) ^ 2 := by
        have hsq : 0 ≤ (r ^ 2 - v) ^ 2 := sq_nonneg (r ^ 2 - v)
        linarith
      rw [h1]
      have hvr : 0 ≤ v * r ^ 2 := by positivity
      linarith
    calc 2 * C * (v * r * Real.exp (-(r ^ 2) / (2 * v)) + v * I0)
      _ = (2 * C * v * r) * Real.exp (-(r ^ 2) / (2 * v)) + v * (2 * C * I0) := by ring
      _ ≤ (r ^ 2 + v) * Real.exp (-(r ^ 2) / (4 * v)) +
            v * (2 * Real.exp (-(r ^ 2) / (4 * v))) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left hB0 hv.le)
          exact mul_le_mul h2Cvr hexp_le (Real.exp_pos _).le (by positivity)
      _ = (r ^ 2 + 3 * v) * Real.exp (-(r ^ 2) / (4 * v)) := by ring
      _ ≤ 2 * (r ^ 2 + 4 * v) * Real.exp (-(r ^ 2) / (4 * v)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
          linarith
  rw [hsymm, hsplit]
  calc (1 + |a0|) * (2 * C * I0) + |a1| * (2 * C * I1) + |a2| * (2 * C * I2)
    _ ≤ (1 + |a0|) * (2 * Real.exp (-(r ^ 2) / (4 * v))) +
          |a1| * (2 * (r + 2 * v / r) * Real.exp (-(r ^ 2) / (4 * v))) +
          |a2| * (2 * (r ^ 2 + 4 * v) * Real.exp (-(r ^ 2) / (4 * v))) := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul_of_nonneg_left hB0 (by positivity)
        · exact mul_le_mul_of_nonneg_left hB1 (abs_nonneg a1)
        · exact mul_le_mul_of_nonneg_left hB2 (abs_nonneg a2)
    _ = 2 * (1 + |a0| + |a1| * (r + 2 * v / r) + |a2| * (r ^ 2 + 4 * v)) *
          Real.exp (-(r ^ 2) / (4 * v)) := by ring

end Anderson3DGOE.Concrete
