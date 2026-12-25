-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Defs.ConcreteModel
public import Anderson3DGOE.Concrete.PoissonApprox
public import Anderson3DGOE.Concrete.MeasureProperties
public import Anderson3DGOE.Concrete.Lemma61
public import Anderson3DGOE.Concrete.StageInterfaces
public import Anderson3DGOE.Concrete.ResolventDerivs
public import Anderson3DGOE.Concrete.Section5AuxLimit
import Anderson3DGOE.Proofs.ModelScales
import Anderson3DGOE.Proofs.ReplacementTaylor
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

@[expose] public section

namespace Anderson3DGOE.Concrete

open scoped BigOperators ENNReal
open MeasureTheory

/-! ### Concrete Section 6: Poisson Smoothing Bound, Site-by-Site Replacement, and Theorem 1.1(a) -/

/-! #### 1. Continuity of Poisson Convolution and Concrete Smoothing Error Bound -/

private lemma exists_supp_Icc {f : ℝ → ℝ} (hf : IsNonnegCompactCont f) :
    ∃ R : ℝ, 0 < R ∧ ∀ u : ℝ, u ∉ Set.Icc (-R) R → f u = 0 := by
  have hbdd : Bornology.IsBounded (tsupport f) := hf.2.1.isBounded
  rcases hbdd.subset_closedBall (0 : ℝ) with ⟨R₀, hR₀⟩
  refine ⟨max R₀ 1, by positivity, fun u hu => ?_⟩
  by_contra hne
  have hmem : u ∈ tsupport f := subset_tsupport f (Function.mem_support.mpr hne)
  have hball := hR₀ hmem
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
  have hle : |u| ≤ max R₀ 1 := le_trans hball (le_max_left _ _)
  exact hu (abs_le.mp hle)

private lemma exists_bound_compactCont {f : ℝ → ℝ} (hf : IsNonnegCompactCont f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : ℝ, f u ≤ M := by
  rcases exists_supp_Icc hf with ⟨R, hR, hsupp⟩
  have hne : (Set.Icc (-R) R).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc.exists_isMaxOn hne hf.1.continuousOn
  refine ⟨f u₀, hf.2.2 u₀, fun u => ?_⟩
  by_cases hu : u ∈ Set.Icc (-R) R
  · exact hu₀ hu
  · rw [hsupp u hu]
    exact hf.2.2 u₀

theorem continuous_poissonConvolve (b : ℝ) (hb : 0 < b) (f : ℝ → ℝ) (hf : IsNonnegCompactCont f) :
    Continuous (poissonConvolve b f) := by
  rcases exists_supp_Icc hf with ⟨R, hR, hsupp⟩
  rcases exists_bound_compactCont hf with ⟨M, hM, hfM⟩
  have hrew : ∀ x : ℝ, poissonConvolve b f x =
      ∫ u : ℝ, (Set.Icc (-R) R).indicator (fun u => poissonKernel b (x - u) * f u) u := by
    intro x
    unfold poissonConvolve
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ Set.Icc (-R) R
    · simp [Set.indicator_of_mem hu]
    · simp [Set.indicator_of_notMem hu, hsupp u hu]
  have hrew_fun : poissonConvolve b f = fun x =>
      ∫ u : ℝ, (Set.Icc (-R) R).indicator (fun u => poissonKernel b (x - u) * f u) u :=
    funext hrew
  rw [hrew_fun]
  let bound : ℝ → ℝ := (Set.Icc (-R) R).indicator (fun _ => (Real.pi * b)⁻¹ * M)
  have hbound_int : Integrable bound volume := by
    have hfin : volume (Set.Icc (-R) R) ≠ ⊤ := measure_Icc_lt_top.ne
    exact (integrableOn_const hfin).integrable_indicator measurableSet_Icc
  refine MeasureTheory.continuous_of_dominated ?_ ?_ hbound_int ?_
  · intro x
    have hcont_u : Continuous (fun u : ℝ => poissonKernel b (x - u) * f u) := by
      unfold poissonKernel
      exact (continuous_const.div
        (continuous_const.mul (((continuous_const.sub continuous_id).pow 2).add continuous_const))
        (fun u => ne_of_gt (mul_pos Real.pi_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hb 2))))).mul hf.1
    exact (hcont_u.measurable.indicator measurableSet_Icc).aestronglyMeasurable
  · intro x
    refine Filter.Eventually.of_forall fun u => ?_
    by_cases hu : u ∈ Set.Icc (-R) R
    · simp only [Set.indicator_of_mem hu, bound, Real.norm_eq_abs]
      have hpk_pos : 0 < poissonKernel b (x - u) := (poissonKernel_integral_eq_one b hb).1 (x - u)
      have hnn : 0 ≤ poissonKernel b (x - u) * f u := mul_nonneg hpk_pos.le (hf.2.2 u)
      rw [abs_of_nonneg hnn]
      have hpk_le : poissonKernel b (x - u) ≤ (Real.pi * b)⁻¹ := by
        unfold poissonKernel
        have hden : Real.pi * b ^ 2 ≤ Real.pi * ((x - u) ^ 2 + b ^ 2) := by
          gcongr
          exact le_add_of_nonneg_left (sq_nonneg _)
        calc b / (Real.pi * ((x - u) ^ 2 + b ^ 2))
            ≤ b / (Real.pi * b ^ 2) := div_le_div_of_nonneg_left hb.le (by positivity) hden
          _ = (Real.pi * b)⁻¹ := by
              field_simp [ne_of_gt hb, Real.pi_ne_zero]
      exact mul_le_mul hpk_le (hfM u) (hf.2.2 u) (by positivity)
    · simp [Set.indicator_of_notMem hu, bound]
  · refine Filter.Eventually.of_forall fun u => ?_
    by_cases hu : u ∈ Set.Icc (-R) R
    · simp only [Set.indicator_of_mem hu]
      unfold poissonKernel
      exact (continuous_const.div
        (continuous_const.mul (((continuous_id.sub continuous_const).pow 2).add continuous_const))
        (fun x => ne_of_gt (mul_pos Real.pi_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hb 2))))).mul
        continuous_const
    · simp only [Set.indicator_of_notMem hu]
      exact continuous_const

theorem poissonConvolve_nonneg (b : ℝ) (hb : 0 < b) (f : ℝ → ℝ) (hf : IsNonnegCompactCont f) (x : ℝ) :
    0 ≤ poissonConvolve b f x := by
  unfold poissonConvolve
  refine MeasureTheory.integral_nonneg fun u => ?_
  exact mul_nonneg ((poissonKernel_integral_eq_one b hb).1 (x - u)).le (hf.2.2 u)

private lemma abs_exp_neg_sub_exp_neg_le {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    |Real.exp (-a) - Real.exp (-c)| ≤ |a - c| := by
  have h1 : ∀ x y : ℝ, 0 ≤ x → x ≤ y → Real.exp (-x) - Real.exp (-y) ≤ y - x := by
    intro x y hx hxy
    have hle : Real.exp (-(y - x)) ≥ 1 - (y - x) := by
      have := Real.add_one_le_exp (-(y - x))
      linarith
    have hmul : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_le1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos _
    rw [hmul]
    nlinarith
  rcases le_total a c with hac | hca
  · have hge : Real.exp (-c) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonpos (sub_nonpos.mpr hac)]
    linarith [h1 a c ha hac]
  · have hge : Real.exp (-a) ≤ Real.exp (-c) := Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr hge), abs_of_nonneg (sub_nonneg.mpr hca)]
    linarith [h1 c a hc hca]

/-- **CONCRETE SMOOTHING ERROR BOUND (Section 6, from Lemma 6.1 `k = 1`)** — Zero own steps assumed!
For any valid comparison law `law`, `b > 0`, and `f ∈ C_c^+(ℝ)` with `p_b * f - f ∈ L^1(ℝ)`:
`|𝔼[exp(-𝒳_N(f))] - 𝔼[exp(-F_b(H))]| ≤ (4 / (lam * rhoE)) * ∫ |p_b * f - f|`. -/
theorem concrete_smoothing_error_bound (L : ℕ) [NeZero L]
    (law : ComparisonLaw L) (lam E rhoE b : ℝ) (J_cut : ℕ)
    (hlam : 0 < lam) (hscale : HasValidComparisonScale L lam)
    (hJ : IsResidualScale (torusSites L) lam J_cut) (hlaw : law.IsValid)
    (hrho : 0 < rhoE) (hb : 0 < b) (f : ℝ → ℝ) (hf : IsNonnegCompactCont f)
    (hIntDiff : Integrable (fun x : ℝ => |poissonConvolve b f x - f x|) volume) :
    |concreteLaplace L (comparisonProductLaw L law lam J_cut) E rhoE f -
      concreteSmoothedLaplace L (comparisonProductLaw L law lam J_cut) E rhoE b f| ≤
      (4 / (lam * rhoE)) * ∫ x : ℝ, |poissonConvolve b f x - f x| := by
  set μ := comparisonProductLaw L law lam J_cut
  have : IsProbabilityMeasure μ := isProbabilityMeasure_comparisonProductLaw L law lam J_cut hlam
  have hpc_cont := continuous_poissonConvolve b hb f hf
  have hpc_nn := poissonConvolve_nonneg b hb f hf
  have hg_cont : Continuous (fun x : ℝ => |poissonConvolve b f x - f x|) :=
    (hpc_cont.sub hf.1).abs
  have hmeas_f : Measurable (fun V : Torus3 L → ℝ =>
      Real.exp (-(∑ i : Torus3 L, f (unfoldedEigenvalues L E rhoE V i)))) :=
    Real.continuous_exp.measurable.comp
      ((measurable_sum_unfolded_cont L E rhoE hrho f hf.1 hf.2.2).neg)
  have hmeas_sm : Measurable (fun V : Torus3 L → ℝ =>
      Real.exp (-(smoothedFunctional L E rhoE b f V))) :=
    Real.continuous_exp.measurable.comp
      ((measurable_sum_unfolded_cont L E rhoE hrho (poissonConvolve b f) hpc_cont hpc_nn).neg)
  have hInt_f : Integrable (fun V : Torus3 L → ℝ =>
      Real.exp (-(∑ i : Torus3 L, f (unfoldedEigenvalues L E rhoE V i)))) μ := by
    refine Integrable.of_bound hmeas_f.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun V => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun i _ => hf.2.2 _))
  have hInt_sm : Integrable (fun V : Torus3 L → ℝ =>
      Real.exp (-(smoothedFunctional L E rhoE b f V))) μ := by
    refine Integrable.of_bound hmeas_sm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun V => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (smoothedFunctional_nonneg L E rhoE b hb f hf V))
  unfold concreteLaplace concreteSmoothedLaplace
  rw [← MeasureTheory.integral_sub hInt_f hInt_sm]
  have hstep1 : |∫ V, (Real.exp (-(∑ i : Torus3 L, f (unfoldedEigenvalues L E rhoE V i))) -
      Real.exp (-(smoothedFunctional L E rhoE b f V))) ∂μ| ≤
      ∫ V, |Real.exp (-(∑ i : Torus3 L, f (unfoldedEigenvalues L E rhoE V i))) -
        Real.exp (-(smoothedFunctional L E rhoE b f V))| ∂μ := by
    simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
      (fun V => Real.exp (-(∑ i : Torus3 L, f (unfoldedEigenvalues L E rhoE V i))) -
        Real.exp (-(smoothedFunctional L E rhoE b f V)))
  have hrhs_nn : 0 ≤ (4 / (lam * rhoE)) * ∫ x : ℝ, |poissonConvolve b f x - f x| :=
    mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun _ => abs_nonneg _)
  have hstep2 : (∫ V, |Real.exp (-(∑ i : Torus3 L, f (unfoldedEigenvalues L E rhoE V i))) -
        Real.exp (-(smoothedFunctional L E rhoE b f V))| ∂μ) ≤
      (4 / (lam * rhoE)) * ∫ x : ℝ, |poissonConvolve b f x - f x| := by
    rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn]
    have hIntAbs : Integrable (fun V : Torus3 L → ℝ =>
        |Real.exp (-(∑ i : Torus3 L, f (unfoldedEigenvalues L E rhoE V i))) -
          Real.exp (-(smoothedFunctional L E rhoE b f V))|) μ :=
      (hInt_f.sub hInt_sm).abs
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hIntAbs
          (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
    have hpt : ∀ V : Torus3 L → ℝ,
        ENNReal.ofReal |Real.exp (-(∑ i : Torus3 L, f (unfoldedEigenvalues L E rhoE V i))) -
          Real.exp (-(smoothedFunctional L E rhoE b f V))| ≤
        ENNReal.ofReal (∑ i : Torus3 L, |poissonConvolve b f (unfoldedEigenvalues L E rhoE V i) -
          f (unfoldedEigenvalues L E rhoE V i)|) := by
      intro V
      apply ENNReal.ofReal_le_ofReal
      have h1 := abs_exp_neg_sub_exp_neg_le
        (Finset.sum_nonneg (s := Finset.univ) fun i _ => hf.2.2 (unfoldedEigenvalues L E rhoE V i))
        (smoothedFunctional_nonneg L E rhoE b hb f hf V)
      have h2 : |(∑ i : Torus3 L, f (unfoldedEigenvalues L E rhoE V i)) -
          smoothedFunctional L E rhoE b f V| ≤
          ∑ i : Torus3 L, |poissonConvolve b f (unfoldedEigenvalues L E rhoE V i) -
            f (unfoldedEigenvalues L E rhoE V i)| := by
        unfold smoothedFunctional
        rw [abs_sub_comm, ← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
      exact le_trans h1 h2
    calc (∫⁻ V, ENNReal.ofReal |Real.exp (-(∑ i : Torus3 L, f (unfoldedEigenvalues L E rhoE V i))) -
            Real.exp (-(smoothedFunctional L E rhoE b f V))| ∂μ)
        ≤ ∫⁻ V, ENNReal.ofReal (∑ i : Torus3 L, |poissonConvolve b f (unfoldedEigenvalues L E rhoE V i) -
            f (unfoldedEigenvalues L E rhoE V i)|) ∂μ := MeasureTheory.lintegral_mono hpt
      _ ≤ ENNReal.ofReal (4 / (lam * rhoE)) *
            ∫⁻ u : ℝ, ENNReal.ofReal |poissonConvolve b f u - f u| ∂volume :=
          lintegral_sum_unfolded_le L law lam E rhoE J_cut hlam hscale hJ hlaw hrho
            (fun u => |poissonConvolve b f u - f u|) hg_cont (fun _ => abs_nonneg _)
      _ = ENNReal.ofReal (4 / (lam * rhoE)) *
            ENNReal.ofReal (∫ u : ℝ, |poissonConvolve b f u - f u|) := by
          rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hIntDiff
            (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
      _ = ENNReal.ofReal ((4 / (lam * rhoE)) * ∫ u : ℝ, |poissonConvolve b f u - f u|) :=
          (ENNReal.ofReal_mul (by positivity)).symm
  exact le_trans hstep1 hstep2

/-! #### 2. Hybrid Replacement Endpoints & Convolve-Measure Fubini Helpers -/

theorem hybridReplacementLaw_zero (L : ℕ) [NeZero L] (lam : ℝ) (J_cut : ℕ)
    (order : Fin (torusSites L) ≃ Torus3 L) :
    hybridReplacementLaw L lam J_cut order 0 = allGaussianProductLaw L lam J_cut := by
  unfold hybridReplacementLaw allGaussianProductLaw
  congr 2
  ext x
  simp

theorem hybridReplacementLaw_full (L : ℕ) [NeZero L] (lam : ℝ) (J_cut : ℕ)
    (order : Fin (torusSites L) ≃ Torus3 L) :
    hybridReplacementLaw L lam J_cut order (torusSites L) = uniformProductLaw L lam := by
  unfold hybridReplacementLaw uniformProductLaw comparisonProductLaw
  congr 1
  funext x
  unfold siteLaw
  have hnot : x ∉ Finset.univ.filter (fun y : Torus3 L => torusSites L ≤ (order.symm y).val) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    exact (order.symm x).isLt
  simp [hnot]

/-- Integrating a bounded measurable function against `convolveMeasure (prefixLaw lam J) ν`
equals the finite `2^{-J}` average over `k < 2^J` of `∫ w, h (prefixMidpoint lam J k + w) ∂ν`. -/
theorem integral_convolveMeasure_prefixLaw (lam : ℝ) (J : ℕ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (h : ℝ → ℝ) (hmeas : Measurable h) (C : ℝ) (hC : ∀ x, |h x| ≤ C) :
    (∫ t : ℝ, h t ∂(convolveMeasure (prefixLaw lam J) ν)) =
      ((2 ^ J : ℝ))⁻¹ * ∑ k ∈ Finset.range (2 ^ J),
        ∫ w : ℝ, h (prefixMidpoint lam J k + w) ∂ν := by
  have : IsProbabilityMeasure (prefixLaw lam J) := isProbabilityMeasure_prefixLaw lam J
  have : IsProbabilityMeasure (convolveMeasure (prefixLaw lam J) ν) :=
    isProbabilityMeasure_convolveMeasure (prefixLaw lam J) ν
  have hInt_conv : Integrable h (convolveMeasure (prefixLaw lam J) ν) :=
    Integrable.of_bound hmeas.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using hC x)
  unfold convolveMeasure
  have hadd : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
  rw [MeasureTheory.integral_map hadd.aemeasurable hmeas.aestronglyMeasurable]
  have hInt_prod : Integrable (fun p : ℝ × ℝ => h (p.1 + p.2)) ((prefixLaw lam J).prod ν) :=
    Integrable.of_bound (hmeas.comp hadd).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hC (p.1 + p.2))
  rw [MeasureTheory.integral_prod _ hInt_prod]
  unfold prefixLaw
  rw [MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  congr 1
  rw [MeasureTheory.integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [MeasureTheory.integral_dirac]
  · intro k _
    have hm_unc : StronglyMeasurable (Function.uncurry fun u w : ℝ => h (u + w)) :=
      (hmeas.comp hadd).stronglyMeasurable
    refine Integrable.of_bound hm_unc.integral_prod_right.aestronglyMeasurable
      (max C 0) (Filter.Eventually.of_forall fun u => ?_)
    have hle := MeasureTheory.norm_integral_le_integral_norm (fun w => h (u + w)) (μ := ν)
    calc ‖∫ w, h (u + w) ∂ν‖ ≤ ∫ w, ‖h (u + w)‖ ∂ν := hle
      _ ≤ ∫ _w, max C 0 ∂ν := by
          refine MeasureTheory.integral_mono
            (Integrable.of_bound (hmeas.comp (measurable_const.add measurable_id)).aestronglyMeasurable.norm C
              (Filter.Eventually.of_forall fun w => by simp [Real.norm_eq_abs, hC]))
            (integrable_const _) fun w => by
              rw [Real.norm_eq_abs]; exact le_trans (hC _) (le_max_left _ _)
      _ = max C 0 := by simp [MeasureTheory.measureReal_def]

/-- Bochner integral single-site split identity for a bounded measurable function against
`Measure.pi μ` (probability measures). -/
theorem integral_pi_split_site {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (x : ι)
    (F : (ι → ℝ) → ℝ) (hFmeas : Measurable F) (C : ℝ) (hFC : ∀ V, |F V| ≤ C) :
    (∫ V, F V ∂(Measure.pi μ)) =
      ∫ W, (∫ t, F (Function.update ((siteSplitEquiv x).symm (0, W)) x t) ∂(μ x))
        ∂(Measure.pi fun y : {y : ι // y ≠ x} => μ y.1) := by
  have hmp := measurePreserving_siteSplitEquiv μ x
  have hInt_pi : Integrable F (Measure.pi μ) :=
    Integrable.of_bound hFmeas.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun V => by simpa [Real.norm_eq_abs] using hFC V)
  have h1 : (∫ V, F V ∂(Measure.pi μ)) =
      ∫ p, F ((siteSplitEquiv x).symm p)
        ∂((μ x).prod (Measure.pi fun y : {y : ι // y ≠ x} => μ y.1)) := by
    rw [← hmp.symm.integral_comp (siteSplitEquiv x).symm.measurableEmbedding]
  rw [h1]
  have hInt_prod : Integrable (fun p => F ((siteSplitEquiv x).symm p))
      ((μ x).prod (Measure.pi fun y : {y : ι // y ≠ x} => μ y.1)) :=
    Integrable.of_bound (hFmeas.comp (siteSplitEquiv x).symm.measurable).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hFC _)
  rw [MeasureTheory.integral_prod_symm _ hInt_prod]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [siteSplitEquiv_symm_eq_update]

/-! #### 3. Concrete Single-Site Two-Moment-Matching Replacement Bound -/

/-- Exact moments `0, v, (3√3/4) v^{3/2}` for `uniformResidualLaw v` (`v > 0`) as probability-measure
integrals, directly from `Proofs.sec_1_1_uniform_residual_moments`. -/
theorem uniformResidualLaw_moments (v : ℝ) (hv : 0 < v) :
    Integrable (fun w : ℝ => w) (uniformResidualLaw v) ∧
    Integrable (fun w : ℝ => w ^ 2) (uniformResidualLaw v) ∧
    Integrable (fun w : ℝ => |w| ^ 3) (uniformResidualLaw v) ∧
    (∫ w : ℝ, w ∂uniformResidualLaw v) = 0 ∧
    (∫ w : ℝ, w ^ 2 ∂uniformResidualLaw v) = v ∧
    (∫ w : ℝ, |w| ^ 3 ∂uniformResidualLaw v) = (3 * Real.sqrt 3 / 4) * v ^ ((3 : ℝ) / 2) := by
  set a : ℝ := Real.sqrt (3 * v)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hrew : uniformResidualLaw v = ENNReal.ofReal ((2 * a)⁻¹) • volume.restrict (Set.Icc (-a) a) := by
    unfold uniformResidualLaw uniformIntervalLaw
    congr 2
    ring
  have hInt_cont : ∀ g : ℝ → ℝ, Continuous g → Integrable g (uniformResidualLaw v) := fun g hg => by
    rw [hrew]
    exact (hg.integrableOn_Icc).smul_measure ENNReal.ofReal_ne_top
  have hEval : ∀ g : ℝ → ℝ, (∫ w : ℝ, g w ∂uniformResidualLaw v) =
      ∫ w in Set.Icc (-a) a, (2 * a)⁻¹ * g w := fun g => by
    rw [hrew, MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
        smul_eq_mul, ← MeasureTheory.integral_const_mul]
  have hm := Proofs.sec_1_1_uniform_residual_moments v hv
  refine ⟨hInt_cont _ continuous_id, hInt_cont _ (continuous_id.pow 2),
    hInt_cont _ (continuous_abs.pow 3), ?_, ?_, ?_⟩
  · rw [hEval]; exact hm.1
  · rw [hEval]; exact hm.2.1
  · rw [hEval]; exact hm.2.2

/-- If `√(3 v) ≤ r`, then `uniformResidualLaw v` assigns measure `0` to `{w | r < |w|}`, so any
tail integral over `{w | r < |w|}` vanishes identically. -/
theorem uniformResidualLaw_tail_zero (v r : ℝ) (_hv : 0 < v) (hr : Real.sqrt (3 * v) ≤ r)
    (g : ℝ → ℝ) :
    (∫ w in {w : ℝ | r < |w|}, g w ∂uniformResidualLaw v) = 0 := by
  set a : ℝ := Real.sqrt (3 * v)
  have hdisj : Disjoint (Set.Icc (-a) a) {w : ℝ | r < |w|} := by
    rw [Set.disjoint_left]
    intro w hw hgt
    have habs : |w| ≤ a := abs_le.mpr hw
    have : r < |w| := hgt
    linarith
  have hzero : (uniformResidualLaw v).restrict {w : ℝ | r < |w|} = 0 := by
    rw [Measure.restrict_eq_zero]
    unfold uniformResidualLaw uniformIntervalLaw
    simp only [Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (isOpen_lt continuous_const continuous_abs).measurableSet]
    have hinter : {w : ℝ | r < |w|} ∩ Set.Icc (-a) a = ∅ :=
      Set.disjoint_iff_inter_eq_empty.mp hdisj.symm
    rw [hinter, measure_empty, mul_zero]
  rw [hzero, MeasureTheory.integral_zero_measure]

/-- Superpolynomial decay: for any `c > 0`, `(N : ℝ) ^ c * Real.exp (-(Real.log N)^2 / 4) → 0`
as `L → ∞` (`N = L^3`). -/
theorem superpoly_log_exp_tendsto_zero (c : ℝ) :
    TendstoAtTopReal (fun L => ((torusSites L : ℝ)) ^ c *
      Real.exp (-((Real.log (torusSites L : ℝ)) ^ 2) / 4)) 0 := by
  intro ε hε
  -- For `log N ≥ max 1 (4 * (c + 2))`, `(log N)^2 / 4 ≥ (c + 2) * log N`, so
  -- `N^c * exp(-(log N)^2 / 4) ≤ N^c * N^{-(c+2)} = N^{-2} → 0`!
  have hpow : TendstoAtTopReal (fun L => ((torusSites L : ℝ)) ^ (-(2 : ℝ))) 0 := by
    intro δ hδ
    have hlim : Filter.Tendsto (fun x : ℝ => x ^ (-(2 : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have hcube : Filter.Tendsto (fun L : ℕ => ((torusSites L : ℝ))) Filter.atTop Filter.atTop := by
      simpa [torusSites, Function.comp_def, Nat.cast_pow] using
        (Filter.tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop
    rcases (Metric.tendsto_atTop.mp (hlim.comp hcube)) δ hδ with ⟨L₀, hL₀⟩
    exact ⟨L₀, fun L hL => by simpa [Real.dist_eq] using hL₀ L hL⟩
  rcases hpow ε hε with ⟨L₁, hL₁⟩
  obtain ⟨L₂, hL₂⟩ := exists_nat_gt (Real.exp (max 1 (4 * (max c 0 + 2))))
  refine ⟨max 2 (max L₁ L₂), fun L hL => ?_⟩
  have hL2 : 2 ≤ L := le_trans (le_max_left _ _) hL
  have hLL1 : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLL2 : L₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hNpos : (0 : ℝ) < (torusSites L : ℝ) := by
    have hLpos : 0 < L := by omega
    have : 0 < torusSites L := pow_pos hLpos 3
    exact_mod_cast this
  have hL_le_N : (L : ℝ) ≤ (torusSites L : ℝ) := by
    have hle : L ≤ torusSites L := by
      simp only [torusSites]
      exact Nat.le_self_pow (by norm_num : 3 ≠ 0) L
    exact_mod_cast hle
  have hlog_ge : max 1 (4 * (max c 0 + 2)) ≤ Real.log (torusSites L : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    have : (L₂ : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hLL2
    linarith
  have hlog_nn : 0 ≤ Real.log (torusSites L : ℝ) := le_trans (by norm_num) (le_trans (le_max_left _ _) hlog_ge)
  have hlog_big : 4 * (max c 0 + 2) ≤ Real.log (torusSites L : ℝ) :=
    le_trans (le_max_right _ _) hlog_ge
  have hexp_le : Real.exp (-((Real.log (torusSites L : ℝ)) ^ 2) / 4) ≤
      ((torusSites L : ℝ)) ^ (-(max c 0 + 2)) := by
    rw [Real.rpow_def_of_pos hNpos]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hprod_le : ((torusSites L : ℝ)) ^ c * Real.exp (-((Real.log (torusSites L : ℝ)) ^ 2) / 4) ≤
      ((torusSites L : ℝ)) ^ (-(2 : ℝ)) := by
    calc _ ≤ ((torusSites L : ℝ)) ^ c * ((torusSites L : ℝ)) ^ (-(max c 0 + 2)) :=
            mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hNpos.le _)
      _ = ((torusSites L : ℝ)) ^ (c - (max c 0 + 2)) := by
            rw [← Real.rpow_add hNpos]; ring_nf
      _ ≤ ((torusSites L : ℝ)) ^ (-(2 : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le
            · have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
              linarith
            · linarith [le_max_left c 0]
  have h1 := hL₁ L hLL1
  rw [sub_zero, abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at h1
  rw [sub_zero, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hNpos.le _) (Real.exp_pos _).le)]
  exact lt_of_le_of_lt hprod_le h1

set_option maxHeartbeats 600000 in
/-- **CONCRETE SINGLE-SITE REPLACEMENT BOUND (Section 6, Proof of Theorem 1.1)** —
Zero Section 6 steps assumed! Deduced directly from `Prop31Concrete.diag_resolvent_high_prob`,
`ResolventDerivs`, `MeasureProperties`, and `ReplacementTaylor`. -/
theorem concrete_single_site_step_bound (P31 : Prop31Concrete)
    (lam E b ε : ℝ) (f : ℝ → ℝ)
    (hlam0 : 0 < lam) (hlam : lam < P31.lam₀) (hE : E ∈ I3 P31.e₂) (hb : 0 < b)
    (hε0 : 0 < ε) (hε : ε < (1 : ℝ) / 120) (hf : IsNonnegCompactCont f) :
    ∃ (C_step : ℝ) (tailErr : ℕ → ℝ) (L₀ : ℕ),
      0 ≤ C_step ∧
      TendstoAtTopReal (fun L => (torusSites L : ℝ) * tailErr L) 0 ∧
      ∀ (L J_cut : ℕ) [NeZero L] (order : Fin (torusSites L) ≃ Torus3 L),
        L₀ ≤ L → HasValidComparisonScale L lam → IsResidualScale (torusSites L) lam J_cut →
        ∀ m : ℕ, m < torusSites L →
          |concreteSmoothedLaplace L (hybridReplacementLaw L lam J_cut order (m + 1)) E (P31.rho lam E) b f -
            concreteSmoothedLaplace L (hybridReplacementLaw L lam J_cut order m) E (P31.rho lam E) b f| ≤
            C_step * ((torusSites L : ℝ)) ^ (6 * ε) * (sigmaJ lam J_cut) ^ ((3 : ℝ) / 2) + tailErr L := by
  classical
  rcases P31.rho_bounds lam hlam0 hlam with ⟨c_lo, C_hi, hc_lo_pos, _, hrho_b⟩
  have hrho_pos : 0 < P31.rho lam E := lt_of_lt_of_le hc_lo_pos (hrho_b E hE).1
  set rhoE : ℝ := P31.rho lam E
  rcases exists_supp_Icc hf with ⟨R, hR, hsupp⟩
  rcases P31.diag_resolvent_high_prob lam E ε R hlam0 hlam hE hε0 hε hR with
    ⟨L₁, badProb, hbad_nn, hbad_lim, hbad_bound⟩
  -- Constants for `M_N ≤ C_M * N^(2ε)` and derivatives `B1, B2, B3`:
  set K : ℝ := (∫ u : ℝ, f u) / (Real.pi * b)
  have hK_nn : 0 ≤ K := div_nonneg (MeasureTheory.integral_nonneg hf.2.2) (by positivity)
  set C_M : ℝ := 2 * (1 + rhoE / b)
  have hCM_pos : 0 < C_M := by positivity
  set C1 : ℝ := K * C_M
  set C2 : ℝ := 2 * K * C_M ^ 2
  set C3 : ℝ := 6 * K * C_M ^ 3
  set C_tay : ℝ := (C1 ^ 3 + 3 * C1 * C2 + C3) / 6
  have hCtay_nn : 0 ≤ C_tay := by positivity
  set C_step : ℝ := C_tay * (3 * Real.sqrt 3 / 4 + 2)
  have hCstep_nn : 0 ≤ C_step := by positivity
  set C_tail_coef : ℝ := 2 * (2 + C1 * (2 + 2) + ((C1 ^ 2 + C2) / 2) * (16 + 16))
  have hCtail_nn : 0 ≤ C_tail_coef := by positivity
  -- Tail function `tailErr L`: Gaussian quadratic tail + `2 * badProb L` + `4 * exp(-(log N)^2 / 4)`.
  let tailErr : ℕ → ℝ := fun L =>
    C_tail_coef * ((torusSites L : ℝ)) ^ (4 * ε) *
      Real.exp (-((Real.log (torusSites L : ℝ)) ^ 2) / 4) +
    2 * badProb L +
    4 * Real.exp (-((Real.log (torusSites L : ℝ)) ^ 2) / 4)
  -- Show `N * tailErr L → 0`!
  have htail_lim : TendstoAtTopReal (fun L => (torusSites L : ℝ) * tailErr L) 0 := by
    have h1 := superpoly_log_exp_tendsto_zero (1 + 4 * ε)
    have h2 := superpoly_log_exp_tendsto_zero 1
    intro δ hδ
    have hδ3 : 0 < δ / 3 := by linarith
    rcases h1 (δ / (3 * (C_tail_coef + 1))) (by positivity) with ⟨La, hLa⟩
    rcases hbad_lim (δ / 6) (by linarith) with ⟨Lb, hLb⟩
    rcases h2 (δ / 12) (by linarith) with ⟨Lc, hLc⟩
    refine ⟨max 1 (max La (max Lb Lc)), fun L hL => ?_⟩
    have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
    have hNpos : (0 : ℝ) < (torusSites L : ℝ) := by
      simp only [torusSites]; exact_mod_cast pow_pos (by omega : 0 < L) 3
    have ha := hLa L (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL)
    have hb' := hLb L (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL)
    have hc := hLc L (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL)
    rw [sub_zero, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hNpos.le _) (Real.exp_pos _).le)] at ha hc
    rw [sub_zero, abs_of_nonneg (mul_nonneg hNpos.le (hbad_nn L))] at hb'
    have hterm1 : (torusSites L : ℝ) * (C_tail_coef * ((torusSites L : ℝ)) ^ (4 * ε) *
        Real.exp (-((Real.log (torusSites L : ℝ)) ^ 2) / 4)) < δ / 3 := by
      have hrp : (torusSites L : ℝ) * ((torusSites L : ℝ)) ^ (4 * ε) =
          ((torusSites L : ℝ)) ^ (1 + 4 * ε) := by
        rw [Real.rpow_add hNpos, Real.rpow_one]
      have heq : (torusSites L : ℝ) * (C_tail_coef * ((torusSites L : ℝ)) ^ (4 * ε) *
          Real.exp (-((Real.log (torusSites L : ℝ)) ^ 2) / 4)) =
          C_tail_coef * (((torusSites L : ℝ)) ^ (1 + 4 * ε) *
            Real.exp (-((Real.log (torusSites L : ℝ)) ^ 2) / 4)) := by
        rw [← hrp]; ring
      rw [heq]
      have hmul := mul_lt_mul_of_pos_left ha (by linarith : 0 < C_tail_coef + 1)
      have hcancel : (C_tail_coef + 1) * (δ / (3 * (C_tail_coef + 1))) = δ / 3 := by
        field_simp [show C_tail_coef + 1 ≠ 0 by positivity]
      have hnn : 0 ≤ ((torusSites L : ℝ)) ^ (1 + 4 * ε) *
          Real.exp (-((Real.log (torusSites L : ℝ)) ^ 2) / 4) := by positivity
      nlinarith
    have hterm3 : (torusSites L : ℝ) * (4 * Real.exp (-((Real.log (torusSites L : ℝ)) ^ 2) / 4)) < δ / 3 := by
      rw [Real.rpow_one] at hc
      linarith
    have hnn_all : 0 ≤ (torusSites L : ℝ) * tailErr L := by
      dsimp only [tailErr]
      have := hbad_nn L
      positivity
    rw [sub_zero, abs_of_nonneg hnn_all]
    dsimp only [tailErr]
    have hterm2 : (torusSites L : ℝ) * (2 * badProb L) < δ / 3 := by linarith only [hb']
    rw [mul_add, mul_add]
    linarith only [hterm1, hterm2, hterm3]
  -- Choose `L₀` large enough so all deterministic scale conditions hold:
  -- (a) `L ≥ max 3 L₁`, (b) `b / rhoE ≤ N^ε`, (c) `2 * (2 * N^(-7/20) * log N) * (C_M / 2 * N^(2ε)) ≤ 1/2`,
  -- (d) `2 ≤ Real.log N`, (e) `Real.sqrt (4 * N^(-7/10)) * Real.log N ≤ 1`.
  have hsmall_lim : Filter.Tendsto
      (fun L : ℕ => ((torusSites L : ℝ)) ^ (2 * ε - (7 : ℝ) / 20) * Real.log (torusSites L : ℝ))
      Filter.atTop (nhds 0) := by
    -- `log x ≤ x^(1/20)` for `x ≥ 1` (since `log(x^(1/20)) ≤ x^(1/20)` -> `log x ≤ 20 * x^(1/20)`),
    -- and `2ε - 7/20 + 1/20 = 2ε - 3/10 < 0`!
    have hexp_neg : 2 * ε - (3 : ℝ) / 10 < 0 := by linarith
    have hbase : Filter.Tendsto (fun L : ℕ => 20 * ((torusSites L : ℝ)) ^ (2 * ε - (3 : ℝ) / 10))
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun x : ℝ => x ^ (-((3 : ℝ) / 10 - 2 * ε))) Filter.atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      have hcube : Filter.Tendsto (fun L : ℕ => ((torusSites L : ℝ))) Filter.atTop Filter.atTop := by
        simpa [torusSites, Function.comp_def, Nat.cast_pow] using
          (Filter.tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop
      have hcomp := (h0.comp hcube).const_mul 20
      simpa [show -((3 : ℝ) / 10 - 2 * ε) = 2 * ε - (3 : ℝ) / 10 by ring] using hcomp
    refine squeeze_zero_norm' ?_ hbase
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hNge1 : (1 : ℝ) ≤ (torusSites L : ℝ) := by
      simp only [torusSites]; exact_mod_cast one_le_pow₀ hL
    have hNpos : (0 : ℝ) < (torusSites L : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log (torusSites L : ℝ) := Real.log_nonneg hNge1
    have hlog_le : Real.log (torusSites L : ℝ) ≤ 20 * ((torusSites L : ℝ)) ^ ((1 : ℝ) / 20) := by
      have h1 : Real.log (((torusSites L : ℝ)) ^ ((1 : ℝ) / 20)) ≤ ((torusSites L : ℝ)) ^ ((1 : ℝ) / 20) :=
        le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos _)) (by linarith)
      rw [Real.log_rpow hNpos] at h1
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hNpos.le _) hlog_nn)]
    calc ((torusSites L : ℝ)) ^ (2 * ε - (7 : ℝ) / 20) * Real.log (torusSites L : ℝ)
        ≤ ((torusSites L : ℝ)) ^ (2 * ε - (7 : ℝ) / 20) * (20 * ((torusSites L : ℝ)) ^ ((1 : ℝ) / 20)) :=
          mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hNpos.le _)
      _ = 20 * (((torusSites L : ℝ)) ^ (2 * ε - (7 : ℝ) / 20) * ((torusSites L : ℝ)) ^ ((1 : ℝ) / 20)) := by ring
      _ = 20 * ((torusSites L : ℝ)) ^ (2 * ε - (3 : ℝ) / 10) := by
          rw [← Real.rpow_add hNpos]; congr 2; ring
  rcases (Metric.tendsto_atTop.mp hsmall_lim) (min (1 / (4 * C_M)) (1 / 2)) (by positivity) with ⟨L₂, hL₂⟩
  have hNeps_top : Filter.Tendsto (fun L : ℕ => ((torusSites L : ℝ)) ^ ε) Filter.atTop Filter.atTop := by
    have hcube : Filter.Tendsto (fun L : ℕ => ((torusSites L : ℝ))) Filter.atTop Filter.atTop := by
      simpa [torusSites, Function.comp_def, Nat.cast_pow] using
        (Filter.tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop
    exact (tendsto_rpow_atTop hε0).comp hcube
  rcases Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp hNeps_top) (max (b / rhoE) 1)) with ⟨L₃, hL₃⟩
  obtain ⟨L₄, hL₄⟩ := exists_nat_gt (Real.exp 2)
  refine ⟨C_step, tailErr, max 3 (max L₁ (max L₂ (max L₃ L₄))), hCstep_nn, htail_lim, ?_⟩
  intro L J_cut _ order hL hscale hJ m hm
  have hL3 : 3 ≤ L := le_trans (le_max_left _ _) hL
  have hLL1 : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLL2 : L₂ ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  have hLL3 : L₃ ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL
  have hLL4 : L₄ ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL
  set N : ℝ := (torusSites L : ℝ)
  have hNge1 : 1 ≤ N := by
    simp only [N, torusSites]; exact_mod_cast one_le_pow₀ (by omega : 1 ≤ L)
  have hNpos : 0 < N := by linarith
  have hlog_ge2 : 2 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNpos]
    have hL_le_N : (L : ℝ) ≤ N := by
      have hle : L ≤ torusSites L := by
        simp only [torusSites]
        exact Nat.le_self_pow (by norm_num : 3 ≠ 0) L
      exact Nat.cast_le.mpr hle
    have : (L₄ : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hLL4
    linarith
  set v : ℝ := sigmaJ lam J_cut
  have hv_pos : 0 < v := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hJ.1
  have hv_le : v ≤ 4 * N ^ (-(7 : ℝ) / 10) := le_of_lt hJ.2
  set r : ℝ := Real.sqrt v * Real.log N
  have hr_pos : 0 < r := mul_pos (Real.sqrt_pos.mpr hv_pos) (by linarith)
  have hsqrt3v_le_r : Real.sqrt (3 * v) ≤ r := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    have hsq3 : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg v]
  have hsqrtv_le : Real.sqrt v ≤ 2 * N ^ (-(7 : ℝ) / 20) := by
    calc Real.sqrt v ≤ Real.sqrt (4 * N ^ (-(7 : ℝ) / 10)) := Real.sqrt_le_sqrt hv_le
      _ = Real.sqrt 4 * Real.sqrt (N ^ (-(7 : ℝ) / 10)) := Real.sqrt_mul (by norm_num) _
      _ = 2 * N ^ (-(7 : ℝ) / 20) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
              Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
          norm_num
  have hsmall_L := hL₂ L hLL2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hNpos.le _) (by linarith))] at hsmall_L
  have hr_le_1 : r ≤ 1 := by
    have h1 : N ^ (2 * ε - (7 : ℝ) / 20) * Real.log N < 1 / 2 := lt_of_lt_of_le hsmall_L (min_le_right _ _)
    have h2 : N ^ (-(7 : ℝ) / 20) ≤ N ^ (2 * ε - (7 : ℝ) / 20) :=
      Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
    calc r = Real.sqrt v * Real.log N := rfl
      _ ≤ (2 * N ^ (-(7 : ℝ) / 20)) * Real.log N := mul_le_mul_of_nonneg_right hsqrtv_le (by linarith)
      _ ≤ 2 * (N ^ (2 * ε - (7 : ℝ) / 20) * Real.log N) := by nlinarith
      _ ≤ 1 := by linarith
  set y : ℝ := N ^ (-(1 : ℝ) + ε)
  set η : ℝ := b / (N * rhoE)
  have hη_pos : 0 < η := by positivity
  have hNeps_ge : max (b / rhoE) 1 ≤ N ^ ε := hL₃ L hLL3
  have hNeps_ge1 : 1 ≤ N ^ ε := le_trans (le_max_right _ _) hNeps_ge
  have hηy : η ≤ y := by
    have hbr : b / rhoE ≤ N ^ ε := le_trans (le_max_left _ _) hNeps_ge
    have hy_eq : y = N⁻¹ * N ^ ε := by
      simp only [y]
      rw [Real.rpow_add hNpos, Real.rpow_neg_one]
    rw [hy_eq]
    have hη_eq : η = N⁻¹ * (b / rhoE) := by
      simp only [η]; field_simp [ne_of_gt hNpos, ne_of_gt hrho_pos]
    rw [hη_eq]
    exact mul_le_mul_of_nonneg_left hbr (by positivity)
  have hM_bound : 2 * ((1 + y / η) * N ^ ε) ≤ C_M * N ^ (2 * ε) := by
    have hyη : y / η = (rhoE / b) * N ^ ε := by
      simp only [y, η]
      rw [Real.rpow_add hNpos, Real.rpow_neg_one]
      field_simp [ne_of_gt hNpos, ne_of_gt hrho_pos, ne_of_gt hb]
    rw [hyη]
    have hsq : N ^ ε * N ^ ε = N ^ (2 * ε) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have h1 : 1 + (rhoE / b) * N ^ ε ≤ (1 + rhoE / b) * N ^ ε := by nlinarith
    calc 2 * ((1 + (rhoE / b) * N ^ ε) * N ^ ε)
        ≤ 2 * (((1 + rhoE / b) * N ^ ε) * N ^ ε) := by gcongr
      _ = C_M * (N ^ ε * N ^ ε) := by simp only [C_M]; ring
      _ = C_M * N ^ (2 * ε) := by rw [hsq]
  have hsmall_rank1 : 2 * r * ((1 + y / η) * N ^ ε) ≤ (1 : ℝ) / 2 := by
    have h1 : N ^ (2 * ε - (7 : ℝ) / 20) * Real.log N < 1 / (4 * C_M) :=
      lt_of_lt_of_le hsmall_L (min_le_left _ _)
    have h2 : (1 + y / η) * N ^ ε ≤ (C_M / 2) * N ^ (2 * ε) := by linarith
    have hr_bound : r ≤ 2 * N ^ (-(7 : ℝ) / 20) * Real.log N :=
      mul_le_mul_of_nonneg_right hsqrtv_le (by linarith)
    calc 2 * r * ((1 + y / η) * N ^ ε)
        ≤ 2 * (2 * N ^ (-(7 : ℝ) / 20) * Real.log N) * ((C_M / 2) * N ^ (2 * ε)) := by
          gcongr
      _ = 2 * C_M * (N ^ (2 * ε) * N ^ (-(7 : ℝ) / 20) * Real.log N) := by ring
      _ = 2 * C_M * (N ^ (2 * ε - (7 : ℝ) / 20) * Real.log N) := by
          rw [← Real.rpow_add hNpos, show 2 * ε + -(7 : ℝ) / 20 = 2 * ε - (7 : ℝ) / 20 by ring]
      _ ≤ 2 * C_M * (1 / (4 * C_M)) := mul_le_mul_of_nonneg_left (le_of_lt h1) (by positivity)
      _ = 1 / 2 := by field_simp [ne_of_gt hCM_pos]; ring
  -- Now split `hybridReplacementLaw ... m` and `hybridReplacementLaw ... (m+1)` at site `x = order ⟨m, hm⟩`!
  set x : Torus3 L := order ⟨m, hm⟩
  set law_m : ComparisonLaw L := .mixed (Finset.univ.filter fun z : Torus3 L => m ≤ (order.symm z).val)
  set law_m1 : ComparisonLaw L := .mixed (Finset.univ.filter fun z : Torus3 L => m + 1 ≤ (order.symm z).val)
  haveI : ∀ z : Torus3 L, IsProbabilityMeasure (siteLaw L law_m lam J_cut z) := fun z =>
    isProbabilityMeasure_siteLaw L law_m lam J_cut hlam0 z
  haveI : ∀ z : Torus3 L, IsProbabilityMeasure (siteLaw L law_m1 lam J_cut z) := fun z =>
    isProbabilityMeasure_siteLaw L law_m1 lam J_cut hlam0 z
  haveI : IsProbabilityMeasure (uniformResidualLaw v) := isProbabilityMeasure_uniformResidualLaw hv_pos
  haveI : IsProbabilityMeasure (gaussianResidualLaw v) := isProbabilityMeasure_gaussianResidualLaw v
  haveI : IsProbabilityMeasure (prefixLaw lam J_cut) := isProbabilityMeasure_prefixLaw lam J_cut
  have hrest_eq : (fun z : {z : Torus3 L // z ≠ x} => siteLaw L law_m1 lam J_cut z.1) =
      (fun z : {z : Torus3 L // z ≠ x} => siteLaw L law_m lam J_cut z.1) := by
    funext ⟨z, hz⟩
    have hval_ne : (order.symm z).val ≠ m := by
      intro heq
      apply hz
      have hidx : order.symm z = ⟨m, hm⟩ := Fin.ext heq
      calc z = order (order.symm z) := (order.apply_symm_apply z).symm
        _ = x := by rw [hidx]
    have hiff : (m + 1 ≤ (order.symm z).val) ↔ (m ≤ (order.symm z).val) := by omega
    simp only [law_m1, law_m, siteLaw, Finset.mem_filter, Finset.mem_univ, true_and, hiff]
  have hx_m : siteLaw L law_m lam J_cut x = convolveMeasure (prefixLaw lam J_cut) (gaussianResidualLaw v) := by
    have hx_val : (order.symm x).val = m := by simp [x]
    simp [law_m, siteLaw, hx_val, v]
  have hx_m1 : siteLaw L law_m1 lam J_cut x = convolveMeasure (prefixLaw lam J_cut) (uniformResidualLaw v) := by
    have hx_val : (order.symm x).val = m := by simp [x]
    have hnot : ¬ (m + 1 ≤ (order.symm x).val) := by omega
    simp only [law_m1, siteLaw, Finset.mem_filter, Finset.mem_univ, true_and, hnot, ↓reduceIte]
    exact uniformSiteLaw_eq_prefix_conv_residual lam hlam0 J_cut
  let Φ : (Torus3 L → ℝ) → ℝ := fun V => Real.exp (-(smoothedFunctional L E rhoE b f V))
  have hΦ_meas : Measurable Φ :=
    Real.continuous_exp.measurable.comp
      ((measurable_sum_unfolded_cont L E rhoE hrho_pos (poissonConvolve b f)
        (continuous_poissonConvolve b hb f hf) (poissonConvolve_nonneg b hb f hf)).neg)
  have hΦ_bound : ∀ V, |Φ V| ≤ 1 := fun V => by
    dsimp only [Φ]
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (smoothedFunctional_nonneg L E rhoE b hb f hf V))
  set μ_rest : Measure ({z : Torus3 L // z ≠ x} → ℝ) :=
    Measure.pi fun z : {z : Torus3 L // z ≠ x} => siteLaw L law_m lam J_cut z.1
  haveI : IsProbabilityMeasure μ_rest := inferInstance
  -- Rewrite both smoothed Laplace functionals via `integral_pi_split_site` and `integral_convolveMeasure_prefixLaw`!
  have hLap_m : concreteSmoothedLaplace L (hybridReplacementLaw L lam J_cut order m) E rhoE b f =
      ∫ W, ((2 ^ J_cut : ℝ))⁻¹ * ∑ k ∈ Finset.range (2 ^ J_cut),
        ∫ w : ℝ, Φ (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w))
          ∂(gaussianResidualLaw v) ∂μ_rest := by
    change (∫ V, Φ V ∂(Measure.pi (siteLaw L law_m lam J_cut))) = _
    rw [integral_pi_split_site (siteLaw L law_m lam J_cut) x Φ hΦ_meas 1 hΦ_bound]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    rw [hx_m]
    exact integral_convolveMeasure_prefixLaw lam J_cut (gaussianResidualLaw v)
      (fun t => Φ (Function.update ((siteSplitEquiv x).symm (0, W)) x t))
      (hΦ_meas.comp (Measurable.of_eval fun z => by
        by_cases hz : z = x
        · subst hz; simp only [Function.update_self]; exact measurable_id
        · simp only [Function.update_of_ne hz]; exact measurable_const))
      1 (fun t => hΦ_bound _)
  have hLap_m1 : concreteSmoothedLaplace L (hybridReplacementLaw L lam J_cut order (m + 1)) E rhoE b f =
      ∫ W, ((2 ^ J_cut : ℝ))⁻¹ * ∑ k ∈ Finset.range (2 ^ J_cut),
        ∫ w : ℝ, Φ (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w))
          ∂(uniformResidualLaw v) ∂μ_rest := by
    change (∫ V, Φ V ∂(Measure.pi (siteLaw L law_m1 lam J_cut))) = _
    rw [integral_pi_split_site (siteLaw L law_m1 lam J_cut) x Φ hΦ_meas 1 hΦ_bound, hrest_eq]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    rw [hx_m1]
    exact integral_convolveMeasure_prefixLaw lam J_cut (uniformResidualLaw v)
      (fun t => Φ (Function.update ((siteSplitEquiv x).symm (0, W)) x t))
      (hΦ_meas.comp (Measurable.of_eval fun z => by
        by_cases hz : z = x
        · subst hz; simp only [Function.update_self]; exact measurable_id
        · simp only [Function.update_of_ne hz]; exact measurable_const))
      1 (fun t => hΦ_bound _)
  -- Define the `M_0`-measurable event `Good W k`:
  let Good : ({z : Torus3 L // z ≠ x} → ℝ) → ℕ → Prop := fun W k =>
    ∃ w₀ : ℝ, |w₀| ≤ r ∧ ∀ u ∈ Set.Icc (-R) R,
      ‖fullResolvent L (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w₀))
        ((E : ℂ) + ((u / (N * rhoE) : ℝ) : ℂ) + (y : ℂ) * Complex.I) x x‖ ≤ N ^ ε
  -- Bound the inner difference for EVERY `(W, k)` depending on `Good W k`!
  let mainBound : ℝ :=
    C_step * N ^ (6 * ε) * v ^ ((3 : ℝ) / 2) +
    C_tail_coef * N ^ (4 * ε) * Real.exp (-((Real.log N) ^ 2) / 4)
  have hgood_diff : ∀ W k, Good W k →
      |(∫ w : ℝ, Φ (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w))
          ∂(uniformResidualLaw v)) -
       (∫ w : ℝ, Φ (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w))
          ∂(gaussianResidualLaw v))| ≤ mainBound := by
    intro W k hGood
    set V₀ := (siteSplitEquiv x).symm (0, W)
    set u₀ := prefixMidpoint lam J_cut k
    have hres_unif := uniform_rankOne_resolvent_bound L V₀ x u₀ E rhoE b y R r (N ^ ε)
      hrho_pos hb hr_pos (Real.rpow_nonneg hNpos.le _) hηy hsmall_rank1 hGood
    have hres_CM : ∀ w : ℝ, |w| ≤ r → ∀ u ∈ Set.Icc (-R) R,
        ‖fullResolvent L (Function.update V₀ x (u₀ + w))
          ((E : ℂ) + ((u : ℂ) + (b : ℂ) * Complex.I) / ((((torusSites L : ℝ) * rhoE : ℝ) : ℂ))) x x‖ ≤
          C_M * N ^ (2 * ε) := fun w hw u hu => le_trans (hres_unif w hw u hu) hM_bound
    have hM_nn : 0 ≤ C_M * N ^ (2 * ε) := by positivity
    rcases smoothedExp_taylor_bound L V₀ x u₀ E rhoE b R r (C_M * N ^ (2 * ε))
        hrho_pos hb hr_pos hM_nn f hf hsupp hres_CM with ⟨a0, a1, a2, ha0, ha1, ha2, hTaylor⟩
    have hmU := uniformResidualLaw_moments v hv_pos
    have hmG := gaussianResidualLaw_moments v hv_pos
    set φ : ℝ → ℝ := fun w => Φ (Function.update V₀ x (u₀ + w))
    have hφ_meas : Measurable φ :=
      hΦ_meas.comp (Measurable.of_eval fun z => by
        by_cases hz : z = x
        · subst hz; simp only [Function.update_self]; exact measurable_const.add measurable_id
        · simp only [Function.update_of_ne hz]; exact measurable_const)
    have hIntU : Integrable φ (uniformResidualLaw v) :=
      Integrable.of_bound hφ_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun w => by
        simpa [Real.norm_eq_abs] using hΦ_bound _)
    have hIntG : Integrable φ (gaussianResidualLaw v) :=
      Integrable.of_bound hφ_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun w => by
        simpa [Real.norm_eq_abs] using hΦ_bound _)
    set M := C_M * N ^ (2 * ε)
    set B1 := K * M
    set B2 := 2 * K * M ^ 2
    set B3 := 6 * K * M ^ 3
    have hB_nn : 0 ≤ (B1 ^ 3 + 3 * B1 * B2 + B3) / 6 := by positivity
    have htay := Proofs.sec_6_taylor_two_moment_matching_measure
      (uniformResidualLaw v) (gaussianResidualLaw v) φ a0 a1 a2 r ((B1 ^ 3 + 3 * B1 * B2 + B3) / 6)
      hB_nn hIntU hIntG hmU.1 hmG.1 hmU.2.1 hmG.2.1 hmU.2.2.1 hmG.2.2.1
      (by rw [hmU.2.2.2.1, hmG.2.2.2.1]) (by rw [hmU.2.2.2.2.1, hmG.2.2.2.2.1])
      (fun w => hΦ_bound _) hTaylor
    rw [uniformResidualLaw_tail_zero v r hv_pos hsqrt3v_le_r, add_zero] at htay
    -- Bound the cubic moment term by `C_step * N^(6ε) * v^(3/2)`:
    have hN2e_ge1 : 1 ≤ N ^ (2 * ε) := Real.one_le_rpow hNge1 (by linarith)
    have hB_le : (B1 ^ 3 + 3 * B1 * B2 + B3) / 6 ≤ C_tay * N ^ (6 * ε) := by
      have hpow2 : (N ^ (2 * ε)) ^ 2 = N ^ (4 * ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
      have hpow3 : (N ^ (2 * ε)) ^ 3 = N ^ (6 * ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
      have heq : (B1 ^ 3 + 3 * B1 * B2 + B3) / 6 = C_tay * (N ^ (2 * ε)) ^ 3 := by
        simp only [C_tay, C1, C2, C3, B1, B2, B3, M]; ring
      rw [heq, hpow3]
    have hmom_sum : (∫ w, |w| ^ 3 ∂uniformResidualLaw v) + (∫ w, |w| ^ 3 ∂gaussianResidualLaw v) ≤
        (3 * Real.sqrt 3 / 4 + 2) * v ^ ((3 : ℝ) / 2) := by
      linarith [hmU.2.2.2.2.2, hmG.2.2.2.2.2]
    have hterm_mom : ((B1 ^ 3 + 3 * B1 * B2 + B3) / 6) *
        ((∫ w, |w| ^ 3 ∂uniformResidualLaw v) + (∫ w, |w| ^ 3 ∂gaussianResidualLaw v)) ≤
        C_step * N ^ (6 * ε) * v ^ ((3 : ℝ) / 2) := by
      have h1 := mul_le_mul hB_le hmom_sum
        (add_nonneg (MeasureTheory.integral_nonneg fun _ => by positivity)
          (MeasureTheory.integral_nonneg fun _ => by positivity))
        (by positivity)
      calc _ ≤ (C_tay * N ^ (6 * ε)) * ((3 * Real.sqrt 3 / 4 + 2) * v ^ ((3 : ℝ) / 2)) := h1
        _ = C_step * N ^ (6 * ε) * v ^ ((3 : ℝ) / 2) := by simp only [C_step]; ring
    -- Bound the Gaussian quadratic tail using `gaussianResidualLaw_quad_tail_bound`!
    have hgt := gaussianResidualLaw_quad_tail_bound v r a0 a1 a2 hv_pos hr_pos
    have hrv_eq : -(r ^ 2) / (4 * v) = -((Real.log N) ^ 2) / 4 := by
      simp only [r]
      rw [mul_pow, Real.sq_sqrt hv_pos.le]
      field_simp [ne_of_gt hv_pos]
    rw [hrv_eq] at hgt
    have hv_le_4 : v ≤ 4 := by
      have h710 : N ^ (-(7 : ℝ) / 10) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNge1 (by norm_num)
      linarith only [hv_le, h710]
    have h2v_r : 2 * v / r ≤ 2 := by
      have hr_eq : r = Real.sqrt v * Real.log N := rfl
      rw [hr_eq, div_le_iff₀ (mul_pos (Real.sqrt_pos.mpr hv_pos) (by linarith only [hlog_ge2]))]
      have hsq : Real.sqrt v ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith only [hv_le_4]
      have hv_eq : v = Real.sqrt v * Real.sqrt v := (Real.mul_self_sqrt hv_pos.le).symm
      nlinarith only [Real.sqrt_nonneg v, hsq, hv_eq, hlog_ge2]
    have ha1_le : |a1| ≤ C1 * N ^ (4 * ε) := by
      have hle : N ^ (2 * ε) ≤ N ^ (4 * ε) := Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith only [hε0])
      calc |a1| ≤ B1 := ha1
        _ = C1 * N ^ (2 * ε) := by simp only [B1, C1, M]; ring
        _ ≤ C1 * N ^ (4 * ε) := mul_le_mul_of_nonneg_left hle (by positivity)
    have ha2_le : |a2| ≤ ((C1 ^ 2 + C2) / 2) * N ^ (4 * ε) := by
      have hpow2 : (N ^ (2 * ε)) ^ 2 = N ^ (4 * ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
      have heq : (B1 ^ 2 + B2) / 2 = ((C1 ^ 2 + C2) / 2) * (N ^ (2 * ε)) ^ 2 := by
        simp only [B1, B2, C1, C2, M]; ring
      calc |a2| ≤ (B1 ^ 2 + B2) / 2 := ha2
        _ = ((C1 ^ 2 + C2) / 2) * N ^ (4 * ε) := by rw [heq, hpow2]
    have hN4e_ge1 : 1 ≤ N ^ (4 * ε) := Real.one_le_rpow hNge1 (by linarith only [hε0])
    have hpref_le : 2 * (1 + |a0| + |a1| * (r + 2 * v / r) + |a2| * (r ^ 2 + 4 * v)) ≤
        C_tail_coef * N ^ (4 * ε) := by
      have hr2_le : r ^ 2 ≤ 16 := by nlinarith only [hr_pos, hr_le_1]
      have h1a0 : 1 + |a0| ≤ 2 * N ^ (4 * ε) := by linarith only [ha0, hN4e_ge1]
      have h1a1 : |a1| * (r + 2 * v / r) ≤ C1 * (2 + 2) * N ^ (4 * ε) := by
        have hsum : r + 2 * v / r ≤ 2 + 2 := by linarith only [hr_le_1, h2v_r]
        have hmul := mul_le_mul ha1_le hsum (by positivity) (by positivity)
        calc |a1| * (r + 2 * v / r) ≤ (C1 * N ^ (4 * ε)) * (2 + 2) := hmul
          _ = C1 * (2 + 2) * N ^ (4 * ε) := by ring
      have h1a2 : |a2| * (r ^ 2 + 4 * v) ≤ ((C1 ^ 2 + C2) / 2) * (16 + 16) * N ^ (4 * ε) := by
        have hsum : r ^ 2 + 4 * v ≤ 16 + 16 := by linarith only [hr2_le, hv_le_4]
        have hmul := mul_le_mul ha2_le hsum (by positivity) (by positivity)
        calc |a2| * (r ^ 2 + 4 * v) ≤ (((C1 ^ 2 + C2) / 2) * N ^ (4 * ε)) * (16 + 16) := hmul
          _ = ((C1 ^ 2 + C2) / 2) * (16 + 16) * N ^ (4 * ε) := by ring
      have hCtc : C_tail_coef = 2 * (2 + C1 * (2 + 2) + ((C1 ^ 2 + C2) / 2) * (16 + 16)) := rfl
      have hsum_le : 2 * (1 + |a0| + |a1| * (r + 2 * v / r) + |a2| * (r ^ 2 + 4 * v)) ≤
          2 * (2 * N ^ (4 * ε) + C1 * (2 + 2) * N ^ (4 * ε) + ((C1 ^ 2 + C2) / 2) * (16 + 16) * N ^ (4 * ε)) := by
        linarith only [h1a0, h1a1, h1a2]
      calc 2 * (1 + |a0| + |a1| * (r + 2 * v / r) + |a2| * (r ^ 2 + 4 * v))
          ≤ 2 * (2 * N ^ (4 * ε) + C1 * (2 + 2) * N ^ (4 * ε) + ((C1 ^ 2 + C2) / 2) * (16 + 16) * N ^ (4 * ε)) := hsum_le
        _ = C_tail_coef * N ^ (4 * ε) := by rw [hCtc]; ring
    have hterm_tail :
        (∫ w in {w : ℝ | r < |w|}, (1 + |a0| + |a1| * |w| + |a2| * w ^ 2) ∂gaussianResidualLaw v) ≤
        C_tail_coef * N ^ (4 * ε) * Real.exp (-((Real.log N) ^ 2) / 4) :=
      le_trans hgt (mul_le_mul_of_nonneg_right hpref_le (Real.exp_pos _).le)
    exact le_trans htay (by linarith)
  -- Bound the bad-event measure: for every `(W, k)` with `¬ Good W k`, EVERY `w` is either in
  -- `{|w| > r}` or in the `Prop31Concrete` bad-resolvent set!
  let BadResSet : Set (Torus3 L → ℝ) :=
    {V : Torus3 L → ℝ | ∃ u ∈ Set.Icc (-R) R,
      N ^ ε < ‖fullResolvent L V ((E : ℂ) + ((u / (N * rhoE) : ℝ) : ℂ) + (y : ℂ) * Complex.I) x x‖}
  have hbad_meas_le :
      (∫⁻ W, ENNReal.ofReal (((2 ^ J_cut : ℝ))⁻¹) *
        ∑ k ∈ Finset.range (2 ^ J_cut),
          (if Good W k then (0 : ℝ≥0∞) else 1) ∂μ_rest) ≤
      ENNReal.ofReal (badProb L + 2 * Real.exp (-((Real.log N) ^ 2) / 4)) := by
    have hpt_bad : ∀ W k,
        (if Good W k then (0 : ℝ≥0∞) else 1) ≤
        ∫⁻ w : ℝ, (if r < |w| then (1 : ℝ≥0∞) else 0) +
          BadResSet.indicator (fun _ => (1 : ℝ≥0∞))
            (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w))
          ∂(gaussianResidualLaw v) := by
      intro W k
      by_cases hG : Good W k
      · simp [hG]
      · simp only [hG, ↓reduceIte]
        have hge1 : ∀ w : ℝ, (1 : ℝ≥0∞) ≤
            (if r < |w| then (1 : ℝ≥0∞) else 0) +
            BadResSet.indicator (fun _ => (1 : ℝ≥0∞))
              (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w)) := by
          intro w
          by_cases hwr : r < |w|
          · simp [hwr]
          · push Not at hwr
            have hmem : Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w) ∈ BadResSet := by
              dsimp only [Good] at hG
              push Not at hG
              exact hG w hwr
            simp [Set.indicator_of_mem hmem]
        calc (1 : ℝ≥0∞) = ∫⁻ _w : ℝ, (1 : ℝ≥0∞) ∂(gaussianResidualLaw v) := by simp
          _ ≤ _ := MeasureTheory.lintegral_mono hge1
    -- Split the sum into the `r < |w|` Gaussian tail + the `BadResSet` integral against `μ_m`!
    have hgauss_tail_prob :
        (∫⁻ w : ℝ, (if r < |w| then (1 : ℝ≥0∞) else 0) ∂(gaussianResidualLaw v)) ≤
        ENNReal.ofReal (2 * Real.exp (-((Real.log N) ^ 2) / 4)) := by
      have hS : MeasurableSet {w : ℝ | r < |w|} :=
        (isOpen_lt continuous_const continuous_abs).measurableSet
      have hrew : (fun w : ℝ => if r < |w| then (1 : ℝ≥0∞) else 0) =
          ({w : ℝ | r < |w|}).indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext w
        by_cases h : r < |w|
        · simp [Set.indicator_of_mem (show w ∈ {w : ℝ | r < |w|} from h), h]
        · simp [Set.indicator_of_notMem (show w ∉ {w : ℝ | r < |w|} from h), h]
      rw [hrew, MeasureTheory.lintegral_indicator hS, MeasureTheory.lintegral_const,
          Measure.restrict_apply_univ, one_mul]
      have hgt0 := gaussianResidualLaw_quad_tail_bound v r 0 0 0 hv_pos hr_pos
      have hrv_eq : -(r ^ 2) / (4 * v) = -((Real.log N) ^ 2) / 4 := by
        simp only [r]; rw [mul_pow, Real.sq_sqrt hv_pos.le]; field_simp [ne_of_gt hv_pos]
      rw [hrv_eq] at hgt0
      simp only [abs_zero, zero_mul, add_zero, mul_one] at hgt0
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.measureReal_def] at hgt0
      have hfin : gaussianResidualLaw v {w : ℝ | r < |w|} ≠ ⊤ := measure_ne_top _ _
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal hgt0
    -- Assemble the `BadResSet` indicator integral into `comparisonProductLaw L law_m lam J_cut BadResSet`!
    -- Wait: `BadResSet` is open in `Torus3 L → ℝ` (union over `u ∈ [-R, R]` of open sets `{V | N^ε < ‖R_{xx}(V)‖}`),
    -- hence measurable!
    have hBad_open : IsOpen BadResSet := by
      have hEq : BadResSet = ⋃ u ∈ Set.Icc (-R) R,
          {V : Torus3 L → ℝ | N ^ ε < ‖fullResolvent L V
            ((E : ℂ) + ((u / (N * rhoE) : ℝ) : ℂ) + (y : ℂ) * Complex.I) x x‖} := by
        ext V; simp [BadResSet]
      rw [hEq]
      refine isOpen_biUnion fun u _ => ?_
      -- `fullResolvent L V z x x` equals `minorResolvent L V Finset.univ z ⟨x, mem_univ⟩ ⟨x, mem_univ⟩`,
      -- which is continuous in `V`!
      have hy_pos : 0 < y := Real.rpow_pos_of_pos hNpos _
      have hz_im : 0 < ((E : ℂ) + ((u / (N * rhoE) : ℝ) : ℂ) + (y : ℂ) * Complex.I).im := by
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
          Complex.ofReal_re, Complex.I_re, mul_zero, mul_one, zero_add, add_zero]
        exact hy_pos
      have hcont : Continuous (fun V : Torus3 L → ℝ =>
          ‖fullResolvent L V ((E : ℂ) + ((u / (N * rhoE) : ℝ) : ℂ) + (y : ℂ) * Complex.I) x x‖) := by
        let e : {a : Torus3 L // a ∈ (Finset.univ : Finset (Torus3 L))} ≃ Torus3 L :=
          Equiv.subtypeUnivEquiv (fun a => Finset.mem_univ a)
        have heq_res : ∀ V : Torus3 L → ℝ,
            fullResolvent L V ((E : ℂ) + ((u / (N * rhoE) : ℝ) : ℂ) + (y : ℂ) * Complex.I) x x =
            minorResolvent L V Finset.univ
              ((E : ℂ) + ((u / (N * rhoE) : ℝ) : ℂ) + (y : ℂ) * Complex.I)
              ⟨x, Finset.mem_univ x⟩ ⟨x, Finset.mem_univ x⟩ := by
          intro V
          unfold fullResolvent minorResolvent complexMinor principalMinorMatrix
          set z : ℂ := (E : ℂ) + ((u / (N * rhoE) : ℝ) : ℂ) + (y : ℂ) * Complex.I
          have hmat : ((andersonMatrix L V).submatrix Subtype.val Subtype.val).map Complex.ofReal -
              z • (1 : Matrix {a : Torus3 L // a ∈ Finset.univ} {a : Torus3 L // a ∈ Finset.univ} ℂ) =
              Matrix.reindex e.symm e.symm ((andersonMatrix L V).map Complex.ofReal - z • 1) := by
            ext ⟨a, ha⟩ ⟨b, hb⟩
            simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply, e]
          rw [hmat, Matrix.inv_reindex]
          simp [Matrix.reindex_apply, Matrix.submatrix_apply, e]
        simp_rw [heq_res]
        exact (continuous_minorResolvent_entry L Finset.univ _ hz_im ⟨x, Finset.mem_univ x⟩
          ⟨x, Finset.mem_univ x⟩).norm
      exact isOpen_lt continuous_const hcont
    have hBad_meas : MeasurableSet BadResSet := hBad_open.measurableSet
    have hbad_pi_eq :
        (∫⁻ W, ENNReal.ofReal (((2 ^ J_cut : ℝ))⁻¹) *
          ∑ k ∈ Finset.range (2 ^ J_cut),
            ∫⁻ w : ℝ, BadResSet.indicator (fun _ => (1 : ℝ≥0∞))
              (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w))
              ∂(gaussianResidualLaw v) ∂μ_rest) =
        comparisonProductLaw L law_m lam J_cut BadResSet := by
      have h1 : comparisonProductLaw L law_m lam J_cut BadResSet =
          ∫⁻ V, BadResSet.indicator (fun _ => (1 : ℝ≥0∞)) V ∂(Measure.pi (siteLaw L law_m lam J_cut)) := by
        rw [MeasureTheory.lintegral_indicator hBad_meas, MeasureTheory.lintegral_const,
            Measure.restrict_apply_univ, one_mul]; rfl
      rw [h1, lintegral_pi_split_site (siteLaw L law_m lam J_cut) x _
            (measurable_const.indicator hBad_meas).aemeasurable]
      refine MeasureTheory.lintegral_congr fun W => ?_
      rw [hx_m]
      unfold convolveMeasure
      have hg_meas : Measurable (fun t : ℝ => BadResSet.indicator (fun _ => (1 : ℝ≥0∞))
          (Function.update ((siteSplitEquiv x).symm (0, W)) x t)) :=
        (measurable_const.indicator hBad_meas).comp (Measurable.of_eval fun z => by
          by_cases hz : z = x
          · subst hz; simp only [Function.update_self]; exact measurable_id
          · simp only [Function.update_of_ne hz]; exact measurable_const)
      have hadd : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := measurable_fst.add measurable_snd
      have hcomp_m : Measurable (fun p : ℝ × ℝ => BadResSet.indicator (fun _ => (1 : ℝ≥0∞))
          (Function.update ((siteSplitEquiv x).symm (0, W)) x (p.1 + p.2))) := hg_meas.comp hadd
      rw [MeasureTheory.lintegral_map hg_meas hadd,
          MeasureTheory.lintegral_prod _ hcomp_m.aemeasurable]
      unfold prefixLaw
      rw [MeasureTheory.lintegral_smul_measure, smul_eq_mul]
      congr 1
      rw [MeasureTheory.lintegral_finsetSum_measure]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MeasureTheory.lintegral_dirac' _ (hcomp_m.lintegral_prod_right')]
    have hbad_p31 : comparisonProductLaw L law_m lam J_cut BadResSet ≤ ENNReal.ofReal (badProb L) :=
      hbad_bound L J_cut law_m x hLL1 hscale hJ trivial
    calc (∫⁻ W, ENNReal.ofReal (((2 ^ J_cut : ℝ))⁻¹) *
            ∑ k ∈ Finset.range (2 ^ J_cut), (if Good W k then (0 : ℝ≥0∞) else 1) ∂μ_rest)
        ≤ ∫⁻ W, ENNReal.ofReal (((2 ^ J_cut : ℝ))⁻¹) *
            ∑ k ∈ Finset.range (2 ^ J_cut),
              (∫⁻ w : ℝ, (if r < |w| then (1 : ℝ≥0∞) else 0) +
                BadResSet.indicator (fun _ => (1 : ℝ≥0∞))
                  (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w))
                ∂(gaussianResidualLaw v)) ∂μ_rest := by
          refine MeasureTheory.lintegral_mono fun W => ?_
          gcongr with k hk
          exact hpt_bad W k
      _ ≤ ∫⁻ W, (ENNReal.ofReal (2 * Real.exp (-((Real.log N) ^ 2) / 4)) +
            ENNReal.ofReal (((2 ^ J_cut : ℝ))⁻¹) *
              ∑ k ∈ Finset.range (2 ^ J_cut),
                ∫⁻ w : ℝ, BadResSet.indicator (fun _ => (1 : ℝ≥0∞))
                  (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w))
                  ∂(gaussianResidualLaw v)) ∂μ_rest := by
          refine MeasureTheory.lintegral_mono fun W => ?_
          have hsplit : ∀ k ∈ Finset.range (2 ^ J_cut),
              (∫⁻ w : ℝ, (if r < |w| then (1 : ℝ≥0∞) else 0) +
                BadResSet.indicator (fun _ => (1 : ℝ≥0∞))
                  (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w))
                ∂(gaussianResidualLaw v)) ≤
              ENNReal.ofReal (2 * Real.exp (-((Real.log N) ^ 2) / 4)) +
              ∫⁻ w : ℝ, BadResSet.indicator (fun _ => (1 : ℝ≥0∞))
                (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w))
                ∂(gaussianResidualLaw v) := by
            intro k _
            have hm1 : Measurable (fun w : ℝ => if r < |w| then (1 : ℝ≥0∞) else 0) :=
              Measurable.ite (isOpen_lt continuous_const continuous_abs).measurableSet measurable_const measurable_const
            rw [MeasureTheory.lintegral_add_left hm1]
            gcongr
          calc ENNReal.ofReal (((2 ^ J_cut : ℝ))⁻¹) * ∑ k ∈ Finset.range (2 ^ J_cut), _
              ≤ ENNReal.ofReal (((2 ^ J_cut : ℝ))⁻¹) *
                  ∑ k ∈ Finset.range (2 ^ J_cut),
                    (ENNReal.ofReal (2 * Real.exp (-((Real.log N) ^ 2) / 4)) +
                     ∫⁻ w : ℝ, BadResSet.indicator (fun _ => (1 : ℝ≥0∞))
                       (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w))
                       ∂(gaussianResidualLaw v)) := by
                gcongr with k hk
                exact hsplit k hk
            _ = ENNReal.ofReal (((2 ^ J_cut : ℝ))⁻¹) *
                  ((2 ^ J_cut : ℕ) • ENNReal.ofReal (2 * Real.exp (-((Real.log N) ^ 2) / 4)) +
                   ∑ k ∈ Finset.range (2 ^ J_cut),
                     ∫⁻ w : ℝ, BadResSet.indicator (fun _ => (1 : ℝ≥0∞))
                       (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w))
                       ∂(gaussianResidualLaw v)) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
            _ = ENNReal.ofReal (2 * Real.exp (-((Real.log N) ^ 2) / 4)) +
                  ENNReal.ofReal (((2 ^ J_cut : ℝ))⁻¹) *
                    ∑ k ∈ Finset.range (2 ^ J_cut),
                      ∫⁻ w : ℝ, BadResSet.indicator (fun _ => (1 : ℝ≥0∞))
                        (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w))
                        ∂(gaussianResidualLaw v) := by
                rw [mul_add, nsmul_eq_mul, ← mul_assoc]
                have hcancel : ENNReal.ofReal (((2 ^ J_cut : ℝ))⁻¹) * (2 ^ J_cut : ℕ) = 1 := by
                  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
                  rw [Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
                rw [hcancel, one_mul]
      _ = ENNReal.ofReal (2 * Real.exp (-((Real.log N) ^ 2) / 4)) +
            comparisonProductLaw L law_m lam J_cut BadResSet := by
          rw [MeasureTheory.lintegral_add_left measurable_const, MeasureTheory.lintegral_const,
              MeasureTheory.measure_univ, mul_one, hbad_pi_eq]
      _ ≤ ENNReal.ofReal (2 * Real.exp (-((Real.log N) ^ 2) / 4)) + ENNReal.ofReal (badProb L) := by
          gcongr
      _ = ENNReal.ofReal (badProb L + 2 * Real.exp (-((Real.log N) ^ 2) / 4)) := by
          rw [← ENNReal.ofReal_add (by positivity) (hbad_nn L), add_comm]
  -- Now combine `hLap_m1`, `hLap_m`, `hgood_diff`, and `hbad_meas_le`!
  rw [hLap_m1, hLap_m]
  have hInt_m1 : Integrable (fun W => ((2 ^ J_cut : ℝ))⁻¹ * ∑ k ∈ Finset.range (2 ^ J_cut),
      ∫ w : ℝ, Φ (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w))
        ∂(uniformResidualLaw v)) μ_rest := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun W => ?_)
    · refine ((Finset.measurable_sum _ fun k _ => ?_).const_mul _).aestronglyMeasurable
      have hm_joint : Measurable (fun p : ({z : Torus3 L // z ≠ x} → ℝ) × ℝ =>
          Φ (Function.update ((siteSplitEquiv x).symm (0, p.1)) x (prefixMidpoint lam J_cut k + p.2))) :=
        hΦ_meas.comp (Measurable.of_eval fun z => by
          by_cases hz : z = x
          · subst hz
            simp only [Function.update_self]
            exact measurable_const.add measurable_snd
          · have hrew : (fun p : ({z : Torus3 L // z ≠ x} → ℝ) × ℝ =>
                Function.update ((siteSplitEquiv x).symm (0, p.1)) x (prefixMidpoint lam J_cut k + p.2) z) =
                fun p => p.1 ⟨z, hz⟩ := by
              funext p
              simp [Function.update_of_ne hz, siteSplitEquiv, hz]
            rw [hrew]
            exact (measurable_pi_apply (⟨z, hz⟩ : {a : Torus3 L // a ≠ x})).comp measurable_fst)
      exact hm_joint.stronglyMeasurable.integral_prod_right.measurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      calc ((2 ^ J_cut : ℝ))⁻¹ * |∑ k ∈ Finset.range (2 ^ J_cut), _|
          ≤ ((2 ^ J_cut : ℝ))⁻¹ * ∑ k ∈ Finset.range (2 ^ J_cut), (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun k _ => ?_)) (by positivity)
            have h1 := MeasureTheory.norm_integral_le_integral_norm
              (fun w => Φ (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w)))
              (μ := uniformResidualLaw v)
            rw [Real.norm_eq_abs] at h1
            calc _ ≤ ∫ _w, (1 : ℝ) ∂(uniformResidualLaw v) :=
                  le_trans h1 (MeasureTheory.integral_mono
                    (Integrable.of_bound
                      (hΦ_meas.comp (Measurable.of_eval fun z => by
                        by_cases hz : z = x
                        · subst hz; simp only [Function.update_self]; exact measurable_const.add measurable_id
                        · simp only [Function.update_of_ne hz]; exact measurable_const)).aestronglyMeasurable.norm 1
                      (Filter.Eventually.of_forall fun w => by simp [Real.norm_eq_abs, hΦ_bound]))
                    (integrable_const 1) fun w => by simpa [Real.norm_eq_abs] using hΦ_bound _)
              _ = 1 := by simp [MeasureTheory.measureReal_def]
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat,
                inv_mul_cancel₀ (by positivity)]
  have hInt_m : Integrable (fun W => ((2 ^ J_cut : ℝ))⁻¹ * ∑ k ∈ Finset.range (2 ^ J_cut),
      ∫ w : ℝ, Φ (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w))
        ∂(gaussianResidualLaw v)) μ_rest := by
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun W => ?_)
    · refine ((Finset.measurable_sum _ fun k _ => ?_).const_mul _).aestronglyMeasurable
      have hm_joint : Measurable (fun p : ({z : Torus3 L // z ≠ x} → ℝ) × ℝ =>
          Φ (Function.update ((siteSplitEquiv x).symm (0, p.1)) x (prefixMidpoint lam J_cut k + p.2))) :=
        hΦ_meas.comp (Measurable.of_eval fun z => by
          by_cases hz : z = x
          · subst hz
            simp only [Function.update_self]
            exact measurable_const.add measurable_snd
          · have hrew : (fun p : ({z : Torus3 L // z ≠ x} → ℝ) × ℝ =>
                Function.update ((siteSplitEquiv x).symm (0, p.1)) x (prefixMidpoint lam J_cut k + p.2) z) =
                fun p => p.1 ⟨z, hz⟩ := by
              funext p
              simp [Function.update_of_ne hz, siteSplitEquiv, hz]
            rw [hrew]
            exact (measurable_pi_apply (⟨z, hz⟩ : {a : Torus3 L // a ≠ x})).comp measurable_fst)
      exact hm_joint.stronglyMeasurable.integral_prod_right.measurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
      calc ((2 ^ J_cut : ℝ))⁻¹ * |∑ k ∈ Finset.range (2 ^ J_cut), _|
          ≤ ((2 ^ J_cut : ℝ))⁻¹ * ∑ k ∈ Finset.range (2 ^ J_cut), (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun k _ => ?_)) (by positivity)
            have h1 := MeasureTheory.norm_integral_le_integral_norm
              (fun w => Φ (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w)))
              (μ := gaussianResidualLaw v)
            rw [Real.norm_eq_abs] at h1
            calc _ ≤ ∫ _w, (1 : ℝ) ∂(gaussianResidualLaw v) :=
                  le_trans h1 (MeasureTheory.integral_mono
                    (Integrable.of_bound
                      (hΦ_meas.comp (Measurable.of_eval fun z => by
                        by_cases hz : z = x
                        · subst hz; simp only [Function.update_self]; exact measurable_const.add measurable_id
                        · simp only [Function.update_of_ne hz]; exact measurable_const)).aestronglyMeasurable.norm 1
                      (Filter.Eventually.of_forall fun w => by simp [Real.norm_eq_abs, hΦ_bound]))
                    (integrable_const 1) fun w => by simpa [Real.norm_eq_abs] using hΦ_bound _)
              _ = 1 := by simp [MeasureTheory.measureReal_def]
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat,
                inv_mul_cancel₀ (by positivity)]
  rw [← MeasureTheory.integral_sub hInt_m1 hInt_m]
  have hnorm_le := MeasureTheory.norm_integral_le_integral_norm (μ := μ_rest)
    (fun W => ((2 ^ J_cut : ℝ))⁻¹ * ∑ k ∈ Finset.range (2 ^ J_cut),
        ∫ w : ℝ, Φ (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w))
          ∂(uniformResidualLaw v) -
      ((2 ^ J_cut : ℝ))⁻¹ * ∑ k ∈ Finset.range (2 ^ J_cut),
        ∫ w : ℝ, Φ (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w))
          ∂(gaussianResidualLaw v))
  simp_rw [Real.norm_eq_abs] at hnorm_le
  have hrhs_nn : 0 ≤ C_step * N ^ (6 * ε) * v ^ ((3 : ℝ) / 2) + tailErr L := by
    dsimp only [tailErr]
    have := hbad_nn L
    positivity
  refine le_trans hnorm_le ?_
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn]
  have hIntDiffW : Integrable (fun W => |((2 ^ J_cut : ℝ))⁻¹ * ∑ k ∈ Finset.range (2 ^ J_cut),
        ∫ w : ℝ, Φ (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w))
          ∂(uniformResidualLaw v) -
      ((2 ^ J_cut : ℝ))⁻¹ * ∑ k ∈ Finset.range (2 ^ J_cut),
        ∫ w : ℝ, Φ (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w))
          ∂(gaussianResidualLaw v)|) μ_rest := (hInt_m1.sub hInt_m).abs
  rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hIntDiffW
        (Filter.Eventually.of_forall fun _ => abs_nonneg _)]
  have hmain_nn : 0 ≤ mainBound := by dsimp only [mainBound]; positivity
  have hpt_W : ∀ W : {z : Torus3 L // z ≠ x} → ℝ,
      ENNReal.ofReal |((2 ^ J_cut : ℝ))⁻¹ * ∑ k ∈ Finset.range (2 ^ J_cut),
          ∫ w : ℝ, Φ (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w))
            ∂(uniformResidualLaw v) -
        ((2 ^ J_cut : ℝ))⁻¹ * ∑ k ∈ Finset.range (2 ^ J_cut),
          ∫ w : ℝ, Φ (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w))
            ∂(gaussianResidualLaw v)| ≤
      ENNReal.ofReal mainBound +
        2 * (ENNReal.ofReal (((2 ^ J_cut : ℝ))⁻¹) *
          ∑ k ∈ Finset.range (2 ^ J_cut), if Good W k then (0 : ℝ≥0∞) else 1) := by
    intro W
    have hdiff_le : |((2 ^ J_cut : ℝ))⁻¹ * ∑ k ∈ Finset.range (2 ^ J_cut),
          ∫ w : ℝ, Φ (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w))
            ∂(uniformResidualLaw v) -
        ((2 ^ J_cut : ℝ))⁻¹ * ∑ k ∈ Finset.range (2 ^ J_cut),
          ∫ w : ℝ, Φ (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w))
            ∂(gaussianResidualLaw v)| ≤
        ((2 ^ J_cut : ℝ))⁻¹ * ∑ k ∈ Finset.range (2 ^ J_cut),
          (mainBound + if Good W k then (0 : ℝ) else 2) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left (le_trans (Finset.abs_sum_le_sum_abs _ _)
        (Finset.sum_le_sum fun k _ => ?_)) (by positivity)
      by_cases hG : Good W k
      · simp only [hG, ↓reduceIte, add_zero]
        exact hgood_diff W k hG
      · simp only [hG, ↓reduceIte]
        have h1 : |∫ w : ℝ, Φ (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w))
            ∂(uniformResidualLaw v)| ≤ 1 := by
          have := MeasureTheory.norm_integral_le_integral_norm
            (fun w => Φ (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w)))
            (μ := uniformResidualLaw v)
          rw [Real.norm_eq_abs] at this
          calc _ ≤ ∫ _w, (1 : ℝ) ∂(uniformResidualLaw v) :=
                le_trans this (MeasureTheory.integral_mono
                  (Integrable.of_bound
                    (hΦ_meas.comp (Measurable.of_eval fun z => by
                      by_cases hz : z = x
                      · subst hz; simp only [Function.update_self]; exact measurable_const.add measurable_id
                      · simp only [Function.update_of_ne hz]; exact measurable_const)).aestronglyMeasurable.norm 1
                    (Filter.Eventually.of_forall fun w => by simp [Real.norm_eq_abs, hΦ_bound]))
                  (integrable_const 1) fun w => by simpa [Real.norm_eq_abs] using hΦ_bound _)
            _ = 1 := by simp [MeasureTheory.measureReal_def]
        have h2 : |∫ w : ℝ, Φ (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w))
            ∂(gaussianResidualLaw v)| ≤ 1 := by
          have := MeasureTheory.norm_integral_le_integral_norm
            (fun w => Φ (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w)))
            (μ := gaussianResidualLaw v)
          rw [Real.norm_eq_abs] at this
          calc _ ≤ ∫ _w, (1 : ℝ) ∂(gaussianResidualLaw v) :=
                le_trans this (MeasureTheory.integral_mono
                  (Integrable.of_bound
                    (hΦ_meas.comp (Measurable.of_eval fun z => by
                      by_cases hz : z = x
                      · subst hz; simp only [Function.update_self]; exact measurable_const.add measurable_id
                      · simp only [Function.update_of_ne hz]; exact measurable_const)).aestronglyMeasurable.norm 1
                    (Filter.Eventually.of_forall fun w => by simp [Real.norm_eq_abs, hΦ_bound]))
                  (integrable_const 1) fun w => by simpa [Real.norm_eq_abs] using hΦ_bound _)
            _ = 1 := by simp [MeasureTheory.measureReal_def]
        have htri := abs_sub
          (∫ w : ℝ, Φ (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w))
            ∂(uniformResidualLaw v))
          (∫ w : ℝ, Φ (Function.update ((siteSplitEquiv x).symm (0, W)) x (prefixMidpoint lam J_cut k + w))
            ∂(gaussianResidualLaw v))
        linarith
    have hsum_simp : ((2 ^ J_cut : ℝ))⁻¹ * ∑ k ∈ Finset.range (2 ^ J_cut),
          (mainBound + if Good W k then (0 : ℝ) else 2) =
        mainBound + 2 * (((2 ^ J_cut : ℝ))⁻¹ * ∑ k ∈ Finset.range (2 ^ J_cut),
          if Good W k then (0 : ℝ) else 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_add, ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ (by positivity), one_mul]
      congr 1
      have h2f : (∑ k ∈ Finset.range (2 ^ J_cut), if Good W k then (0 : ℝ) else 2) =
          2 * ∑ k ∈ Finset.range (2 ^ J_cut), if Good W k then (0 : ℝ) else 1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      rw [h2f]; ring
    rw [hsum_simp] at hdiff_le
    calc ENNReal.ofReal _ ≤ ENNReal.ofReal (mainBound +
            2 * (((2 ^ J_cut : ℝ))⁻¹ * ∑ k ∈ Finset.range (2 ^ J_cut), if Good W k then (0 : ℝ) else 1)) :=
          ENNReal.ofReal_le_ofReal hdiff_le
      _ = ENNReal.ofReal mainBound +
          ENNReal.ofReal 2 * (ENNReal.ofReal (((2 ^ J_cut : ℝ))⁻¹) *
            ∑ k ∈ Finset.range (2 ^ J_cut), ENNReal.ofReal (if Good W k then (0 : ℝ) else 1)) := by
          rw [ENNReal.ofReal_add hmain_nn (by positivity), ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg (fun k _ => by split_ifs <;> norm_num)]
      _ = ENNReal.ofReal mainBound +
          2 * (ENNReal.ofReal (((2 ^ J_cut : ℝ))⁻¹) *
            ∑ k ∈ Finset.range (2 ^ J_cut), if Good W k then (0 : ℝ≥0∞) else 1) := by
          simp only [ENNReal.ofReal_ofNat]
          congr 3
          refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  calc (∫⁻ W, ENNReal.ofReal |_ - _| ∂μ_rest)
      ≤ ∫⁻ W, (ENNReal.ofReal mainBound +
          2 * (ENNReal.ofReal (((2 ^ J_cut : ℝ))⁻¹) *
            ∑ k ∈ Finset.range (2 ^ J_cut), if Good W k then (0 : ℝ≥0∞) else 1)) ∂μ_rest :=
        MeasureTheory.lintegral_mono hpt_W
    _ = ENNReal.ofReal mainBound +
          2 * ∫⁻ W, (ENNReal.ofReal (((2 ^ J_cut : ℝ))⁻¹) *
            ∑ k ∈ Finset.range (2 ^ J_cut), if Good W k then (0 : ℝ≥0∞) else 1) ∂μ_rest := by
        rw [MeasureTheory.lintegral_add_left measurable_const, MeasureTheory.lintegral_const,
            MeasureTheory.measure_univ, mul_one,
            MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    _ ≤ ENNReal.ofReal mainBound +
          2 * ENNReal.ofReal (badProb L + 2 * Real.exp (-((Real.log N) ^ 2) / 4)) := by
        gcongr
    _ = ENNReal.ofReal (C_step * N ^ (6 * ε) * v ^ ((3 : ℝ) / 2) + tailErr L) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
            ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add hmain_nn (by have := hbad_nn L; positivity)]
        congr 1
        simp only [mainBound, tailErr, N, v]
        ring

/-! #### 4. Concrete Theorem 1.1(a): Vague Convergence of the Uniform Anderson Model to `𝒮_1` -/

/-- **CONCRETE THEOREM 1.1(a) (`thm:main` part 1)** — ZERO Section 6 steps assumed!
For every `0 < lam < P31.lam₀`, `P31.rho lam` is continuous and strictly positive on `I_3(e_2)`,
and the concrete unfolded eigenvalue Laplace functionals `concreteUnifLaplace lam E (P31.rho lam E)`
under `uniformProductLaw L lam` converge to `S1.laplace` for every `f ∈ C_c^+(ℝ)`. -/
theorem concrete_theorem_1_1_a
    (P31 : Prop31Concrete) (S1 : ConcreteSine1)
    (ext : ExternalRMTInputs S1) (aux : Sec5AuxCouplingConcrete P31 S1) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ lam : ℝ, 0 < lam → lam < lam₀ →
        ContinuousOn (P31.rho lam) (I3 P31.e₂) ∧
        (∀ E : ℝ, E ∈ I3 P31.e₂ → 0 < P31.rho lam E) ∧
        (∀ E : ℝ, E ∈ I3 P31.e₂ →
          VagueConvViaLaplace (concreteUnifLaplace lam E (P31.rho lam E)) S1.laplace) := by
  refine ⟨P31.lam₀, P31.hlam₀, fun lam hlam0 hlam => ?_⟩
  refine ⟨P31.rho_continuous_on lam hlam0 hlam, ?_, ?_⟩
  · intro E hE
    rcases P31.rho_bounds lam hlam0 hlam with ⟨c_lo, _, hc_lo, _, hrb⟩
    exact lt_of_lt_of_le hc_lo (hrb E hE).1
  · intro E hE f hf ε hε
    rcases P31.rho_bounds lam hlam0 hlam with ⟨c_lo, _, hc_lo, _, hrb⟩
    have hrho_pos : 0 < P31.rho lam E := lt_of_lt_of_le hc_lo (hrb E hE).1
    set C_sm : ℝ := 4 / (lam * P31.rho lam E)
    have hCsm_pos : 0 < C_sm := by positivity
    rcases poissonConvolve_l1_tendsto_zero f hf (ε / (4 * C_sm)) (by positivity) with
      ⟨b, hb_pos, hIntDiff, hL1_small⟩
    have hsmooth_small : C_sm * (∫ x : ℝ, |poissonConvolve b f x - f x|) < ε / 4 := by
      have hmul := mul_lt_mul_of_pos_left hL1_small hCsm_pos
      have hcancel : C_sm * (ε / (4 * C_sm)) = ε / 4 := by field_simp [ne_of_gt hCsm_pos]
      linarith
    set ε_rep : ℝ := (1 : ℝ) / 240
    have hε_rep0 : 0 < ε_rep := by norm_num
    have hε_rep_lt : ε_rep < (1 : ℝ) / 120 := by norm_num
    rcases concrete_single_site_step_bound P31 lam E b ε_rep f
        hlam0 hlam hE hb_pos hε_rep0 hε_rep_lt hf with
      ⟨C_step, tailErr, L₁, hC_step_nn, htail, hstep⟩
    rcases htail (ε / 8) (by linarith) with ⟨L₂, hL₂⟩
    have hdenom_pos : 0 < (C_step + 1) * 8 := by linarith
    rcases Proofs.sec_1_1_replacement_scale_tendsto_zero ε_rep hε_rep_lt
        ((ε / 8) / ((C_step + 1) * 8)) (by positivity) with ⟨L₃, hL₃⟩
    -- Ensure `HasValidComparisonScale L lam` holds for all `L ≥ L₄`:
    have hScale710 : TendstoAtTopReal (fun L => ((torusSites L : ℝ)) ^ (-(7 : ℝ) / 10)) 0 := by
      have h := Proofs.sec_1_1_replacement_scale_tendsto_zero (-(13 : ℝ) / 120) (by norm_num)
      have hexp : 6 * (-(13 : ℝ) / 120) - (1 : ℝ) / 20 = -(7 : ℝ) / 10 := by norm_num
      intro δ hδ
      rcases h δ hδ with ⟨L₀, hL₀⟩
      exact ⟨L₀, fun L hL => by rw [← hexp]; exact hL₀ L hL⟩
    have hScale210 : TendstoAtTopReal (fun L => ((torusSites L : ℝ)) ^ (-(2 : ℝ) / 10)) 0 := by
      have h := Proofs.sec_1_1_replacement_scale_tendsto_zero (-(1 : ℝ) / 40) (by norm_num)
      have hexp : 6 * (-(1 : ℝ) / 40) - (1 : ℝ) / 20 = -(2 : ℝ) / 10 := by norm_num
      intro δ hδ
      rcases h δ hδ with ⟨L₀, hL₀⟩
      exact ⟨L₀, fun L hL => by rw [← hexp]; exact hL₀ L hL⟩
    rcases hScale710 (lam ^ 2 / 3) (by positivity) with ⟨L₄a, hL₄a⟩
    rcases hScale210 (1 / 2) (by norm_num) with ⟨L₄b, hL₄b⟩
    let J_seq := residualIndexSeq lam
    have hJ_seq : ∀ L, HasValidComparisonScale L lam → IsResidualScale (torusSites L) lam (J_seq L) :=
      fun L hs => isResidualScale_residualIndexSeq hlam0 L hs
    rcases concrete_lem_5_2_aux_gaussian_limit P31 S1 ext aux lam E hlam0 hlam hE J_seq hJ_seq
        f hf (ε / 4) (by linarith) with ⟨L₅, hL₅⟩
    refine ⟨max 1 (max L₁ (max L₂ (max L₃ (max L₄a (max L₄b L₅))))), fun L hL => ?_⟩
    have hL_ge1 : 1 ≤ L := le_trans (le_max_left _ _) hL
    have hL_ne : L ≠ 0 := by omega
    have : NeZero L := ⟨hL_ne⟩
    have hN_ge1 : 1 ≤ torusSites L := by simp only [torusSites]; exact one_le_pow₀ hL_ge1
    have hNpos : (0 : ℝ) < (torusSites L : ℝ) := by exact_mod_cast (by omega : 0 < torusSites L)
    have hL_geL1 : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
    have hL_geL2 : L₂ ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
    have hL_geL3 : L₃ ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL
    have hL_geL4a : L₄a ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hL
    have hL_geL4b : L₄b ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))) hL
    have hL_geL5 : L₅ ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))) hL
    have hscale : HasValidComparisonScale L lam := by
      refine ⟨hL_ge1, ?_, ?_⟩
      · have h4a := hL₄a L hL_geL4a
        rw [sub_zero, abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at h4a
        exact le_of_lt h4a
      · have h4b := hL₄b L hL_geL4b
        rw [sub_zero, abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at h4b
        have hmul : ((torusSites L : ℝ)) ^ (-(9 : ℝ) / 10) =
            ((torusSites L : ℝ)) ^ (-(7 : ℝ) / 10) * ((torusSites L : ℝ)) ^ (-(2 : ℝ) / 10) := by
          rw [← Real.rpow_add hNpos]; congr 1; norm_num
        rw [hmul]
        have h710_nn : 0 ≤ ((torusSites L : ℝ)) ^ (-(7 : ℝ) / 10) := Real.rpow_nonneg hNpos.le _
        nlinarith
    have hJ : IsResidualScale (torusSites L) lam (J_seq L) := hJ_seq L hscale
    -- Pick a deterministic enumeration `order : Fin (torusSites L) ≃ Torus3 L`!
    let order : Fin (torusSites L) ≃ Torus3 L :=
      (finCongr (Proofs.sec_1_torus3_card L).symm).trans (Fintype.equivFin (Torus3 L)).symm
    -- Bound the `N`-site telescopic replacement!
    have htele := Proofs.sec_6_telescopic_replacement_bound (torusSites L)
      (fun m => concreteSmoothedLaplace L (hybridReplacementLaw L lam (J_seq L) order m) E (P31.rho lam E) b f)
      (C_step * ((torusSites L : ℝ)) ^ (6 * ε_rep) * (sigmaJ lam (J_seq L)) ^ ((3 : ℝ) / 2) + tailErr L)
      (hstep L (J_seq L) order hL_geL1 hscale hJ)
    rw [hybridReplacementLaw_full, hybridReplacementLaw_zero] at htele
    have hmain_scale :
        (torusSites L : ℝ) * (C_step * ((torusSites L : ℝ)) ^ (6 * ε_rep) * (sigmaJ lam (J_seq L)) ^ ((3 : ℝ) / 2)) ≤
        C_step * (8 * ((torusSites L : ℝ)) ^ (6 * ε_rep - (1 : ℝ) / 20)) := by
      have hb' := Proofs.sec_1_1_replacement_scale_bound (torusSites L) lam ε_rep (J_seq L) hN_ge1 hJ
      calc _ = C_step * ((torusSites L : ℝ) * ((torusSites L : ℝ)) ^ (6 * ε_rep) * (sigmaJ lam (J_seq L)) ^ ((3 : ℝ) / 2)) := by ring
        _ ≤ C_step * (8 * ((torusSites L : ℝ)) ^ (6 * ε_rep - (1 : ℝ) / 20)) :=
            mul_le_mul_of_nonneg_left hb' hC_step_nn
    have hmain_small : C_step * (8 * ((torusSites L : ℝ)) ^ (6 * ε_rep - (1 : ℝ) / 20)) < ε / 8 := by
      have h3 := hL₃ L hL_geL3
      rw [sub_zero, abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at h3
      have hmul := mul_lt_mul_of_pos_left h3 hdenom_pos
      have hcancel : (C_step + 1) * 8 * (ε / 8 / ((C_step + 1) * 8)) = ε / 8 := by
        field_simp [ne_of_gt hdenom_pos]
      have hnn : 0 ≤ ((torusSites L : ℝ)) ^ (6 * ε_rep - (1 : ℝ) / 20) := Real.rpow_nonneg hNpos.le _
      nlinarith
    have htail_small : (torusSites L : ℝ) * tailErr L < ε / 8 := by
      have h2 := hL₂ L hL_geL2
      rw [sub_zero] at h2
      exact lt_of_le_of_lt (le_abs_self _) h2
    have hrep_small :
        |concreteSmoothedLaplace L (uniformProductLaw L lam) E (P31.rho lam E) b f -
          concreteSmoothedLaplace L (allGaussianProductLaw L lam (J_seq L)) E (P31.rho lam E) b f| < ε / 4 := by
      rw [mul_add] at htele
      linarith
    -- Smoothing bounds at both endpoints (`uniformProductLaw` = `mixed ∅`, `allGaussianProductLaw` = `mixed univ`)!
    have hunif_eq : uniformProductLaw L lam = comparisonProductLaw L (.mixed ∅) lam (J_seq L) := by
      unfold uniformProductLaw comparisonProductLaw
      congr 1
    have hsu := concrete_smoothing_error_bound L (.mixed ∅) lam E (P31.rho lam E) b (J_seq L)
      hlam0 hscale hJ trivial hrho_pos hb_pos f hf hIntDiff
    rw [← hunif_eq] at hsu
    have hsg := concrete_smoothing_error_bound L (.mixed Finset.univ) lam E (P31.rho lam E) b (J_seq L)
      hlam0 hscale hJ trivial hrho_pos hb_pos f hf hIntDiff
    change |concreteLaplace L (allGaussianProductLaw L lam (J_seq L)) E (P31.rho lam E) f -
      concreteSmoothedLaplace L (allGaussianProductLaw L lam (J_seq L)) E (P31.rho lam E) b f| ≤ _ at hsg
    have hgl := hL₅ L hL_geL5
    simp only [concreteGaussLaplace, hL_ne, ↓reduceDIte] at hgl
    dsimp only
    simp only [concreteUnifLaplace, hL_ne, ↓reduceDIte]
    have htri :
        |concreteLaplace L (uniformProductLaw L lam) E (P31.rho lam E) f - S1.laplace f| ≤
        |concreteLaplace L (uniformProductLaw L lam) E (P31.rho lam E) f -
          concreteSmoothedLaplace L (uniformProductLaw L lam) E (P31.rho lam E) b f| +
        |concreteSmoothedLaplace L (uniformProductLaw L lam) E (P31.rho lam E) b f -
          concreteSmoothedLaplace L (allGaussianProductLaw L lam (J_seq L)) E (P31.rho lam E) b f| +
        |concreteLaplace L (allGaussianProductLaw L lam (J_seq L)) E (P31.rho lam E) f -
          concreteSmoothedLaplace L (allGaussianProductLaw L lam (J_seq L)) E (P31.rho lam E) b f| +
        |concreteLaplace L (allGaussianProductLaw L lam (J_seq L)) E (P31.rho lam E) f - S1.laplace f| := by
      set a1 := concreteLaplace L (uniformProductLaw L lam) E (P31.rho lam E) f
      set a2 := concreteSmoothedLaplace L (uniformProductLaw L lam) E (P31.rho lam E) b f
      set a3 := concreteSmoothedLaplace L (allGaussianProductLaw L lam (J_seq L)) E (P31.rho lam E) b f
      set a4 := concreteLaplace L (allGaussianProductLaw L lam (J_seq L)) E (P31.rho lam E) f
      set a5 := S1.laplace f
      have h1 : |a1 - a5| ≤ |a1 - a2| + |a2 - a5| := by
        simpa [sub_add_sub_cancel] using abs_add_le (a1 - a2) (a2 - a5)
      have h2 : |a2 - a5| ≤ |a2 - a3| + |a3 - a5| := by
        simpa [sub_add_sub_cancel] using abs_add_le (a2 - a3) (a3 - a5)
      have h3 : |a3 - a5| ≤ |a3 - a4| + |a4 - a5| := by
        simpa [sub_add_sub_cancel] using abs_add_le (a3 - a4) (a4 - a5)
      rw [abs_sub_comm a3 a4] at h3
      linarith
    linarith

end Anderson3DGOE.Concrete
