-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Defs.ConcreteModel
public import Anderson3DGOE.Defs.PointProcess
import Anderson3DGOE.Proofs.MatrixResolvent
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic

@[expose] public section

namespace Anderson3DGOE.Concrete

open scoped BigOperators
open MeasureTheory

/-! ### Concrete Poisson Kernel Approximate Identity and Smoothed Trace Formula (Section 6) -/

/-- For `b > 0`, the Poisson kernel `p_b(x) = b / (π (x^2 + b^2))` is strictly positive and
integrates to `1` over `ℝ`. -/
theorem poissonKernel_integral_eq_one (b : ℝ) (hb : 0 < b) :
    (∀ x : ℝ, 0 < poissonKernel b x) ∧ (∫ x : ℝ, poissonKernel b x) = 1 := by
  refine ⟨fun x => ?_, ?_⟩
  · unfold poissonKernel
    exact div_pos hb (mul_pos Real.pi_pos (add_pos_of_nonneg_of_pos (sq_nonneg x) (pow_pos hb 2)))
  · have hrew : (fun x : ℝ => poissonKernel b x) =
        fun x : ℝ => (Real.pi⁻¹ * b⁻¹) * (1 + (x / b) ^ 2)⁻¹ := by
      ext x
      unfold poissonKernel
      field_simp
      ring
    have hdiv : (∫ x : ℝ, (1 + (x / b) ^ 2)⁻¹) = |b| • ∫ y : ℝ, (1 + y ^ 2)⁻¹ :=
      Measure.integral_comp_div (fun y : ℝ => (1 + y ^ 2)⁻¹) b
    rw [hrew, integral_const_mul, hdiv, integral_univ_inv_one_add_sq, smul_eq_mul, abs_of_pos hb]
    field_simp

/-- For `b > 0` and `f ∈ C_c^+(ℝ)`, the smoothed linear statistic `F_b(H)` is nonnegative. -/
theorem smoothedFunctional_nonneg (L : ℕ) [NeZero L] (E rhoE b : ℝ)
    (hb : 0 < b) (f : ℝ → ℝ) (hf : IsNonnegCompactCont f) (V : Torus3 L → ℝ) :
    0 ≤ smoothedFunctional L E rhoE b f V := by
  unfold smoothedFunctional poissonConvolve
  refine Finset.sum_nonneg fun i _ => ?_
  refine integral_nonneg fun u => ?_
  exact mul_nonneg
    ((poissonKernel_integral_eq_one b hb).1 (unfoldedEigenvalues L E rhoE V i - u)).le
    (hf.2.2 u)

private lemma integrable_poissonKernel_mul_right (b : ℝ) (hb : 0 < b)
    (f : ℝ → ℝ) (hf : IsNonnegCompactCont f) (x : ℝ) :
    Integrable (fun u : ℝ => poissonKernel b (x - u) * f u) volume := by
  have hcont : Continuous (fun u : ℝ => poissonKernel b (x - u)) := by
    unfold poissonKernel
    refine continuous_const.div
      (continuous_const.mul (((continuous_const.sub continuous_id).pow 2).add continuous_const)) ?_
    intro u
    exact (mul_pos Real.pi_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hb 2))).ne'
  exact (hcont.mul hf.1).integrable_of_hasCompactSupport hf.2.1.mul_left

private lemma fullResolvent_trace (L : ℕ) [NeZero L] (V : Torus3 L → ℝ) (z : ℂ)
    (hz : z.im ≠ 0) :
    Matrix.trace (fullResolvent L V z) =
      ∑ i : Torus3 L, (((andersonEigenvalues L V i : ℂ) - z)⁻¹) := by
  let hH := andersonMatrix_isHermitian L V
  let U_R : Matrix (Torus3 L) (Torus3 L) ℝ :=
    (hH.eigenvectorUnitary : Matrix (Torus3 L) (Torus3 L) ℝ)
  have hU1 : star U_R * U_R = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU2 : U_R * star U_R = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : andersonMatrix L V =
      U_R * Matrix.diagonal (andersonEigenvalues L V) * star U_R := by
    simpa [U_R, andersonEigenvalues, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  let U : Matrix (Torus3 L) (Torus3 L) ℂ := U_R.map Complex.ofRealHom
  let U' : Matrix (Torus3 L) (Torus3 L) ℂ := (star U_R).map Complex.ofRealHom
  have hmap_one : (1 : Matrix (Torus3 L) (Torus3 L) ℝ).map Complex.ofRealHom =
      (1 : Matrix (Torus3 L) (Torus3 L) ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hU'U : U' * U = 1 := by
    dsimp only [U, U']
    rw [← Matrix.map_mul, hU1, hmap_one]
  have hUU' : U * U' = 1 := by
    dsimp only [U, U']
    rw [← Matrix.map_mul, hU2, hmap_one]
  let d : Torus3 L → ℂ := fun i => (andersonEigenvalues L V i : ℂ) - z
  have hd : ∀ i : Torus3 L, d i ≠ 0 := by
    intro i hdi
    have him : (d i).im = -z.im := by simp [d]
    rw [hdi, Complex.zero_im] at him
    exact hz (neg_eq_zero.mp him.symm)
  have hmat :
      (andersonMatrix L V).map Complex.ofReal -
        z • (1 : Matrix (Torus3 L) (Torus3 L) ℂ) =
      U * Matrix.diagonal d * U' := by
    have hA : (andersonMatrix L V).map Complex.ofReal =
        U * Matrix.diagonal (fun i => (andersonEigenvalues L V i : ℂ)) * U' := by
      change (andersonMatrix L V).map Complex.ofRealHom = _
      rw [hspec, Matrix.map_mul, Matrix.map_mul,
        Matrix.diagonal_map (map_zero Complex.ofRealHom)]
      rfl
    have hz1 : z • (1 : Matrix (Torus3 L) (Torus3 L) ℂ) =
        U * Matrix.diagonal (fun _ => z) * U' := by
      rw [← Matrix.smul_one_eq_diagonal z, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hUU']
    rw [hA, hz1, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  have hinv : fullResolvent L V z = U * Matrix.diagonal (fun i => (d i)⁻¹) * U' := by
    unfold fullResolvent
    rw [hmat]
    refine Matrix.inv_eq_right_inv ?_
    have hdd : Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      have h1 : (fun i : Torus3 L => d i * (d i)⁻¹) = fun _ => (1 : ℂ) :=
        funext fun i => mul_inv_cancel₀ (hd i)
      rw [h1, Matrix.diagonal_one]
    calc
      (U * Matrix.diagonal d * U') * (U * Matrix.diagonal (fun i => (d i)⁻¹) * U')
        = U * (Matrix.diagonal d * ((U' * U) * Matrix.diagonal (fun i => (d i)⁻¹))) * U' := by
          simp only [mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹)) * U' := by
          rw [hU'U, Matrix.one_mul]
      _ = U * 1 * U' := by rw [hdd]
      _ = 1 := by rw [Matrix.mul_one, hUU']
  rw [hinv, Matrix.trace_mul_cycle, hU'U, Matrix.one_mul, Matrix.trace_diagonal]

/-- Exact Section 6 resolvent trace identity:
`F_b(H) = (π N ρ_E)^{-1} ∫ f(u) Im Tr (H - E - (u + i b)/(N ρ_E))^{-1} du`. -/
theorem smoothedFunctional_eq_trace_integral (L : ℕ) [NeZero L] (E rhoE b : ℝ)
    (hrho : 0 < rhoE) (hb : 0 < b) (f : ℝ → ℝ) (hf : IsNonnegCompactCont f)
    (V : Torus3 L → ℝ) :
    smoothedFunctional L E rhoE b f V =
      (Real.pi * ((torusSites L : ℝ) * rhoE))⁻¹ *
        ∫ u : ℝ, f u *
          (Matrix.trace (fullResolvent L V
            ((E : ℂ) + ((u : ℂ) + (b : ℂ) * Complex.I) /
              ((((torusSites L : ℝ) * rhoE : ℝ) : ℂ))))).im := by
  let Nrho : ℝ := (torusSites L : ℝ) * rhoE
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hNrho : 0 < Nrho := mul_pos (Nat.cast_pos.mpr (pow_pos hL 3)) hrho
  let z : ℝ → ℂ := fun u => (E : ℂ) + ((u : ℂ) + (b : ℂ) * Complex.I) / (Nrho : ℂ)
  have hzim : ∀ u : ℝ, (z u).im ≠ 0 := by
    intro u
    have him : (z u).im = b / Nrho := by simp [z]
    rw [him]
    exact (div_pos hb hNrho).ne'
  have hpoint : ∀ u : ℝ,
      (Real.pi * Nrho)⁻¹ * (f u * (Matrix.trace (fullResolvent L V (z u))).im) =
        ∑ i : Torus3 L, poissonKernel b (unfoldedEigenvalues L E rhoE V i - u) * f u := by
    intro u
    rw [fullResolvent_trace L V (z u) (hzim u), Complex.im_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsub : (andersonEigenvalues L V i : ℂ) - z u =
        ((andersonEigenvalues L V i - E : ℝ) : ℂ) -
          ((u : ℂ) + (b : ℂ) * Complex.I) / (Nrho : ℂ) := by
      dsimp only [z]
      push_cast
      ring
    rw [hsub]
    have hid := Proofs.sec_6_poisson_resolvent_identity
      (andersonEigenvalues L V i) E Nrho u b hNrho hb
    have hmul : (Real.pi * Nrho)⁻¹ *
        (f u * ((((andersonEigenvalues L V i - E : ℝ) : ℂ) -
          ((u : ℂ) + (b : ℂ) * Complex.I) / (Nrho : ℂ))⁻¹).im) =
        (((((andersonEigenvalues L V i - E : ℝ) : ℂ) -
          ((u : ℂ) + (b : ℂ) * Complex.I) / (Nrho : ℂ))⁻¹).im /
          (Real.pi * Nrho)) * f u := by
      ring
    rw [hmul, hid]
    rfl
  have hfun :
      (fun u : ℝ =>
        (Real.pi * ((torusSites L : ℝ) * rhoE))⁻¹ *
          (f u *
            (Matrix.trace (fullResolvent L V
              ((E : ℂ) + ((u : ℂ) + (b : ℂ) * Complex.I) /
                ((((torusSites L : ℝ) * rhoE : ℝ) : ℂ))))).im)) =
      (fun u : ℝ =>
        ∑ i : Torus3 L, poissonKernel b (unfoldedEigenvalues L E rhoE V i - u) * f u) :=
    funext hpoint
  rw [← integral_const_mul, hfun,
    integral_finsetSum Finset.univ
      (fun i _ => integrable_poissonKernel_mul_right b hb f hf (unfoldedEigenvalues L E rhoE V i))]
  rfl

private lemma poissonConvolve_eq_convolution (b : ℝ) (f : ℝ → ℝ) :
    poissonConvolve b f =
      MeasureTheory.convolution (poissonKernel b) f
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) volume := by
  ext x
  exact (MeasureTheory.convolution_eq_swap
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)).symm

private lemma poissonConvolve_l1_bound (b : ℝ) (hb : 0 < b) (f : ℝ → ℝ)
    (hf : IsNonnegCompactCont f) :
    Integrable (fun x : ℝ => |poissonConvolve b f x - f x|) volume ∧
    Integrable (fun t : ℝ => poissonKernel b t * ∫ x : ℝ, |f (x - t) - f x|) volume ∧
    (∫ x : ℝ, |poissonConvolve b f x - f x|) ≤
      ∫ t : ℝ, poissonKernel b t * ∫ x : ℝ, |f (x - t) - f x| := by
  let Lmap : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hp := poissonKernel_integral_eq_one b hb
  have hp_int : Integrable (poissonKernel b) volume := integrable_of_integral_eq_one hp.2
  have hf_int : Integrable f volume := hf.1.integrable_of_hasCompactSupport hf.2.1
  have hconv_int : Integrable (poissonConvolve b f) volume := by
    rw [poissonConvolve_eq_convolution]
    exact hp_int.integrable_convolution Lmap hf_int
  have hdiff_abs_int : Integrable (fun x : ℝ => |poissonConvolve b f x - f x|) volume := by
    simpa only [Real.norm_eq_abs] using (hconv_int.sub' hf_int).norm
  have h1_prod :
      Integrable (fun p : ℝ × ℝ => poissonKernel b p.2 * f (p.1 - p.2)) (volume.prod volume) :=
    hp_int.convolution_integrand Lmap hf_int
  have h2_prod :
      Integrable (fun p : ℝ × ℝ => poissonKernel b p.2 * f p.1) (volume.prod volume) := by
    simpa only [mul_comm] using (hf_int.mul_prod hp_int)
  have hK_abs_int :
      Integrable (Function.uncurry fun x t : ℝ => poissonKernel b t * |f (x - t) - f x|)
        (volume.prod volume) := by
    refine (h1_prod.sub h2_prod).norm.congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry, Pi.sub_apply]
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (hp.1 p.2)]
  have hpg_int :
      Integrable (fun t : ℝ => poissonKernel b t * ∫ x : ℝ, |f (x - t) - f x|) volume := by
    have hprod_r := hK_abs_int.integral_prod_right
    dsimp only [Function.uncurry] at hprod_r
    simpa only [integral_const_mul] using hprod_r
  have habs_x : ∀ x : ℝ,
      |poissonConvolve b f x - f x| ≤ ∫ t : ℝ, poissonKernel b t * |f (x - t) - f x| := by
    intro x
    have hconv_x : poissonConvolve b f x = ∫ t : ℝ, poissonKernel b t * f (x - t) := by
      simpa only [poissonConvolve_eq_convolution, smul_eq_mul] using
        (MeasureTheory.convolution_lsmul (f := poissonKernel b) (g := f) (μ := volume) (x := x))
    have hint_x1 : Integrable (fun t : ℝ => poissonKernel b t * f (x - t)) volume :=
      hf.2.1.convolutionExists_right Lmap hp_int.locallyIntegrable hf.1 x
    have hint_x2 : Integrable (fun t : ℝ => poissonKernel b t * f x) volume :=
      hp_int.mul_const (f x)
    have hfx : f x = ∫ t : ℝ, poissonKernel b t * f x := by
      rw [integral_mul_const, hp.2, one_mul]
    have hsub_x : poissonConvolve b f x - f x =
        ∫ t : ℝ, poissonKernel b t * (f (x - t) - f x) := by
      calc
        poissonConvolve b f x - f x
          = (∫ t : ℝ, poissonKernel b t * f (x - t)) -
              (∫ t : ℝ, poissonKernel b t * f x) := by rw [hconv_x, ← hfx]
        _ = ∫ t : ℝ, (poissonKernel b t * f (x - t) - poissonKernel b t * f x) := by
            rw [← integral_sub hint_x1 hint_x2]
        _ = ∫ t : ℝ, poissonKernel b t * (f (x - t) - f x) := by
            simp_rw [← mul_sub]
    rw [hsub_x]
    refine abs_integral_le_integral_abs.trans_eq ?_
    congr 1 with t
    rw [abs_mul, abs_of_pos (hp.1 t)]
  refine ⟨hdiff_abs_int, hpg_int, ?_⟩
  calc
    (∫ x : ℝ, |poissonConvolve b f x - f x|)
      ≤ ∫ x : ℝ, ∫ t : ℝ, poissonKernel b t * |f (x - t) - f x| :=
        integral_mono hdiff_abs_int hK_abs_int.integral_prod_left habs_x
    _ = ∫ t : ℝ, ∫ x : ℝ, poissonKernel b t * |f (x - t) - f x| :=
        integral_integral_swap hK_abs_int
    _ = ∫ t : ℝ, poissonKernel b t * ∫ x : ℝ, |f (x - t) - f x| := by
        simp_rw [integral_const_mul]

private lemma translate_l1_le_two_mul_integral (f : ℝ → ℝ) (hf : IsNonnegCompactCont f)
    (t : ℝ) :
    (∫ x : ℝ, |f (x - t) - f x|) ≤ 2 * ∫ x : ℝ, f x := by
  have hf_int : Integrable f volume := hf.1.integrable_of_hasCompactSupport hf.2.1
  have hft_int : Integrable (fun x : ℝ => f (x - t)) volume := hf_int.comp_sub_right t
  have habs_int : Integrable (fun x : ℝ => |f (x - t) - f x|) volume := by
    simpa only [Real.norm_eq_abs] using (hft_int.sub' hf_int).norm
  have hpt : ∀ x : ℝ, |f (x - t) - f x| ≤ f (x - t) + f x := fun x =>
    abs_le.mpr ⟨by linarith [hf.2.2 (x - t), hf.2.2 x], by linarith [hf.2.2 (x - t), hf.2.2 x]⟩
  calc
    (∫ x : ℝ, |f (x - t) - f x|)
      ≤ ∫ x : ℝ, (f (x - t) + f x) :=
        integral_mono habs_int (hft_int.add hf_int) hpt
    _ = (∫ x : ℝ, f (x - t)) + (∫ x : ℝ, f x) := integral_add hft_int hf_int
    _ = (∫ x : ℝ, f x) + (∫ x : ℝ, f x) := by rw [integral_sub_right_eq_self f t]
    _ = 2 * ∫ x : ℝ, f x := (two_mul _).symm

private lemma exists_radius_translate_l1_le (f : ℝ → ℝ) (hf : IsNonnegCompactCont f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| ≤ r → (∫ x : ℝ, |f (x - t) - f x|) ≤ ε := by
  obtain ⟨R, hR_pos, hR_bd⟩ : ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, R ≤ ‖x‖ → f x = 0 :=
    hf.2.1.exists_pos_le_norm
  have hB_pos : 0 < 2 * (R + 1) := by linarith [hR_pos]
  have huc : UniformContinuous f := hf.2.1.uniformContinuous_of_continuous hf.1
  obtain ⟨η, hη_pos, hη⟩ :=
    Metric.uniformContinuous_iff.mp huc (ε / (2 * (R + 1))) (div_pos hε hB_pos)
  refine ⟨min (η / 2) 1, lt_min (half_pos hη_pos) zero_lt_one, fun t ht => ?_⟩
  have ht1 : |t| ≤ 1 := ht.trans (min_le_right _ _)
  have htη : |t| < η :=
    lt_of_le_of_lt (ht.trans (min_le_left _ _)) (half_lt_self hη_pos)
  have hf_int : Integrable f volume := hf.1.integrable_of_hasCompactSupport hf.2.1
  have habs_int : Integrable (fun x : ℝ => |f (x - t) - f x|) volume := by
    simpa only [Real.norm_eq_abs] using ((hf_int.comp_sub_right t).sub' hf_int).norm
  have hpt : ∀ x : ℝ, |f (x - t) - f x| ≤ ε / (2 * (R + 1)) := by
    intro x
    have hdist : dist (x - t) x < η := by
      rw [dist_eq_norm, Real.norm_eq_abs, show (x - t) - x = -t by ring, abs_neg]
      exact htη
    have hle := (hη hdist).le
    rwa [dist_eq_norm, Real.norm_eq_abs] at hle
  let A : Set ℝ := Set.Icc (-(R + 1)) (R + 1)
  have hcompl : ∀ x : ℝ, x ∉ A → |f (x - t) - f x| = 0 := by
    intro x hx
    have habs_gt : R + 1 < |x| := lt_of_not_ge fun hle => hx (abs_le.mp hle)
    have hfx0 : f x = 0 := by
      apply hR_bd x
      rw [Real.norm_eq_abs]
      linarith
    have hfxt0 : f (x - t) = 0 := by
      apply hR_bd (x - t)
      rw [Real.norm_eq_abs]
      have ht_bounds := abs_le.mp ht1
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0] at habs_gt
        have hxt_nonneg : 0 ≤ x - t := by linarith [hR_pos, ht_bounds.2]
        rw [abs_of_nonneg hxt_nonneg]
        linarith [ht_bounds.2]
      · rw [abs_of_neg hx0] at habs_gt
        have hxt_neg : x - t < 0 := by linarith [hR_pos, ht_bounds.1]
        rw [abs_of_neg hxt_neg]
        linarith [ht_bounds.1]
    simp [hfx0, hfxt0]
  have hvol_ne_top : volume A ≠ ⊤ := by
    dsimp only [A]
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hA_le : -(R + 1) ≤ R + 1 := by linarith [hR_pos]
  calc
    (∫ x : ℝ, |f (x - t) - f x|)
      = ∫ x in A, |f (x - t) - f x| :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hcompl).symm
    _ ≤ ∫ _ in A, (ε / (2 * (R + 1))) :=
        setIntegral_mono_on habs_int.integrableOn
          (integrableOn_const hvol_ne_top enorm_ne_top) measurableSet_Icc
          (fun x _ => hpt x)
    _ = volume.real A • (ε / (2 * (R + 1))) := setIntegral_const _
    _ = ε := by
        dsimp only [A]
        rw [Real.volume_real_Icc_of_le hA_le, smul_eq_mul]
        have hlen : (R + 1) - -(R + 1) = 2 * (R + 1) := by ring
        rw [hlen, mul_div_cancel₀ ε hB_pos.ne']

private lemma poissonKernel_setIntegral_Ioc (b r : ℝ) (hr : 0 < r) :
    (∫ t in Set.Ioc (-r) r, poissonKernel b t) = (2 / Real.pi) * Real.arctan (r / b) := by
  have hle : -r ≤ r := by linarith
  rw [← intervalIntegral.integral_of_le hle]
  have hrew : (fun t : ℝ => poissonKernel b t) =
      fun t : ℝ => Real.pi⁻¹ * (b / (b ^ 2 + t ^ 2)) := by
    ext t
    unfold poissonKernel
    rw [mul_comm Real.pi _, add_comm (t ^ 2) (b ^ 2), ← div_div, div_eq_inv_mul]
  rw [hrew, intervalIntegral.integral_const_mul, integral_div_sq_add_sq,
    neg_div, Real.arctan_neg, div_eq_mul_inv]
  ring

/-- `L^1` approximate identity for the Poisson kernel on `C_c^+(ℝ)`:
for every `f ∈ C_c^+(ℝ)` and every `δ > 0`, there exists `b > 0` such that
`p_b * f - f` is integrable and `∫ |p_b * f - f| < δ`. -/
theorem poissonConvolve_l1_tendsto_zero (f : ℝ → ℝ) (hf : IsNonnegCompactCont f)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧
      Integrable (fun x : ℝ => |poissonConvolve b f x - f x|) volume ∧
      (∫ x : ℝ, |poissonConvolve b f x - f x|) < δ := by
  obtain ⟨r, hr_pos, hr⟩ := exists_radius_translate_l1_le f hf (δ / 2) (half_pos hδ)
  let C : ℝ := 2 * (∫ x : ℝ, f x) + 1
  have hf_int_nonneg : 0 ≤ ∫ x : ℝ, f x := integral_nonneg hf.2.2
  have hC_pos : 0 < C := by dsimp only [C]; linarith [hf_int_nonneg]
  have hC_bound : ∀ t : ℝ, (∫ x : ℝ, |f (x - t) - f x|) ≤ C := fun t =>
    (translate_l1_le_two_mul_integral f hf t).trans (le_add_of_nonneg_right zero_le_one)
  let η : ℝ := min ((1 : ℝ) / 2) (δ / (4 * C))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hδ (by linarith [hC_pos]))
  have hη_le1 : η ≤ (1 : ℝ) / 2 := min_le_left _ _
  have hη_le2 : η ≤ δ / (4 * C) := min_le_right _ _
  let θ : ℝ := (Real.pi / 2) * (1 - η)
  have hθ_pos : 0 < θ := mul_pos (half_pos Real.pi_pos) (by linarith [hη_le1])
  have hθ_lt : θ < Real.pi / 2 := by
    calc
      θ = (Real.pi / 2) * (1 - η) := rfl
      _ < (Real.pi / 2) * 1 :=
          mul_lt_mul_of_pos_left (sub_lt_self 1 hη_pos) (half_pos Real.pi_pos)
      _ = Real.pi / 2 := mul_one _
  have htan_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos hθ_lt
  let b : ℝ := r / Real.tan θ
  have hb_pos : 0 < b := div_pos hr_pos htan_pos
  have harctan : Real.arctan (r / b) = θ := by
    have hrb : r / b = Real.tan θ := by
      dsimp only [b]
      field_simp
    rw [hrb]
    exact Real.arctan_tan (by linarith [Real.pi_pos, hθ_pos]) hθ_lt
  obtain ⟨hdiff_int, hpg_int, hl1_le⟩ := poissonConvolve_l1_bound b hb_pos f hf
  refine ⟨b, hb_pos, hdiff_int, ?_⟩
  let g : ℝ → ℝ := fun t => ∫ x : ℝ, |f (x - t) - f x|
  let S : Set ℝ := Set.Ioc (-r) r
  have hp := poissonKernel_integral_eq_one b hb_pos
  have hp_int : Integrable (poissonKernel b) volume := integrable_of_integral_eq_one hp.2
  have hS_bound : (∫ t in S, poissonKernel b t * g t) ≤ δ / 2 := by
    calc
      (∫ t in S, poissonKernel b t * g t)
        ≤ ∫ t in S, poissonKernel b t * (δ / 2) := by
          refine setIntegral_mono_on hpg_int.integrableOn
            (hp_int.mul_const (δ / 2)).integrableOn measurableSet_Ioc fun t ht => ?_
          have htabs : |t| ≤ r := abs_le.mpr ⟨le_of_lt ht.1, ht.2⟩
          exact mul_le_mul_of_nonneg_left (hr t htabs) (hp.1 t).le
      _ = (∫ t in S, poissonKernel b t) * (δ / 2) := by rw [integral_mul_const]
      _ ≤ (∫ t : ℝ, poissonKernel b t) * (δ / 2) :=
          mul_le_mul_of_nonneg_right
            (setIntegral_le_integral hp_int (Filter.Eventually.of_forall fun t => (hp.1 t).le))
            (half_pos hδ).le
      _ = δ / 2 := by rw [hp.2, one_mul]
  have hSc_bound : (∫ t in Sᶜ, poissonKernel b t * g t) ≤ δ / 4 := by
    have hSc_p : (∫ t in Sᶜ, poissonKernel b t) = η := by
      dsimp only [S]
      rw [setIntegral_compl measurableSet_Ioc hp_int, hp.2,
        poissonKernel_setIntegral_Ioc b r hr_pos, harctan]
      dsimp only [θ]
      field_simp
      ring
    calc
      (∫ t in Sᶜ, poissonKernel b t * g t)
        ≤ ∫ t in Sᶜ, poissonKernel b t * C := by
          refine setIntegral_mono_on hpg_int.integrableOn
            (hp_int.mul_const C).integrableOn measurableSet_Ioc.compl fun t _ => ?_
          exact mul_le_mul_of_nonneg_left (hC_bound t) (hp.1 t).le
      _ = (∫ t in Sᶜ, poissonKernel b t) * C := by rw [integral_mul_const]
      _ = η * C := by rw [hSc_p]
      _ ≤ (δ / (4 * C)) * C := mul_le_mul_of_nonneg_right hη_le2 hC_pos.le
      _ = δ / 4 := by field_simp
  have hsplit :
      (∫ t : ℝ, poissonKernel b t * g t) =
        (∫ t in S, poissonKernel b t * g t) + (∫ t in Sᶜ, poissonKernel b t * g t) :=
    (integral_add_compl measurableSet_Ioc hpg_int).symm
  have htotal : (∫ x : ℝ, |poissonConvolve b f x - f x|) ≤ δ / 2 + δ / 4 := by
    calc
      (∫ x : ℝ, |poissonConvolve b f x - f x|)
        ≤ ∫ t : ℝ, poissonKernel b t * g t := hl1_le
      _ = (∫ t in S, poissonKernel b t * g t) + (∫ t in Sᶜ, poissonKernel b t * g t) := hsplit
      _ ≤ δ / 2 + δ / 4 := add_le_add hS_bound hSc_bound
  linarith [htotal, hδ]

end Anderson3DGOE.Concrete
