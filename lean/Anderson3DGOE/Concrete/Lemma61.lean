-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Defs.ConcreteModel
public import Anderson3DGOE.Concrete.CauchyInterlacing
public import Anderson3DGOE.Concrete.SpectralAveraging
public import Anderson3DGOE.Concrete.MeasureProperties
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

namespace Anderson3DGOE.Concrete

open scoped BigOperators ENNReal
open MeasureTheory

/-! ### Concrete Proof of Lemma 6.1 (`lem:counts`) and Intensity Measure Domination (Section 6) -/

/-! #### 1. Basic Structural & Independence Properties -/

theorem principalMinorMatrix_update_of_notMem (L : ℕ) (V : Torus3 L → ℝ)
    (S : Finset (Torus3 L)) (x : Torus3 L) (hx : x ∉ S) (t : ℝ) :
    principalMinorMatrix L (Function.update V x t) S = principalMinorMatrix L V S := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  have hax : a ≠ x := fun h => hx (h ▸ ha)
  simp [principalMinorMatrix, andersonMatrix, Matrix.submatrix_apply, Matrix.add_apply,
    Matrix.diagonal_apply, Function.update_of_ne hax]

theorem unfoldedMinorCount_update_erase (L : ℕ) (V : Torus3 L → ℝ)
    (S : Finset (Torus3 L)) (x : Torus3 L) (E rhoE : ℝ) (J : BoundedInterval) (t : ℝ) :
    unfoldedMinorCount L (S.erase x) E rhoE J (Function.update V x t) =
      unfoldedMinorCount L (S.erase x) E rhoE J V := by
  have hmat : principalMinorMatrix L (Function.update V x t) (S.erase x) =
      principalMinorMatrix L V (S.erase x) :=
    principalMinorMatrix_update_of_notMem L V (S.erase x) x (Finset.notMem_erase x S) t
  unfold unfoldedMinorCount minorEigenvalueCount minorEigenvalues
  congr 1
  ext i
  simp [hmat]

theorem siteSpectralWeight_nonneg (L : ℕ) (V : Torus3 L → ℝ) (S : Finset (Torus3 L))
    (x i : {y : Torus3 L // y ∈ S}) :
    0 ≤ siteSpectralWeight L V S x i :=
  sq_nonneg _

theorem siteSpectralMass_nonneg (L : ℕ) (V : Torus3 L → ℝ) (S : Finset (Torus3 L))
    (x : {y : Torus3 L // y ∈ S}) (I : Set ℝ) :
    0 ≤ siteSpectralMass L V S x I := by
  unfold siteSpectralMass
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact siteSpectralWeight_nonneg L V S x i
  · exact le_rfl

theorem siteSpectralMass_le_one (L : ℕ) (V : Torus3 L → ℝ) (S : Finset (Torus3 L))
    (x : {y : Torus3 L // y ∈ S}) (I : Set ℝ) :
    siteSpectralMass L V S x I ≤ 1 := by
  have hle : siteSpectralMass L V S x I ≤ siteSpectralMass L V S x Set.univ := by
    unfold siteSpectralMass
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Set.mem_univ, ↓reduceIte]
    split_ifs
    · exact le_rfl
    · exact siteSpectralWeight_nonneg L V S x i
  have huniv : siteSpectralMass L V S x Set.univ = 1 := by
    unfold siteSpectralMass siteSpectralWeight
    simp only [Set.mem_univ, ↓reduceIte]
    let b := (principalMinorMatrix_isHermitian L V S).eigenvectorBasis
    let e : EuclideanSpace ℝ {y : Torus3 L // y ∈ S} :=
      EuclideanSpace.single x (1 : ℝ)
    have hparse := b.sum_sq_norm_inner_right e
    have hnorm : ‖e‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e, PiLp.single_apply]
    have hterm : ∀ i : {y : Torus3 L // y ∈ S},
        ‖@inner ℝ _ _ (b i) e‖ ^ 2 = (b i x) ^ 2 := by
      intro i
      rw [Real.norm_eq_abs, sq_abs]
      have hinner : @inner ℝ _ _ (b i) e = b i x := by
        simp [e, EuclideanSpace.inner_single_right]
      rw [hinner]
    simp_rw [hterm] at hparse
    linarith
  linarith

/-! #### 2. Coordinate-Split Fubini for Product Measures on `Torus3 L → ℝ` -/

/-- Measurable equivalence splitting a configuration `V : ι → ℝ` into its value `V x` at a
single site `x` and its restriction to `{y : ι // y ≠ x}`. -/
def siteSplitEquiv {ι : Type*} [DecidableEq ι] (x : ι) :
    (ι → ℝ) ≃ᵐ ℝ × ({y : ι // y ≠ x} → ℝ) where
  toFun V := (V x, fun y => V y.1)
  invFun p y := if h : y = x then p.1 else p.2 ⟨y, h⟩
  left_inv V := by
    funext y
    by_cases h : y = x
    · subst h; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨t, W⟩
    refine Prod.ext (by simp) ?_
    funext y
    dsimp only
    exact dif_neg y.2
  measurable_toFun :=
    (measurable_pi_apply x).prodMk (Measurable.of_eval fun y => measurable_pi_apply y.1)
  measurable_invFun := by
    refine Measurable.of_eval fun y => ?_
    change Measurable fun p : ℝ × ({y : ι // y ≠ x} → ℝ) => if h : y = x then p.1 else p.2 ⟨y, h⟩
    by_cases h : y = x
    · simp only [h, ↓reduceDIte]
      exact measurable_fst
    · simp only [h, ↓reduceDIte]
      exact (measurable_pi_apply (⟨y, h⟩ : {z : ι // z ≠ x})).comp measurable_snd

theorem siteSplitEquiv_symm_eq_update {ι : Type*} [DecidableEq ι] (x : ι)
    (t : ℝ) (W : {y : ι // y ≠ x} → ℝ) :
    (siteSplitEquiv x).symm (t, W) =
      Function.update ((siteSplitEquiv x).symm (0, W)) x t := by
  funext y
  by_cases h : y = x
  · subst h; simp [siteSplitEquiv]
  · simp [siteSplitEquiv, h]

theorem measurePreserving_siteSplitEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)] (x : ι) :
    MeasurePreserving (siteSplitEquiv x) (Measure.pi μ)
      ((μ x).prod (Measure.pi fun y : {y : ι // y ≠ x} => μ y.1)) := by
  set e := (siteSplitEquiv x).symm
  refine MeasurePreserving.symm e ?_
  refine ⟨e.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [e.map_apply]
  have hpre : e ⁻¹' (Set.univ.pi s) =
      (s x) ×ˢ (Set.univ.pi fun y : {y : ι // y ≠ x} => s y.1) := by
    ext ⟨t, W⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
      e, siteSplitEquiv, MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk]
    constructor
    · intro h
      refine ⟨by simpa using h x, fun y => ?_⟩
      simpa [y.2] using h y.1
    · rintro ⟨hx, hW⟩ y
      by_cases hy : y = x
      · subst hy; simpa using hx
      · simpa [hy] using hW ⟨y, hy⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hprod : (∏ i : ι, μ i (s i)) =
      μ x (s x) * ∏ y : {y : ι // y ≠ x}, μ y.1 (s y.1) := by
    rw [← Fintype.prod_eq_mul_prod_subtype_ne (fun i => μ i (s i)) x]
  exact hprod.symm

/-- Fubini/Tonelli single-site split identity for Lebesgue integrals against a product measure
`Measure.pi μ`. -/
theorem lintegral_pi_split_site {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)] (x : ι)
    (F : (ι → ℝ) → ℝ≥0∞) (hF : AEMeasurable F (Measure.pi μ)) :
    (∫⁻ V, F V ∂(Measure.pi μ)) =
      ∫⁻ W, (∫⁻ t, F (Function.update ((siteSplitEquiv x).symm (0, W)) x t) ∂(μ x))
        ∂(Measure.pi fun y : {y : ι // y ≠ x} => μ y.1) := by
  have hmp := measurePreserving_siteSplitEquiv μ x
  have h1 : (∫⁻ V, F V ∂(Measure.pi μ)) =
      ∫⁻ p, F ((siteSplitEquiv x).symm p)
        ∂((μ x).prod (Measure.pi fun y : {y : ι // y ≠ x} => μ y.1)) := by
    rw [← hmp.symm.lintegral_comp_emb (siteSplitEquiv x).symm.measurableEmbedding]
  rw [h1]
  have hFcomp : AEMeasurable (fun p => F ((siteSplitEquiv x).symm p))
      ((μ x).prod (Measure.pi fun y : {y : ι // y ≠ x} => μ y.1)) :=
    hF.comp_quasiMeasurePreserving hmp.symm.quasiMeasurePreserving
  rw [MeasureTheory.lintegral_prod_symm _ hFcomp]
  refine MeasureTheory.lintegral_congr fun W => ?_
  refine MeasureTheory.lintegral_congr fun t => ?_
  rw [siteSplitEquiv_symm_eq_update]

/-! #### 3. Measurability of Resolvent, Spectral Mass, and Unfolded Counts -/

theorem continuous_minorResolvent_entry (L : ℕ) (S : Finset (Torus3 L))
    (z : ℂ) (hz : 0 < z.im) (x y : {a : Torus3 L // a ∈ S}) :
    Continuous (fun V : Torus3 L → ℝ => minorResolvent L V S z x y) := by
  let A : (Torus3 L → ℝ) → Matrix {a : Torus3 L // a ∈ S} {a : Torus3 L // a ∈ S} ℂ :=
    fun V => complexMinor L V S - z • (1 : Matrix {a : Torus3 L // a ∈ S} {a : Torus3 L // a ∈ S} ℂ)
  have hA_cont : Continuous A := by
    refine Continuous.sub ?_ continuous_const
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [complexMinor, Matrix.map_apply, principalMinorMatrix, Matrix.submatrix_apply,
      andersonMatrix, Matrix.add_apply, Matrix.diagonal_apply]
    refine Complex.continuous_ofReal.comp ?_
    refine continuous_const.add ?_
    by_cases hij : i.1 = j.1
    · simp only [hij, ↓reduceIte]
      exact continuous_apply j.1
    · simp only [hij, ↓reduceIte]
      exact continuous_const
  have hdet_ne : ∀ V : Torus3 L → ℝ, (A V).det ≠ 0 := by
    intro V hdet
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hdot : ∑ i, star (v i) * (A V).mulVec v i = 0 := by
      simp [hv_zero]
    have hHerm : (complexMinor L V S).IsHermitian := by
      ext i j
      have hsymm := congr_fun (congr_fun (principalMinorMatrix_isHermitian L V S) i) j
      simp only [Matrix.conjTranspose_apply, complexMinor, Matrix.map_apply, Complex.star_def,
        Complex.conj_ofReal] at hsymm ⊢
      exact congrArg Complex.ofReal hsymm
    have hquad_real : (∑ i, star (v i) * (complexMinor L V S).mulVec v i).im = 0 := by
      have hconj : star (∑ i, star (v i) * (complexMinor L V S).mulVec v i) =
          ∑ i, star (v i) * (complexMinor L V S).mulVec v i := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, star_sum, star_mul', star_star]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hij : star (complexMinor L V S j i) = complexMinor L V S i j := by
          simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hHerm i) j
        rw [hij]; ring
      have him := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at him
      have heq : (∑ i, (starRingEnd ℂ) (v i) * (complexMinor L V S).mulVec v i).im =
          (∑ i, star (v i) * (complexMinor L V S).mulVec v i).im := rfl
      linarith
    have hsplit : (∑ i, star (v i) * (A V).mulVec v i) =
        (∑ i, star (v i) * (complexMinor L V S).mulVec v i) -
        z * ∑ i, star (v i) * v i := by
      have hsmul : ∀ i, (z • (1 : Matrix {a : Torus3 L // a ∈ S} {a : Torus3 L // a ∈ S} ℂ)).mulVec v i = z * v i := by
        intro i
        rw [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
      simp only [A, Matrix.sub_mulVec, Pi.sub_apply, hsmul, mul_sub, Finset.sum_sub_distrib,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit] at hdot
    have him := congrArg Complex.im hdot
    have hnorm_real : (∑ i, star (v i) * v i) = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
    rw [hnorm_real, Complex.sub_im, hquad_real, zero_sub, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Complex.zero_im] at him
    have hnorm_pos : 0 < ∑ i, ‖v i‖ ^ 2 := by
      have hne : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv_ne
      rcases hne with ⟨i₀, hi₀⟩
      exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ _, by positivity⟩
    nlinarith
  have hinv_cont : Continuous (fun V => (A V)⁻¹) := by
    have hrew : (fun V => (A V)⁻¹) = fun V => ((A V).det)⁻¹ • (A V).adjugate := by
      funext V
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hrew]
    exact ((hA_cont.matrix_det).inv₀ hdet_ne).smul hA_cont.matrix_adjugate
  exact (continuous_apply y).comp ((continuous_apply x).comp hinv_cont)

theorem measurable_siteSpectralMass_singleton (L : ℕ) [NeZero L] (S : Finset (Torus3 L))
    (x : {a : Torus3 L // a ∈ S}) (c : ℝ) :
    Measurable (fun V : Torus3 L → ℝ => siteSpectralMass L V S x ({c} : Set ℝ)) := by
  let yn : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  let f : ℕ → (Torus3 L → ℝ) → ℝ := fun n V =>
    yn n * ((minorResolvent L V S ((c : ℂ) + (yn n : ℂ) * Complex.I)) x x).im
  have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n => by
    have hy : (0 : ℝ) < yn n := by dsimp [yn]; positivity
    have hz : 0 < ((c : ℂ) + (yn n : ℂ) * Complex.I).im := by simp [hy]
    exact (continuous_const.mul
      (Complex.continuous_im.comp (continuous_minorResolvent_entry L S _ hz x x))).measurable
  refine measurable_of_tendsto_metrizable hf_meas (tendsto_pi_nhds.mpr fun V => ?_)
  have hterm : ∀ n : ℕ, f n V =
      ∑ i : {a : Torus3 L // a ∈ S},
        siteSpectralWeight L V S x i *
          ((yn n) ^ 2 / ((minorEigenvalues L V S i - c) ^ 2 + (yn n) ^ 2)) := by
    intro n
    have hy : (0 : ℝ) < yn n := by dsimp [yn]; positivity
    dsimp only [f]
    rw [minorResolvent_diag_im_spectral L V S x c (yn n) hy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hterm]
  unfold siteSpectralMass
  refine tendsto_finsetSum _ fun i _ => ?_
  by_cases hi : minorEigenvalues L V S i ∈ ({c} : Set ℝ)
  · simp only [hi, ↓reduceIte]
    have hEq : minorEigenvalues L V S i = c := Set.mem_singleton_iff.mp hi
    have hconst : ∀ n : ℕ,
        siteSpectralWeight L V S x i *
          ((yn n) ^ 2 / ((minorEigenvalues L V S i - c) ^ 2 + (yn n) ^ 2)) =
        siteSpectralWeight L V S x i := by
      intro n
      have hpos : (0 : ℝ) < (yn n) ^ 2 := by dsimp [yn]; positivity
      rw [hEq, sub_self, zero_pow two_ne_zero, zero_add, div_self (ne_of_gt hpos), mul_one]
    simp_rw [hconst]
    exact tendsto_const_nhds
  · simp only [hi, ↓reduceIte]
    have hne : minorEigenvalues L V S i - c ≠ 0 := sub_ne_zero.mpr (Set.mem_singleton_iff.not.mp hi)
    have hlim0 : Filter.Tendsto yn Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hnum : Filter.Tendsto (fun n : ℕ => (yn n) ^ 2) Filter.atTop (nhds 0) := by
      simpa using hlim0.pow 2
    have hden : Filter.Tendsto (fun n : ℕ => (minorEigenvalues L V S i - c) ^ 2 + (yn n) ^ 2)
        Filter.atTop (nhds ((minorEigenvalues L V S i - c) ^ 2)) := by
      simpa using tendsto_const_nhds.add hnum
    have hdiv := hnum.div hden (pow_ne_zero 2 hne)
    simpa using hdiv.const_mul (siteSpectralWeight L V S x i)

private lemma arctan_poisson_integral (lam a b y : ℝ) (hy : 0 < y) :
    (∫ u in a..b, y / ((lam - u) ^ 2 + y ^ 2)) =
      Real.arctan ((b - lam) / y) - Real.arctan ((a - lam) / y) := by
  have hderiv : ∀ u : ℝ,
      HasDerivAt (fun t : ℝ => Real.arctan ((t - lam) / y)) (y / ((lam - u) ^ 2 + y ^ 2)) u := by
    intro u
    have hlin : HasDerivAt (fun t : ℝ => (t - lam) / y) (1 / y) u := by
      simpa using ((hasDerivAt_id u).sub_const lam).div_const y
    have hcomp : HasDerivAt (fun t : ℝ => Real.arctan ((t - lam) / y))
        ((1 + ((u - lam) / y) ^ 2)⁻¹ * (1 / y)) u := by
      simpa [Function.comp_def] using (Real.hasDerivAt_arctan ((u - lam) / y)).comp u hlin
    have hval : (1 + ((u - lam) / y) ^ 2)⁻¹ * (1 / y) = y / ((lam - u) ^ 2 + y ^ 2) := by
      have hy0 : y ≠ 0 := ne_of_gt hy
      have hden : (lam - u) ^ 2 + y ^ 2 ≠ 0 := by positivity
      have hden2 : 1 + ((u - lam) / y) ^ 2 ≠ 0 := by positivity
      field_simp [hy0, hden, hden2]
      ring
    rwa [hval] at hcomp
  have hcont : Continuous (fun u : ℝ => y / ((lam - u) ^ 2 + y ^ 2)) :=
    continuous_const.div
      (((continuous_const.sub continuous_id).pow 2).add continuous_const)
      (fun u => by positivity)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
    (hcont.intervalIntegrable a b)

theorem measurable_siteSpectralMass_Ioo (L : ℕ) [NeZero L] (S : Finset (Torus3 L))
    (x : {a : Torus3 L // a ∈ S}) (a b : ℝ) :
    Measurable (fun V : Torus3 L → ℝ => siteSpectralMass L V S x (Set.Ioo a b)) := by
  by_cases hab : a < b
  · let yn : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
    let F : ℕ → (Torus3 L → ℝ) → ℝ := fun n V =>
      Real.pi⁻¹ *
        (∫ u in a..b,
          ((minorResolvent L V S ((u : ℂ) + (yn n : ℂ) * Complex.I)) x x).im)
    have hF_meas : ∀ n : ℕ, Measurable (F n) := fun n => by
      have hy : (0 : ℝ) < yn n := by dsimp [yn]; positivity
      have hcont : Continuous (F n) := by
        refine continuous_const.mul ?_
        rw [continuous_iff_seqContinuous]
        intro Vseq V₀ hVseq
        have hdom : ∀ m : ℕ, ∀ u ∈ Set.uIoc a b,
            ‖((minorResolvent L (Vseq m) S ((u : ℂ) + (yn n : ℂ) * Complex.I)) x x).im‖ ≤
              ((n : ℝ) + 1) := by
          intro m u _
          rw [minorResolvent_diag_im_spectral L (Vseq m) S x u (yn n) hy]
          have hnn : 0 ≤ ∑ i : {a : Torus3 L // a ∈ S},
              siteSpectralWeight L (Vseq m) S x i *
                (yn n / ((minorEigenvalues L (Vseq m) S i - u) ^ 2 + (yn n) ^ 2)) :=
            Finset.sum_nonneg fun i _ => mul_nonneg (siteSpectralWeight_nonneg _ _ _ _ _) (by positivity)
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          have hle_sum :
              (∑ i : {a : Torus3 L // a ∈ S},
                siteSpectralWeight L (Vseq m) S x i *
                  (yn n / ((minorEigenvalues L (Vseq m) S i - u) ^ 2 + (yn n) ^ 2))) ≤
              ∑ i : {a : Torus3 L // a ∈ S}, siteSpectralWeight L (Vseq m) S x i * ((n : ℝ) + 1) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (siteSpectralWeight_nonneg _ _ _ _ _)
            have h1 : (yn n) ^ 2 ≤ (minorEigenvalues L (Vseq m) S i - u) ^ 2 + (yn n) ^ 2 :=
              le_add_of_nonneg_left (sq_nonneg _)
            have h2 : yn n / ((minorEigenvalues L (Vseq m) S i - u) ^ 2 + (yn n) ^ 2) ≤
                yn n / ((yn n) ^ 2) :=
              div_le_div_of_nonneg_left hy.le (by positivity) h1
            have h3 : yn n / ((yn n) ^ 2) = (n : ℝ) + 1 := by
              dsimp [yn]
              have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
              field_simp [hne]
            linarith
          rw [← Finset.sum_mul] at hle_sum
          have hsum1 : ∑ i : {a : Torus3 L // a ∈ S}, siteSpectralWeight L (Vseq m) S x i ≤ 1 := by
            have := siteSpectralMass_le_one L (Vseq m) S x Set.univ
            simpa [siteSpectralMass] using this
          nlinarith
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ => (n : ℝ) + 1) ?_ ?_ (intervalIntegrable_const) ?_
        · refine Filter.Eventually.of_forall fun m => ?_
          have hcu : Continuous (fun u : ℝ =>
              ((minorResolvent L (Vseq m) S ((u : ℂ) + (yn n : ℂ) * Complex.I)) x x).im) := by
            have hrew : (fun u : ℝ =>
                ((minorResolvent L (Vseq m) S ((u : ℂ) + (yn n : ℂ) * Complex.I)) x x).im) =
                fun u : ℝ => ∑ i : {a : Torus3 L // a ∈ S},
                  siteSpectralWeight L (Vseq m) S x i *
                    (yn n / ((minorEigenvalues L (Vseq m) S i - u) ^ 2 + (yn n) ^ 2)) := by
              funext u
              exact minorResolvent_diag_im_spectral L (Vseq m) S x u (yn n) hy
            rw [hrew]
            exact continuous_finsetSum _ fun i _ =>
              continuous_const.mul (continuous_const.div
                (((continuous_const.sub continuous_id).pow 2).add continuous_const)
                (fun _ => by positivity))
          exact hcu.aestronglyMeasurable
        · exact Filter.Eventually.of_forall fun m => Filter.Eventually.of_forall (hdom m)
        · refine Filter.Eventually.of_forall fun u _ => ?_
          have hz : 0 < ((u : ℂ) + (yn n : ℂ) * Complex.I).im := by simp [hy]
          exact ((Complex.continuous_im.comp (continuous_minorResolvent_entry L S _ hz x x)).tendsto V₀).comp hVseq
      exact hcont.measurable
    have hF_lim : Measurable (fun V : Torus3 L → ℝ =>
        siteSpectralMass L V S x (Set.Ioo a b) +
          (1 / 2 : ℝ) * siteSpectralMass L V S x ({a} : Set ℝ) +
          (1 / 2 : ℝ) * siteSpectralMass L V S x ({b} : Set ℝ)) := by
      refine measurable_of_tendsto_metrizable hF_meas (tendsto_pi_nhds.mpr fun V => ?_)
      have hFeq : ∀ n : ℕ, F n V =
          ∑ i : {a : Torus3 L // a ∈ S},
            siteSpectralWeight L V S x i *
              (Real.pi⁻¹ * (Real.arctan ((b - minorEigenvalues L V S i) * ((n : ℝ) + 1)) -
                Real.arctan ((a - minorEigenvalues L V S i) * ((n : ℝ) + 1)))) := by
        intro n
        have hy : (0 : ℝ) < yn n := by dsimp [yn]; positivity
        dsimp only [F]
        have hint : (∫ u in a..b,
            ((minorResolvent L V S ((u : ℂ) + (yn n : ℂ) * Complex.I)) x x).im) =
            ∑ i : {a : Torus3 L // a ∈ S},
              siteSpectralWeight L V S x i *
                (∫ u in a..b, yn n / ((minorEigenvalues L V S i - u) ^ 2 + (yn n) ^ 2)) := by
          have hrew : (fun u : ℝ =>
              ((minorResolvent L V S ((u : ℂ) + (yn n : ℂ) * Complex.I)) x x).im) =
              fun u : ℝ => ∑ i : {a : Torus3 L // a ∈ S},
                siteSpectralWeight L V S x i *
                  (yn n / ((minorEigenvalues L V S i - u) ^ 2 + (yn n) ^ 2)) := by
            funext u
            exact minorResolvent_diag_im_spectral L V S x u (yn n) hy
          rw [hrew, intervalIntegral.integral_finsetSum]
          · refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
          · intro i _
            exact (continuous_const.mul (continuous_const.div
              (((continuous_const.sub continuous_id).pow 2).add continuous_const)
              (fun _ => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hy 2))))).intervalIntegrable a b
        rw [hint, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [arctan_poisson_integral (minorEigenvalues L V S i) a b (yn n) hy]
        dsimp only [yn]
        rw [div_inv_eq_mul, div_inv_eq_mul]
        ring
      simp_rw [hFeq]
      have hrhs :
          siteSpectralMass L V S x (Set.Ioo a b) +
            (1 / 2 : ℝ) * siteSpectralMass L V S x ({a} : Set ℝ) +
            (1 / 2 : ℝ) * siteSpectralMass L V S x ({b} : Set ℝ) =
          ∑ i : {a : Torus3 L // a ∈ S},
            siteSpectralWeight L V S x i *
              ((if minorEigenvalues L V S i ∈ Set.Ioo a b then (1 : ℝ) else 0) +
               (1 / 2 : ℝ) * (if minorEigenvalues L V S i = a then (1 : ℝ) else 0) +
               (1 / 2 : ℝ) * (if minorEigenvalues L V S i = b then (1 : ℝ) else 0)) := by
        unfold siteSpectralMass
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Set.mem_singleton_iff]
        split_ifs <;> ring
      rw [hrhs]
      refine tendsto_finsetSum _ fun i _ => Filter.Tendsto.const_mul _ ?_
      set ev := minorEigenvalues L V S i
      have htn : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have harctan_pos : ∀ c : ℝ, 0 < c →
          Filter.Tendsto (fun n : ℕ => Real.arctan (c * ((n : ℝ) + 1))) Filter.atTop (nhds (Real.pi / 2)) :=
        fun c hc => (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
          (Filter.Tendsto.const_mul_atTop hc htn)
      have harctan_neg : ∀ c : ℝ, c < 0 →
          Filter.Tendsto (fun n : ℕ => Real.arctan (c * ((n : ℝ) + 1))) Filter.atTop (nhds (-(Real.pi / 2))) :=
        fun c hc => (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
          (Filter.Tendsto.const_mul_atTop_of_neg hc htn)
      by_cases hlt1 : ev < a
      · have hnot : ev ∉ Set.Ioo a b := fun h => not_lt.mpr (le_of_lt h.1) hlt1
        have hnea : ev ≠ a := ne_of_lt hlt1
        have hneb : ev ≠ b := ne_of_lt (lt_trans hlt1 hab)
        simp only [hnot, hnea, hneb, ↓reduceIte, mul_zero, add_zero]
        have h1 := harctan_pos (b - ev) (by linarith)
        have h2 := harctan_pos (a - ev) (by linarith)
        simpa using (h1.sub h2).const_mul Real.pi⁻¹
      · by_cases heqa : ev = a
        · have hnot : ev ∉ Set.Ioo a b := by simp [heqa]
          have hneb : ev ≠ b := by linarith
          have h1 := harctan_pos (b - a) (by linarith)
          have h2 : Filter.Tendsto (fun n : ℕ => Real.arctan ((a - a) * ((n : ℝ) + 1)))
              Filter.atTop (nhds 0) := by simp
          have hlim := (h1.sub h2).const_mul Real.pi⁻¹
          have hval : Real.pi⁻¹ * (Real.pi / 2 - 0) = 1 / 2 := by
            field_simp [Real.pi_ne_zero]; ring
          rw [hval] at hlim
          have hrhs_val : ((if ev ∈ Set.Ioo a b then (1 : ℝ) else 0) +
              (1 / 2 : ℝ) * (if ev = a then (1 : ℝ) else 0) +
              (1 / 2 : ℝ) * (if ev = b then (1 : ℝ) else 0)) = 1 / 2 := by
            simp [heqa, ne_of_lt hab]
          change Filter.Tendsto (fun n : ℕ =>
              Real.pi⁻¹ * (Real.arctan ((b - ev) * ((n : ℝ) + 1)) - Real.arctan ((a - ev) * ((n : ℝ) + 1))))
            Filter.atTop (nhds _)
          rw [hrhs_val, heqa]
          exact hlim
        · have hgta : a < ev := lt_of_le_of_ne (not_lt.mp hlt1) (Ne.symm heqa)
          by_cases hltb : ev < b
          · have hmem : ev ∈ Set.Ioo a b := ⟨hgta, hltb⟩
            have hneb : ev ≠ b := ne_of_lt hltb
            have h1 := harctan_pos (b - ev) (by linarith)
            have h2 := harctan_neg (a - ev) (by linarith)
            have hlim := (h1.sub h2).const_mul Real.pi⁻¹
            have hval : Real.pi⁻¹ * (Real.pi / 2 - -(Real.pi / 2)) = 1 := by
              field_simp [Real.pi_ne_zero]; ring
            rw [hval] at hlim
            have hrhs_val : ((if ev ∈ Set.Ioo a b then (1 : ℝ) else 0) +
                (1 / 2 : ℝ) * (if ev = a then (1 : ℝ) else 0) +
                (1 / 2 : ℝ) * (if ev = b then (1 : ℝ) else 0)) = 1 := by
              simp [hmem, heqa, hneb]
            change Filter.Tendsto (fun n : ℕ =>
                Real.pi⁻¹ * (Real.arctan ((b - ev) * ((n : ℝ) + 1)) - Real.arctan ((a - ev) * ((n : ℝ) + 1))))
              Filter.atTop (nhds _)
            rw [hrhs_val]
            exact hlim
          · by_cases heqb : ev = b
            · have hnot : ev ∉ Set.Ioo a b := by simp [heqb]
              have h1 : Filter.Tendsto (fun n : ℕ => Real.arctan ((b - b) * ((n : ℝ) + 1)))
                  Filter.atTop (nhds 0) := by simp
              have h2 := harctan_neg (a - b) (by linarith)
              have hlim := (h1.sub h2).const_mul Real.pi⁻¹
              have hval : Real.pi⁻¹ * (0 - -(Real.pi / 2)) = 1 / 2 := by
                field_simp [Real.pi_ne_zero]; ring
              rw [hval] at hlim
              have hrhs_val : ((if ev ∈ Set.Ioo a b then (1 : ℝ) else 0) +
                  (1 / 2 : ℝ) * (if ev = a then (1 : ℝ) else 0) +
                  (1 / 2 : ℝ) * (if ev = b then (1 : ℝ) else 0)) = 1 / 2 := by
                simp [heqb, ne_of_gt hab]
              change Filter.Tendsto (fun n : ℕ =>
                  Real.pi⁻¹ * (Real.arctan ((b - ev) * ((n : ℝ) + 1)) - Real.arctan ((a - ev) * ((n : ℝ) + 1))))
                Filter.atTop (nhds _)
              rw [hrhs_val, heqb]
              exact hlim
            · have hgtb : b < ev := lt_of_le_of_ne (not_lt.mp hltb) (Ne.symm heqb)
              have hnot : ev ∉ Set.Ioo a b := fun h => not_lt.mpr (le_of_lt h.2) hgtb
              simp only [hnot, heqa, heqb, ↓reduceIte, mul_zero, add_zero]
              have h1 := harctan_neg (b - ev) (by linarith)
              have h2 := harctan_neg (a - ev) (by linarith)
              simpa using (h1.sub h2).const_mul Real.pi⁻¹
    have heq : (fun V : Torus3 L → ℝ => siteSpectralMass L V S x (Set.Ioo a b)) =
        fun V => (siteSpectralMass L V S x (Set.Ioo a b) +
          (1 / 2 : ℝ) * siteSpectralMass L V S x ({a} : Set ℝ) +
          (1 / 2 : ℝ) * siteSpectralMass L V S x ({b} : Set ℝ)) -
          (1 / 2 : ℝ) * siteSpectralMass L V S x ({a} : Set ℝ) -
          (1 / 2 : ℝ) * siteSpectralMass L V S x ({b} : Set ℝ) := by
      funext V; ring
    rw [heq]
    exact (hF_lim.sub ((measurable_siteSpectralMass_singleton L S x a).const_mul _)).sub
      ((measurable_siteSpectralMass_singleton L S x b).const_mul _)
  · have hempty : Set.Ioo a b = ∅ := Set.Ioo_eq_empty hab
    rw [hempty]
    have hzero : (fun V : Torus3 L → ℝ => siteSpectralMass L V S x ∅) = fun _ => 0 := by
      funext V; simp [siteSpectralMass]
    rw [hzero]
    exact measurable_const

theorem siteSpectralMass_disjoint_union (L : ℕ) (V : Torus3 L → ℝ) (S : Finset (Torus3 L))
    (x : {a : Torus3 L // a ∈ S}) (A B : Set ℝ) (hdisj : Disjoint A B) :
    siteSpectralMass L V S x (A ∪ B) =
      siteSpectralMass L V S x A + siteSpectralMass L V S x B := by
  unfold siteSpectralMass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hA : minorEigenvalues L V S i ∈ A
  · have hnotB : minorEigenvalues L V S i ∉ B := Set.disjoint_left.mp hdisj hA
    simp [Set.mem_union, hA, hnotB]
  · by_cases hB : minorEigenvalues L V S i ∈ B
    · simp [Set.mem_union, hA, hB]
    · simp [Set.mem_union, hA, hB]

theorem measurable_siteSpectralMass_interval (L : ℕ) [NeZero L] (S : Finset (Torus3 L))
    (x : {a : Torus3 L // a ∈ S}) (J : BoundedInterval) :
    Measurable (fun V : Torus3 L → ℝ => siteSpectralMass L V S x J.toSet) := by
  by_cases hab : J.a = J.b
  · rcases J with ⟨a, b, hle, lc, rc⟩
    dsimp only at hab
    subst hab
    cases lc <;> cases rc
    · have h : ({t : ℝ | a < t ∧ t < a} : Set ℝ) = ∅ := by ext t; simp; intro h1; linarith
      have hfun : (fun V => siteSpectralMass L V S x {t : ℝ | a < t ∧ t < a}) = fun _ => 0 := by
        funext V; rw [h]; simp [siteSpectralMass]
      simp [BoundedInterval.toSet, hfun]
    · have h : ({t : ℝ | a < t ∧ t ≤ a} : Set ℝ) = ∅ := by ext t; simp
      have hfun : (fun V => siteSpectralMass L V S x {t : ℝ | a < t ∧ t ≤ a}) = fun _ => 0 := by
        funext V; rw [h]; simp [siteSpectralMass]
      simp [BoundedInterval.toSet, hfun]
    · have h : ({t : ℝ | a ≤ t ∧ t < a} : Set ℝ) = ∅ := by ext t; simp
      have hfun : (fun V => siteSpectralMass L V S x {t : ℝ | a ≤ t ∧ t < a}) = fun _ => 0 := by
        funext V; rw [h]; simp [siteSpectralMass]
      simp [BoundedInterval.toSet, hfun]
    · have h : ({t : ℝ | a ≤ t ∧ t ≤ a} : Set ℝ) = {a} := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun ht => by rw [ht]; exact ⟨le_rfl, le_rfl⟩⟩
      simpa [BoundedInterval.toSet, h] using measurable_siteSpectralMass_singleton L S x a
  · have hlt : J.a < J.b := lt_of_le_of_ne J.hab hab
    rcases J with ⟨a, b, hle, lc, rc⟩
    dsimp only at hlt
    cases lc <;> cases rc
    · simpa [BoundedInterval.toSet, Set.Ioo] using measurable_siteSpectralMass_Ioo L S x a b
    · have hset : ({t : ℝ | a < t ∧ t ≤ b} : Set ℝ) = Set.Ioo a b ∪ {b} := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2⟩; rcases lt_or_eq_of_le h2 with h2' | rfl; exact Or.inl ⟨h1, h2'⟩; exact Or.inr rfl
        · rintro (⟨h1, h2⟩ | rfl); exact ⟨h1, le_of_lt h2⟩; exact ⟨hlt, le_rfl⟩
      have hdisj : Disjoint (Set.Ioo a b) ({b} : Set ℝ) := by
        rw [Set.disjoint_singleton_right]; simp
      have hfun : (fun V => siteSpectralMass L V S x ({t : ℝ | a < t ∧ t ≤ b})) =
          fun V => siteSpectralMass L V S x (Set.Ioo a b) + siteSpectralMass L V S x ({b} : Set ℝ) := by
        funext V; rw [hset, siteSpectralMass_disjoint_union _ _ _ _ _ _ hdisj]
      change Measurable (fun V => siteSpectralMass L V S x ({t : ℝ | a < t ∧ t ≤ b}))
      rw [hfun]
      exact (measurable_siteSpectralMass_Ioo L S x a b).add (measurable_siteSpectralMass_singleton L S x b)
    · have hset : ({t : ℝ | a ≤ t ∧ t < b} : Set ℝ) = Set.Ioo a b ∪ {a} := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2⟩; rcases lt_or_eq_of_le h1 with h1' | rfl; exact Or.inl ⟨h1', h2⟩; exact Or.inr rfl
        · rintro (⟨h1, h2⟩ | rfl); exact ⟨le_of_lt h1, h2⟩; exact ⟨le_rfl, hlt⟩
      have hdisj : Disjoint (Set.Ioo a b) ({a} : Set ℝ) := by
        rw [Set.disjoint_singleton_right]; simp
      have hfun : (fun V => siteSpectralMass L V S x ({t : ℝ | a ≤ t ∧ t < b})) =
          fun V => siteSpectralMass L V S x (Set.Ioo a b) + siteSpectralMass L V S x ({a} : Set ℝ) := by
        funext V; rw [hset, siteSpectralMass_disjoint_union _ _ _ _ _ _ hdisj]
      change Measurable (fun V => siteSpectralMass L V S x ({t : ℝ | a ≤ t ∧ t < b}))
      rw [hfun]
      exact (measurable_siteSpectralMass_Ioo L S x a b).add (measurable_siteSpectralMass_singleton L S x a)
    · have hset : ({t : ℝ | a ≤ t ∧ t ≤ b} : Set ℝ) = (Set.Ioo a b ∪ {a}) ∪ {b} := by
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2⟩
          rcases lt_or_eq_of_le h1 with h1' | rfl
          · rcases lt_or_eq_of_le h2 with h2' | rfl
            · exact Or.inl (Or.inl ⟨h1', h2'⟩)
            · exact Or.inr rfl
          · exact Or.inl (Or.inr rfl)
        · rintro ((⟨h1, h2⟩ | rfl) | rfl)
          · exact ⟨le_of_lt h1, le_of_lt h2⟩
          · exact ⟨le_rfl, le_of_lt hlt⟩
          · exact ⟨le_of_lt hlt, le_rfl⟩
      have hdisj1 : Disjoint (Set.Ioo a b) ({a} : Set ℝ) := by
        rw [Set.disjoint_singleton_right]; simp
      have hdisj2 : Disjoint (Set.Ioo a b ∪ {a}) ({b} : Set ℝ) := by
        rw [Set.disjoint_singleton_right]; simp [ne_of_gt hlt]
      have hfun : (fun V => siteSpectralMass L V S x ({t : ℝ | a ≤ t ∧ t ≤ b})) =
          fun V => (siteSpectralMass L V S x (Set.Ioo a b) + siteSpectralMass L V S x ({a} : Set ℝ)) +
            siteSpectralMass L V S x ({b} : Set ℝ) := by
        funext V
        rw [hset, siteSpectralMass_disjoint_union _ _ _ _ _ _ hdisj2,
          siteSpectralMass_disjoint_union _ _ _ _ _ _ hdisj1]
      change Measurable (fun V => siteSpectralMass L V S x ({t : ℝ | a ≤ t ∧ t ≤ b}))
      rw [hfun]
      exact ((measurable_siteSpectralMass_Ioo L S x a b).add
          (measurable_siteSpectralMass_singleton L S x a)).add
          (measurable_siteSpectralMass_singleton L S x b)

/-- Unscaled interval `E + J / (N ρ_E)` corresponding to a bounded unfolded interval `J`. -/
noncomputable def unscaledInterval (L : ℕ) [NeZero L] (E rhoE : ℝ) (hrho : 0 < rhoE)
    (J : BoundedInterval) : BoundedInterval where
  a := E + J.a / ((torusSites L : ℝ) * rhoE)
  b := E + J.b / ((torusSites L : ℝ) * rhoE)
  hab := by
    have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    have hNrho : 0 < (torusSites L : ℝ) * rhoE := by
      have : (0 : ℝ) < (torusSites L : ℝ) := by
        simp only [torusSites]; exact_mod_cast pow_pos hLpos 3
      positivity
    gcongr
    exact J.hab
  leftClosed := J.leftClosed
  rightClosed := J.rightClosed

theorem unscaledInterval_toSet (L : ℕ) [NeZero L] (E rhoE : ℝ) (hrho : 0 < rhoE)
    (J : BoundedInterval) :
    (unscaledInterval L E rhoE hrho J).toSet =
      {lam : ℝ | (torusSites L : ℝ) * rhoE * (lam - E) ∈ J.toSet} := by
  have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hNrho : 0 < (torusSites L : ℝ) * rhoE := by
    have : (0 : ℝ) < (torusSites L : ℝ) := by
      simp only [torusSites]; exact_mod_cast pow_pos hLpos 3
    positivity
  rcases J with ⟨a, b, hab, lc, rc⟩
  ext lam
  simp only [unscaledInterval, BoundedInterval.toSet, Set.mem_ofPred_eq]
  have h1le : E + a / ((torusSites L : ℝ) * rhoE) ≤ lam ↔ a ≤ (torusSites L : ℝ) * rhoE * (lam - E) := by
    rw [show E + a / ((torusSites L : ℝ) * rhoE) ≤ lam ↔ a / ((torusSites L : ℝ) * rhoE) ≤ lam - E by
          constructor <;> intro h <;> linarith, div_le_iff₀' hNrho]
  have h1lt : E + a / ((torusSites L : ℝ) * rhoE) < lam ↔ a < (torusSites L : ℝ) * rhoE * (lam - E) := by
    rw [show E + a / ((torusSites L : ℝ) * rhoE) < lam ↔ a / ((torusSites L : ℝ) * rhoE) < lam - E by
          constructor <;> intro h <;> linarith, div_lt_iff₀' hNrho]
  have h2le : lam ≤ E + b / ((torusSites L : ℝ) * rhoE) ↔ (torusSites L : ℝ) * rhoE * (lam - E) ≤ b := by
    rw [show lam ≤ E + b / ((torusSites L : ℝ) * rhoE) ↔ lam - E ≤ b / ((torusSites L : ℝ) * rhoE) by
          constructor <;> intro h <;> linarith, le_div_iff₀' hNrho]
  have h2lt : lam < E + b / ((torusSites L : ℝ) * rhoE) ↔ (torusSites L : ℝ) * rhoE * (lam - E) < b := by
    rw [show lam < E + b / ((torusSites L : ℝ) * rhoE) ↔ lam - E < b / ((torusSites L : ℝ) * rhoE) by
          constructor <;> intro h <;> linarith, lt_div_iff₀' hNrho]
  cases lc <;> cases rc <;> simp only [Bool.false_eq_true, ↓reduceIte, h1le, h1lt, h2le, h2lt]

theorem measurable_siteSpectralMass_unfolded (L : ℕ) [NeZero L] (S : Finset (Torus3 L))
    (x : {a : Torus3 L // a ∈ S}) (E rhoE : ℝ) (hrho : 0 < rhoE) (J : BoundedInterval) :
    Measurable (fun V : Torus3 L → ℝ =>
      siteSpectralMass L V S x {lam : ℝ | (torusSites L : ℝ) * rhoE * (lam - E) ∈ J.toSet}) := by
  rw [← unscaledInterval_toSet L E rhoE hrho J]
  exact measurable_siteSpectralMass_interval L S x (unscaledInterval L E rhoE hrho J)

theorem measurable_unfoldedMinorCount_real (L : ℕ) [NeZero L] (S : Finset (Torus3 L))
    (E rhoE : ℝ) (hrho : 0 < rhoE) (J : BoundedInterval) :
    Measurable (fun V : Torus3 L → ℝ => (unfoldedMinorCount L S E rhoE J V : ℝ)) := by
  have hEq : (fun V : Torus3 L → ℝ => (unfoldedMinorCount L S E rhoE J V : ℝ)) =
      fun V => ∑ x : {a : Torus3 L // a ∈ S},
        siteSpectralMass L V S x {lam : ℝ | (torusSites L : ℝ) * rhoE * (lam - E) ∈ J.toSet} := by
    funext V
    exact (sum_siteSpectralMass_eq_minorEigenvalueCount L V S _).symm
  rw [hEq]
  exact Finset.measurable_sum _ fun x _ => measurable_siteSpectralMass_unfolded L S x E rhoE hrho J

theorem measurable_fallingFactorial_unfoldedMinorCount (L : ℕ) [NeZero L] (S : Finset (Torus3 L))
    (E rhoE : ℝ) (hrho : 0 < rhoE) (J : BoundedInterval) (k : ℕ) :
    Measurable (fun V : Torus3 L → ℝ =>
      (fallingFactorial (unfoldedMinorCount L S E rhoE J V) k : ℝ)) := by
  have hpoly : ∀ m : ℕ, (fallingFactorial m k : ℝ) =
      ∏ j ∈ Finset.range k, ((m : ℝ) - (j : ℝ)) := by
    intro m
    unfold fallingFactorial
    induction k with
    | zero => simp
    | succ r ih =>
      rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih]
      by_cases hmr : r ≤ m
      · rw [Nat.cast_sub hmr]; ring
      · have hzero : m.descFactorial r = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        rw [hzero] at ih
        simp only [Nat.cast_zero] at ih
        rw [← ih, mul_zero, zero_mul]
  simp_rw [hpoly]
  exact Finset.measurable_prod _ fun j _ =>
    (measurable_unfoldedMinorCount_real L S E rhoE hrho J).sub measurable_const

theorem unfoldedMinorCount_le_card (L : ℕ) (S : Finset (Torus3 L)) (E rhoE : ℝ)
    (J : BoundedInterval) (V : Torus3 L → ℝ) :
    unfoldedMinorCount L S E rhoE J V ≤ S.card := by
  classical
  unfold unfoldedMinorCount minorEigenvalueCount
  calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset {a : Torus3 L // a ∈ S}).card :=
        Finset.card_filter_le _ _
    _ = Fintype.card {a : Torus3 L // a ∈ S} := Finset.card_univ
    _ = S.card := Fintype.card_coe S

theorem fallingFactorial_le_pow (m k : ℕ) : fallingFactorial m k ≤ m ^ k := by
  unfold fallingFactorial
  induction k with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le m r) ih

theorem integrable_fallingFactorial_unfoldedMinorCount (L : ℕ) [NeZero L]
    (law : ComparisonLaw L) (S : Finset (Torus3 L)) (lam E rhoE : ℝ) (J_cut : ℕ)
    (hlam : 0 < lam) (hrho : 0 < rhoE) (J : BoundedInterval) (k : ℕ) :
    Integrable (fun V : Torus3 L → ℝ =>
      (fallingFactorial (unfoldedMinorCount L S E rhoE J V) k : ℝ))
      (comparisonProductLaw L law lam J_cut) := by
  have : IsProbabilityMeasure (comparisonProductLaw L law lam J_cut) :=
    isProbabilityMeasure_comparisonProductLaw L law lam J_cut hlam
  refine Integrable.of_bound
    (measurable_fallingFactorial_unfoldedMinorCount L S E rhoE hrho J k).aestronglyMeasurable
    ((S.card : ℝ) ^ k) (Filter.Eventually.of_forall fun V => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  have h1 : fallingFactorial (unfoldedMinorCount L S E rhoE J V) k ≤ S.card ^ k :=
    le_trans (fallingFactorial_le_pow _ k) (Nat.pow_le_pow_left (unfoldedMinorCount_le_card L S E rhoE J V) k)
  exact_mod_cast h1

/-- Full-torus eigenvalue count of `andersonEigenvalues L V` equals `unfoldedMinorCount` on
`Finset.univ`. -/
theorem card_unfoldedEigenvalues_eq_unfoldedMinorCount (L : ℕ) [NeZero L]
    (V : Torus3 L → ℝ) (E rhoE : ℝ) (J : BoundedInterval) :
    letI := Classical.decPred (fun i : Torus3 L => unfoldedEigenvalues L E rhoE V i ∈ J.toSet)
    (Finset.univ.filter fun i : Torus3 L => unfoldedEigenvalues L E rhoE V i ∈ J.toSet).card =
      unfoldedMinorCount L Finset.univ E rhoE J V := by
  classical
  let e : {x : Torus3 L // x ∈ (Finset.univ : Finset (Torus3 L))} ≃ Torus3 L :=
    Equiv.subtypeUnivEquiv (fun x => Finset.mem_univ x)
  have hmat : principalMinorMatrix L V Finset.univ =
      (andersonMatrix L V).reindex e.symm e.symm := by
    ext a b
    simp [principalMinorMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, e]
  have hchar : (principalMinorMatrix L V Finset.univ).charpoly =
      (andersonMatrix L V).charpoly := by
    rw [hmat, Matrix.charpoly_reindex]
  have hroots_prod : ∀ {α : Type} [Fintype α] (f : α → ℝ),
      (∏ i : α, (Polynomial.X - Polynomial.C (f i))).roots =
        Multiset.map f Finset.univ.val := by
    intro α _ f
    rw [Polynomial.roots_prod]
    · simp [Polynomial.roots_X_sub_C]
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero (f i)
  have hroots :
      Multiset.map (minorEigenvalues L V Finset.univ) Finset.univ.val =
      Multiset.map (andersonEigenvalues L V) Finset.univ.val := by
    have h1 := (principalMinorMatrix_isHermitian L V Finset.univ).charpoly_eq
    have h2 := (andersonMatrix_isHermitian L V).charpoly_eq
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h1 h2
    have hroots_eq := congrArg Polynomial.roots hchar
    rw [h1, h2] at hroots_eq
    rw [← hroots_prod (minorEigenvalues L V Finset.univ), ← hroots_prod (andersonEigenvalues L V)]
    exact hroots_eq
  let P : ℝ → Prop := fun lam => (torusSites L : ℝ) * rhoE * (lam - E) ∈ J.toSet
  have hfilt := congrArg (fun s : Multiset ℝ => (s.filter P).card) hroots
  simp only [Multiset.filter_map, Multiset.card_map, Function.comp_def, P] at hfilt
  unfold unfoldedMinorCount minorEigenvalueCount unfoldedEigenvalues
  simpa only [Finset.card_def, Finset.filter_val, Set.mem_ofPred_eq] using hfilt.symm

/-! #### 4. Concrete One-Step Recursion and Full Proof of Lemma 6.1 -/

theorem concrete_count_fact_minor_step (L : ℕ) [NeZero L]
    (law : ComparisonLaw L) (S : Finset (Torus3 L)) (lam E rhoE : ℝ) (J_cut : ℕ)
    (J : BoundedInterval) (k : ℕ)
    (hlam : 0 < lam) (hscale : HasValidComparisonScale L lam)
    (hJ : IsResidualScale (torusSites L) lam J_cut) (hlaw : law.IsValid)
    (hrho : 0 < rhoE) :
    0 ≤ concreteExpectedFallingCount L (comparisonProductLaw L law lam J_cut) S E rhoE J (k + 1) ∧
    concreteExpectedFallingCount L (comparisonProductLaw L law lam J_cut) S E rhoE J (k + 1) ≤
      ∑ x ∈ S,
        ((4 / lam) / ((torusSites L : ℝ) * rhoE)) * J.length *
          concreteExpectedFallingCount L (comparisonProductLaw L law lam J_cut) (S.erase x) E rhoE J k := by
  set μ := comparisonProductLaw L law lam J_cut
  have : ∀ x : Torus3 L, IsProbabilityMeasure (siteLaw L law lam J_cut x) := fun x =>
    isProbabilityMeasure_siteLaw L law lam J_cut hlam x
  have : IsProbabilityMeasure μ := isProbabilityMeasure_comparisonProductLaw L law lam J_cut hlam
  have hnn : 0 ≤ concreteExpectedFallingCount L μ S E rhoE J (k + 1) :=
    MeasureTheory.integral_nonneg fun _ => Nat.cast_nonneg _
  refine ⟨hnn, ?_⟩
  have hIntLHS := integrable_fallingFactorial_unfoldedMinorCount L law S lam E rhoE J_cut hlam hrho J (k + 1)
  have hIntRHS : ∀ x ∈ S, Integrable (fun V : Torus3 L → ℝ =>
      (fallingFactorial (unfoldedMinorCount L (S.erase x) E rhoE J V) k : ℝ)) μ := fun x _ =>
    integrable_fallingFactorial_unfoldedMinorCount L law (S.erase x) lam E rhoE J_cut hlam hrho J k
  have hJnn : 0 ≤ J.length := sub_nonneg.mpr J.hab
  have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hNpos : (0 : ℝ) < (torusSites L : ℝ) := by
    simp only [torusSites]; exact_mod_cast pow_pos hLpos 3
  have hrhs_nn : 0 ≤ ∑ x ∈ S, ((4 / lam) / ((torusSites L : ℝ) * rhoE)) * J.length *
      concreteExpectedFallingCount L μ (S.erase x) E rhoE J k := by
    refine Finset.sum_nonneg fun x _ => mul_nonneg (by positivity)
      (MeasureTheory.integral_nonneg fun _ => Nat.cast_nonneg _)
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn]
  have hLHS_eq : ENNReal.ofReal (concreteExpectedFallingCount L μ S E rhoE J (k + 1)) =
      ∫⁻ V, ENNReal.ofReal (fallingFactorial (unfoldedMinorCount L S E rhoE J V) (k + 1) : ℝ) ∂μ :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hIntLHS
      (Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _)
  rw [hLHS_eq]
  have hpt : ∀ V : Torus3 L → ℝ,
      ENNReal.ofReal (fallingFactorial (unfoldedMinorCount L S E rhoE J V) (k + 1) : ℝ) ≤
        ∑ x : {y : Torus3 L // y ∈ S},
          ENNReal.ofReal (siteSpectralMass L V S x
            {lam : ℝ | (torusSites L : ℝ) * rhoE * (lam - E) ∈ J.toSet}) *
          ENNReal.ofReal (fallingFactorial (unfoldedMinorCount L (S.erase x.1) E rhoE J V) k : ℝ) := by
    intro V
    have hdet := fallingFactorial_unfoldedMinorCount_le_sum L V S E rhoE hrho J k
    calc ENNReal.ofReal (fallingFactorial (unfoldedMinorCount L S E rhoE J V) (k + 1) : ℝ)
        ≤ ENNReal.ofReal (∑ x : {y : Torus3 L // y ∈ S},
            siteSpectralMass L V S x {lam : ℝ | (torusSites L : ℝ) * rhoE * (lam - E) ∈ J.toSet} *
              (fallingFactorial (unfoldedMinorCount L (S.erase x.1) E rhoE J V) k : ℝ)) :=
          ENNReal.ofReal_le_ofReal hdet
      _ = ∑ x : {y : Torus3 L // y ∈ S},
            ENNReal.ofReal (siteSpectralMass L V S x {lam : ℝ | (torusSites L : ℝ) * rhoE * (lam - E) ∈ J.toSet} *
              (fallingFactorial (unfoldedMinorCount L (S.erase x.1) E rhoE J V) k : ℝ)) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro x _
          exact mul_nonneg (siteSpectralMass_nonneg _ _ _ _ _) (Nat.cast_nonneg _)
      _ = ∑ x : {y : Torus3 L // y ∈ S},
            ENNReal.ofReal (siteSpectralMass L V S x {lam : ℝ | (torusSites L : ℝ) * rhoE * (lam - E) ∈ J.toSet}) *
            ENNReal.ofReal (fallingFactorial (unfoldedMinorCount L (S.erase x.1) E rhoE J V) k : ℝ) := by
          refine Finset.sum_congr rfl fun x _ =>
            ENNReal.ofReal_mul (siteSpectralMass_nonneg _ _ _ _ _)
  have h1 : (∫⁻ V, ENNReal.ofReal (fallingFactorial (unfoldedMinorCount L S E rhoE J V) (k + 1) : ℝ) ∂μ) ≤
      ∑ x : {y : Torus3 L // y ∈ S},
        ∫⁻ V, ENNReal.ofReal (siteSpectralMass L V S x
            {lam : ℝ | (torusSites L : ℝ) * rhoE * (lam - E) ∈ J.toSet}) *
          ENNReal.ofReal (fallingFactorial (unfoldedMinorCount L (S.erase x.1) E rhoE J V) k : ℝ) ∂μ := by
    calc _ ≤ ∫⁻ V, (∑ x : {y : Torus3 L // y ∈ S},
              ENNReal.ofReal (siteSpectralMass L V S x
                {lam : ℝ | (torusSites L : ℝ) * rhoE * (lam - E) ∈ J.toSet}) *
              ENNReal.ofReal (fallingFactorial (unfoldedMinorCount L (S.erase x.1) E rhoE J V) k : ℝ)) ∂μ :=
          MeasureTheory.lintegral_mono hpt
      _ = _ := by
          refine MeasureTheory.lintegral_finsetSum _ fun x _ => ?_
          exact ((measurable_siteSpectralMass_unfolded L S x E rhoE hrho J).ennreal_ofReal).mul
            ((measurable_fallingFactorial_unfoldedMinorCount L (S.erase x.1) E rhoE hrho J k).ennreal_ofReal)
  have hterm : ∀ x : {y : Torus3 L // y ∈ S},
      (∫⁻ V, ENNReal.ofReal (siteSpectralMass L V S x
          {lam : ℝ | (torusSites L : ℝ) * rhoE * (lam - E) ∈ J.toSet}) *
        ENNReal.ofReal (fallingFactorial (unfoldedMinorCount L (S.erase x.1) E rhoE J V) k : ℝ) ∂μ) ≤
      ENNReal.ofReal (((4 / lam) / ((torusSites L : ℝ) * rhoE)) * J.length *
        concreteExpectedFallingCount L μ (S.erase x.1) E rhoE J k) := by
    intro x
    have hmeasF : Measurable (fun V : Torus3 L → ℝ =>
        ENNReal.ofReal (siteSpectralMass L V S x
          {lam : ℝ | (torusSites L : ℝ) * rhoE * (lam - E) ∈ J.toSet}) *
        ENNReal.ofReal (fallingFactorial (unfoldedMinorCount L (S.erase x.1) E rhoE J V) k : ℝ)) :=
      ((measurable_siteSpectralMass_unfolded L S x E rhoE hrho J).ennreal_ofReal).mul
        ((measurable_fallingFactorial_unfoldedMinorCount L (S.erase x.1) E rhoE hrho J k).ennreal_ofReal)
    rw [show μ = Measure.pi (siteLaw L law lam J_cut) from rfl]
    rw [lintegral_pi_split_site (siteLaw L law lam J_cut) x.1 _ hmeasF.aemeasurable]
    have hinner : ∀ W : {y : Torus3 L // y ≠ x.1} → ℝ,
        (∫⁻ t, ENNReal.ofReal (siteSpectralMass L (Function.update ((siteSplitEquiv x.1).symm (0, W)) x.1 t) S x
            {lam : ℝ | (torusSites L : ℝ) * rhoE * (lam - E) ∈ J.toSet}) *
          ENNReal.ofReal (fallingFactorial (unfoldedMinorCount L (S.erase x.1) E rhoE J
            (Function.update ((siteSplitEquiv x.1).symm (0, W)) x.1 t)) k : ℝ)
          ∂(siteLaw L law lam J_cut x.1)) ≤
        ENNReal.ofReal (((4 / lam) / ((torusSites L : ℝ) * rhoE)) * J.length) *
          ENNReal.ofReal (fallingFactorial (unfoldedMinorCount L (S.erase x.1) E rhoE J
            ((siteSplitEquiv x.1).symm (0, W))) k : ℝ) := by
      intro W
      set V₀ := (siteSplitEquiv x.1).symm (0, W)
      simp_rw [unfoldedMinorCount_update_erase L V₀ S x.1 E rhoE J]
      rw [MeasureTheory.lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      have hdens := siteLaw_le_const_mul_volume L law lam J_cut hlam hscale hJ hlaw x.1
      have hspec := lintegral_siteSpectralMass_unfolded_le L V₀ S x E rhoE hrho J
      have hle1 : (∫⁻ t, ENNReal.ofReal (siteSpectralMass L (Function.update V₀ x.1 t) S x
          {lam : ℝ | (torusSites L : ℝ) * rhoE * (lam - E) ∈ J.toSet})
          ∂(siteLaw L law lam J_cut x.1)) ≤
          ENNReal.ofReal (4 / lam) *
            (∫⁻ t, ENNReal.ofReal (siteSpectralMass L (Function.update V₀ x.1 t) S x
              {lam : ℝ | (torusSites L : ℝ) * rhoE * (lam - E) ∈ J.toSet}) ∂volume) := by
        calc _ ≤ ∫⁻ t, ENNReal.ofReal (siteSpectralMass L (Function.update V₀ x.1 t) S x
                  {lam : ℝ | (torusSites L : ℝ) * rhoE * (lam - E) ∈ J.toSet})
                  ∂(ENNReal.ofReal (4 / lam) • (volume : Measure ℝ)) :=
              MeasureTheory.lintegral_mono' hdens le_rfl
          _ = _ := MeasureTheory.lintegral_smul_measure _ _
      have hcoef_eq : ENNReal.ofReal (4 / lam) * ENNReal.ofReal (J.length / ((torusSites L : ℝ) * rhoE)) =
          ENNReal.ofReal (((4 / lam) / ((torusSites L : ℝ) * rhoE)) * J.length) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      have hbound : (∫⁻ t, ENNReal.ofReal (siteSpectralMass L (Function.update V₀ x.1 t) S x
          {lam : ℝ | (torusSites L : ℝ) * rhoE * (lam - E) ∈ J.toSet})
          ∂(siteLaw L law lam J_cut x.1)) ≤
          ENNReal.ofReal (((4 / lam) / ((torusSites L : ℝ) * rhoE)) * J.length) := by
        calc _ ≤ ENNReal.ofReal (4 / lam) * ENNReal.ofReal (J.length / ((torusSites L : ℝ) * rhoE)) :=
              le_trans hle1 (by gcongr)
          _ = _ := hcoef_eq
      gcongr
    have houter :
        (∫⁻ W, ENNReal.ofReal (((4 / lam) / ((torusSites L : ℝ) * rhoE)) * J.length) *
          ENNReal.ofReal (fallingFactorial (unfoldedMinorCount L (S.erase x.1) E rhoE J
            ((siteSplitEquiv x.1).symm (0, W))) k : ℝ)
          ∂(Measure.pi fun y : {y : Torus3 L // y ≠ x.1} => siteLaw L law lam J_cut y.1)) =
        ENNReal.ofReal (((4 / lam) / ((torusSites L : ℝ) * rhoE)) * J.length *
          concreteExpectedFallingCount L μ (S.erase x.1) E rhoE J k) := by
      have hW_meas : Measurable (fun W : {y : Torus3 L // y ≠ x.1} → ℝ =>
          ENNReal.ofReal (fallingFactorial (unfoldedMinorCount L (S.erase x.1) E rhoE J
            ((siteSplitEquiv x.1).symm (0, W))) k : ℝ)) :=
        ((measurable_fallingFactorial_unfoldedMinorCount L (S.erase x.1) E rhoE hrho J k).comp
          ((siteSplitEquiv x.1).symm.measurable.comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
      rw [MeasureTheory.lintegral_const_mul _ hW_meas]
      have hreassem :
          (∫⁻ W, ENNReal.ofReal (fallingFactorial (unfoldedMinorCount L (S.erase x.1) E rhoE J
            ((siteSplitEquiv x.1).symm (0, W))) k : ℝ)
            ∂(Measure.pi fun y : {y : Torus3 L // y ≠ x.1} => siteLaw L law lam J_cut y.1)) =
          ∫⁻ V, ENNReal.ofReal (fallingFactorial (unfoldedMinorCount L (S.erase x.1) E rhoE J V) k : ℝ) ∂μ := by
        rw [show μ = Measure.pi (siteLaw L law lam J_cut) from rfl,
            lintegral_pi_split_site (siteLaw L law lam J_cut) x.1 _
              ((measurable_fallingFactorial_unfoldedMinorCount L (S.erase x.1) E rhoE hrho J k).ennreal_ofReal).aemeasurable]
        refine MeasureTheory.lintegral_congr fun W => ?_
        simp_rw [unfoldedMinorCount_update_erase L ((siteSplitEquiv x.1).symm (0, W)) S x.1 E rhoE J]
        rw [MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
      rw [hreassem, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hIntRHS x.1 x.2)
            (Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]
      rfl
    exact le_trans (MeasureTheory.lintegral_mono hinner) (le_of_eq houter)
  have hsum_le :
      (∑ x : {y : Torus3 L // y ∈ S},
        ∫⁻ V, ENNReal.ofReal (siteSpectralMass L V S x
            {lam : ℝ | (torusSites L : ℝ) * rhoE * (lam - E) ∈ J.toSet}) *
          ENNReal.ofReal (fallingFactorial (unfoldedMinorCount L (S.erase x.1) E rhoE J V) k : ℝ) ∂μ) ≤
      ENNReal.ofReal (∑ x ∈ S, ((4 / lam) / ((torusSites L : ℝ) * rhoE)) * J.length *
        concreteExpectedFallingCount L μ (S.erase x) E rhoE J k) := by
    calc _ ≤ ∑ x : {y : Torus3 L // y ∈ S},
              ENNReal.ofReal (((4 / lam) / ((torusSites L : ℝ) * rhoE)) * J.length *
                concreteExpectedFallingCount L μ (S.erase x.1) E rhoE J k) :=
          Finset.sum_le_sum fun x _ => hterm x
      _ = ∑ x ∈ S, ENNReal.ofReal (((4 / lam) / ((torusSites L : ℝ) * rhoE)) * J.length *
              concreteExpectedFallingCount L μ (S.erase x) E rhoE J k) :=
          Finset.sum_coe_sort S (fun x => ENNReal.ofReal (((4 / lam) / ((torusSites L : ℝ) * rhoE)) * J.length *
              concreteExpectedFallingCount L μ (S.erase x) E rhoE J k))
      _ = ENNReal.ofReal (∑ x ∈ S, ((4 / lam) / ((torusSites L : ℝ) * rhoE)) * J.length *
              concreteExpectedFallingCount L μ (S.erase x) E rhoE J k) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro x _
          exact mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun _ => Nat.cast_nonneg _)
  exact le_trans h1 hsum_le

/-- **CONCRETE LEMMA 6.1 (`lem:counts`)** — Zero own steps assumed!
For every valid comparison law `law` (`mixed` or `brownian`), every principal minor `S ⊆ Λ_L`,
every bounded interval `J`, and every `k : ℕ`:
`0 ≤ 𝔼[(M_J(H_S))_k] ≤ ((4 / (lam * rhoE)) * |J|)^k`. -/
theorem concrete_lem_6_1_factorial_counts (L : ℕ) [NeZero L]
    (law : ComparisonLaw L) (lam E rhoE : ℝ) (J_cut : ℕ)
    (hlam : 0 < lam) (hscale : HasValidComparisonScale L lam)
    (hJ : IsResidualScale (torusSites L) lam J_cut) (hlaw : law.IsValid)
    (hrho : 0 < rhoE) (J : BoundedInterval) (k : ℕ) (S : Finset (Torus3 L)) :
    0 ≤ concreteExpectedFallingCount L (comparisonProductLaw L law lam J_cut) S E rhoE J k ∧
    concreteExpectedFallingCount L (comparisonProductLaw L law lam J_cut) S E rhoE J k ≤
      ((4 / (lam * rhoE)) * J.length) ^ k := by
  set μ := comparisonProductLaw L law lam J_cut
  have : IsProbabilityMeasure μ := isProbabilityMeasure_comparisonProductLaw L law lam J_cut hlam
  set C : ℝ := 4 / (lam * rhoE)
  have hC_pos : 0 < C := by positivity
  have hJ_nn : 0 ≤ J.length := sub_nonneg.mpr J.hab
  have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hNpos : (0 : ℝ) < (torusSites L : ℝ) := by
    simp only [torusSites]; exact_mod_cast pow_pos hLpos 3
  induction k generalizing S with
  | zero =>
    unfold concreteExpectedFallingCount fallingFactorial
    simp only [Nat.descFactorial_zero, Nat.cast_one, pow_zero]
    rw [MeasureTheory.integral_const, MeasureTheory.measureReal_def, MeasureTheory.measure_univ]
    norm_num
  | succ k ih =>
    have hstep := concrete_count_fact_minor_step L law S lam E rhoE J_cut J k hlam hscale hJ hlaw hrho
    refine ⟨hstep.1, ?_⟩
    have hcoef_eq : ((4 / lam) / ((torusSites L : ℝ) * rhoE)) * J.length =
        (torusSites L : ℝ)⁻¹ * (C * J.length) := by
      simp only [C]
      field_simp [ne_of_gt hlam, ne_of_gt hrho, ne_of_gt hNpos]
    have hterm_le : ∀ x ∈ S,
        ((4 / lam) / ((torusSites L : ℝ) * rhoE)) * J.length *
          concreteExpectedFallingCount L μ (S.erase x) E rhoE J k ≤
        ((torusSites L : ℝ)⁻¹ * (C * J.length)) * (C * J.length) ^ k := by
      intro x _
      rw [hcoef_eq]
      exact mul_le_mul_of_nonneg_left (ih (S.erase x)).2 (by positivity)
    have hsum_le :
        (∑ x ∈ S, ((4 / lam) / ((torusSites L : ℝ) * rhoE)) * J.length *
          concreteExpectedFallingCount L μ (S.erase x) E rhoE J k) ≤
        (S.card : ℝ) * (((torusSites L : ℝ)⁻¹ * (C * J.length)) * (C * J.length) ^ k) := by
      calc _ ≤ ∑ _x ∈ S, ((torusSites L : ℝ)⁻¹ * (C * J.length)) * (C * J.length) ^ k :=
            Finset.sum_le_sum hterm_le
        _ = (S.card : ℝ) * (((torusSites L : ℝ)⁻¹ * (C * J.length)) * (C * J.length) ^ k) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (S.card : ℝ) ≤ (torusSites L : ℝ) := by
      have h1 : S.card ≤ Fintype.card (Torus3 L) := Finset.card_le_univ S
      have h2 : Fintype.card (Torus3 L) = torusSites L := by
        simp only [Torus3, torusSites, Fintype.card_prod, ZMod.card]; ring
      rw [h2] at h1
      exact_mod_cast h1
    have hfrac_le : (S.card : ℝ) * (torusSites L : ℝ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hNpos]
      exact hcard_le
    calc concreteExpectedFallingCount L μ S E rhoE J (k + 1)
        ≤ (S.card : ℝ) * (((torusSites L : ℝ)⁻¹ * (C * J.length)) * (C * J.length) ^ k) :=
          le_trans hstep.2 hsum_le
      _ = ((S.card : ℝ) * (torusSites L : ℝ)⁻¹) * ((C * J.length) * (C * J.length) ^ k) := by ring
      _ ≤ 1 * ((C * J.length) * (C * J.length) ^ k) :=
          mul_le_mul_of_nonneg_right hfrac_le (by positivity)
      _ = (C * J.length) ^ (k + 1) := by rw [one_mul, pow_succ']

/-! #### 5. Concrete `k = 1` Intensity Measure Bound for Continuous Nonnegative Tests -/

/-- For any continuous nonnegative `g : ℝ → ℝ`, the concrete expected sum
`∫⁻ V, ∑_i g(unfoldedEigenvalues L E rhoE V i) ∂μ` under any valid comparison law is bounded
by `(4 / (lam * rhoE)) * ∫⁻ u, g u du`. Used directly in Section 6 to prove the Poisson smoothing
error bound with ZERO assumptions! -/
theorem lintegral_sum_unfolded_le (L : ℕ) [NeZero L]
    (law : ComparisonLaw L) (lam E rhoE : ℝ) (J_cut : ℕ)
    (hlam : 0 < lam) (hscale : HasValidComparisonScale L lam)
    (hJ : IsResidualScale (torusSites L) lam J_cut) (hlaw : law.IsValid)
    (hrho : 0 < rhoE) (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_nn : ∀ u, 0 ≤ g u) :
    (∫⁻ V, ENNReal.ofReal (∑ i : Torus3 L, g (unfoldedEigenvalues L E rhoE V i))
      ∂(comparisonProductLaw L law lam J_cut)) ≤
      ENNReal.ofReal (4 / (lam * rhoE)) * (∫⁻ u : ℝ, ENNReal.ofReal (g u) ∂volume) := by
  classical
  set μ := comparisonProductLaw L law lam J_cut
  have : IsProbabilityMeasure μ := isProbabilityMeasure_comparisonProductLaw L law lam J_cut hlam
  let cell (n : ℕ) (k : ℤ) : BoundedInterval :=
    { a := (k : ℝ) / (2 ^ n : ℝ)
      b := ((k + 1 : ℤ) : ℝ) / (2 ^ n : ℝ)
      hab := by
        have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
        gcongr
        exact_mod_cast (by omega : k ≤ k + 1)
      leftClosed := true
      rightClosed := false }
  let cellVal (n : ℕ) (k : ℤ) : ℝ :=
    sInf (g '' Set.Icc ((cell n k).a) ((cell n k).b))
  have hcellVal_nn : ∀ n k, 0 ≤ cellVal n k := fun n k => by
    apply Real.sInf_nonneg
    rintro _ ⟨u, _, rfl⟩
    exact hg_nn u
  have hcellVal_le : ∀ n k u, u ∈ (cell n k).toSet → cellVal n k ≤ g u := fun n k u hu => by
    apply csInf_le
    · exact ⟨0, by rintro _ ⟨v, _, rfl⟩; exact hg_nn v⟩
    · refine ⟨u, ?_, rfl⟩
      simp only [cell, BoundedInterval.toSet, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hu
      exact ⟨hu.1, le_of_lt hu.2⟩
  let stepFn (n : ℕ) (u : ℝ) : ℝ :=
    ∑ k ∈ Finset.Ico (-(n : ℤ) * (2 ^ n : ℤ)) ((n : ℤ) * (2 ^ n : ℤ)),
      if u ∈ (cell n k).toSet then cellVal n k else 0
  have hcell_disj : ∀ n k₁ k₂, k₁ ≠ k₂ → Disjoint (cell n k₁).toSet (cell n k₂).toSet := by
    intro n k₁ k₂ hne
    rw [Set.disjoint_left]
    intro u h1 h2
    simp only [cell, BoundedInterval.toSet, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at h1 h2
    have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have h1' : (k₁ : ℝ) ≤ u * (2 ^ n : ℝ) ∧ u * (2 ^ n : ℝ) < (k₁ : ℝ) + 1 := by
      constructor
      · exact (div_le_iff₀ h2pos).mp h1.1
      · have := (lt_div_iff₀ h2pos).mp h1.2; push_cast at this; linarith
    have h2' : (k₂ : ℝ) ≤ u * (2 ^ n : ℝ) ∧ u * (2 ^ n : ℝ) < (k₂ : ℝ) + 1 := by
      constructor
      · exact (div_le_iff₀ h2pos).mp h2.1
      · have := (lt_div_iff₀ h2pos).mp h2.2; push_cast at this; linarith
    have hlt1 : (k₁ : ℝ) < (k₂ : ℝ) + 1 := by linarith
    have hlt2 : (k₂ : ℝ) < (k₁ : ℝ) + 1 := by linarith
    have hk1 : k₁ < k₂ + 1 := by exact_mod_cast hlt1
    have hk2 : k₂ < k₁ + 1 := by exact_mod_cast hlt2
    omega
  have hstep_le : ∀ n u, stepFn n u ≤ g u := by
    intro n u
    dsimp only [stepFn]
    by_cases hex : ∃ k ∈ Finset.Ico (-(n : ℤ) * (2 ^ n : ℤ)) ((n : ℤ) * (2 ^ n : ℤ)),
        u ∈ (cell n k).toSet
    · rcases hex with ⟨k₀, hk₀, hu₀⟩
      rw [Finset.sum_eq_single k₀]
      · simp only [hu₀, ↓reduceIte]
        exact hcellVal_le n k₀ u hu₀
      · intro k _ hne
        have hnot : u ∉ (cell n k).toSet := Set.disjoint_left.mp (hcell_disj n k₀ k hne.symm) hu₀
        simp [hnot]
      · intro h; exact absurd hk₀ h
    · push Not at hex
      rw [Finset.sum_eq_zero fun k hk => by simp [hex k hk]]
      exact hg_nn u
  have hstep_tendsto : ∀ u : ℝ, Filter.Tendsto (fun n : ℕ => stepFn n u) Filter.atTop (nhds (g u)) := by
    intro u
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := u)) (ε / 2) (by linarith)
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (|u| + 1)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / δ)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have hn1 : |u| + 1 < (n : ℝ) := lt_of_lt_of_le hN₁ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
    have hn2 : 1 / δ < (n : ℝ) := lt_of_lt_of_le hN₂ (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
    have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have h2n_ge : (n : ℝ) ≤ (2 ^ n : ℝ) := by
      exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := n))
    have hmesh : 1 / (2 ^ n : ℝ) < δ := by
      have : 1 / (2 ^ n : ℝ) ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le (by linarith [abs_nonneg u]) h2n_ge
      have h2 : 1 / (n : ℝ) < δ := (div_lt_iff₀ (by linarith [abs_nonneg u])).mpr
        (by have := (div_lt_iff₀ hδ_pos).mp hn2; linarith)
      linarith
    set k₀ : ℤ := ⌊u * (2 ^ n : ℝ)⌋
    have hk₀_mem : k₀ ∈ Finset.Ico (-(n : ℤ) * (2 ^ n : ℤ)) ((n : ℤ) * (2 ^ n : ℤ)) := by
      rw [Finset.mem_Ico]
      have hlo : -((n : ℝ) * (2 ^ n : ℝ)) ≤ (k₀ : ℝ) := by
        have hu_lo : -(n : ℝ) + 1 ≤ u := by linarith [(abs_lt.mp (by linarith : |u| < (n : ℝ) - 1)).1]
        have h1 : (-(n : ℝ) + 1) * (2 ^ n : ℝ) ≤ u * (2 ^ n : ℝ) := mul_le_mul_of_nonneg_right hu_lo h2n_pos.le
        have h2 : u * (2 ^ n : ℝ) - 1 < (k₀ : ℝ) := Int.sub_one_lt_floor _
        have h3 : (1 : ℝ) ≤ (2 ^ n : ℝ) := one_le_pow₀ (by norm_num)
        linarith
      have hhi : (k₀ : ℝ) < (n : ℝ) * (2 ^ n : ℝ) := by
        have hu_hi : u < (n : ℝ) := by linarith [(abs_lt.mp (by linarith : |u| < (n : ℝ))).2]
        have h1 : (k₀ : ℝ) ≤ u * (2 ^ n : ℝ) := Int.floor_le _
        have h2 : u * (2 ^ n : ℝ) < (n : ℝ) * (2 ^ n : ℝ) := mul_lt_mul_of_pos_right hu_hi h2n_pos
        linarith
      constructor
      · have hlo' : ((-(n : ℤ) * (2 ^ n : ℤ) : ℤ) : ℝ) ≤ (k₀ : ℝ) := by push_cast; linarith
        exact Int.cast_le.mp hlo'
      · have hhi' : (k₀ : ℝ) < (((n : ℤ) * (2 ^ n : ℤ) : ℤ) : ℝ) := by push_cast; linarith
        exact Int.cast_lt.mp hhi'
    have hu_in : u ∈ (cell n k₀).toSet := by
      simp only [cell, BoundedInterval.toSet, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]
      constructor
      · exact (div_le_iff₀ h2n_pos).mpr (Int.floor_le _)
      · rw [lt_div_iff₀ h2n_pos]
        have := Int.lt_floor_add_one (u * (2 ^ n : ℝ))
        push_cast; linarith
    have hstep_eq : stepFn n u = cellVal n k₀ := by
      dsimp only [stepFn]
      rw [Finset.sum_eq_single k₀]
      · simp [hu_in]
      · intro k _ hne
        have hnot : u ∉ (cell n k).toSet := Set.disjoint_left.mp (hcell_disj n k₀ k hne.symm) hu_in
        simp [hnot]
      · intro h; exact absurd hk₀_mem h
    rw [Real.dist_eq, hstep_eq, abs_of_nonpos (sub_nonpos.mpr (hcellVal_le n k₀ u hu_in))]
    have hlb : g u - ε / 2 ≤ cellVal n k₀ := by
      apply le_csInf
      · exact ⟨g (cell n k₀).a, (cell n k₀).a, ⟨le_rfl, (cell n k₀).hab⟩, rfl⟩
      · rintro _ ⟨v, hv, rfl⟩
        have hdist : dist v u < δ := by
          rw [Real.dist_eq]
          simp only [cell, BoundedInterval.toSet, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hu_in
          have hlen : (cell n k₀).b - (cell n k₀).a = 1 / (2 ^ n : ℝ) := by
            simp only [cell]; push_cast; ring
          rw [abs_lt]
          constructor <;> linarith [hv.1, hv.2, hu_in.1, hu_in.2]
        have hgdist := hδ hdist
        rw [Real.dist_eq, abs_lt] at hgdist
        linarith
    linarith
  have hsum_step_eq : ∀ (n : ℕ) (V : Torus3 L → ℝ),
      ENNReal.ofReal (∑ i : Torus3 L, stepFn n (unfoldedEigenvalues L E rhoE V i)) =
      ∑ k ∈ Finset.Ico (-(n : ℤ) * (2 ^ n : ℤ)) ((n : ℤ) * (2 ^ n : ℤ)),
        ENNReal.ofReal (cellVal n k) *
          ENNReal.ofReal (unfoldedMinorCount L Finset.univ E rhoE (cell n k) V : ℝ) := by
    intro n V
    have hreal : (∑ i : Torus3 L, stepFn n (unfoldedEigenvalues L E rhoE V i)) =
        ∑ k ∈ Finset.Ico (-(n : ℤ) * (2 ^ n : ℤ)) ((n : ℤ) * (2 ^ n : ℤ)),
          cellVal n k * (unfoldedMinorCount L Finset.univ E rhoE (cell n k) V : ℝ) := by
      dsimp only [stepFn]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      exact_mod_cast card_unfoldedEigenvalues_eq_unfoldedMinorCount L V E rhoE (cell n k)
    rw [hreal, ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (hcellVal_nn n k) (Nat.cast_nonneg _))]
    exact Finset.sum_congr rfl fun k _ => ENNReal.ofReal_mul (hcellVal_nn n k)
  have hstep_bound : ∀ n : ℕ,
      (∫⁻ V, ENNReal.ofReal (∑ i : Torus3 L, stepFn n (unfoldedEigenvalues L E rhoE V i)) ∂μ) ≤
        ENNReal.ofReal (4 / (lam * rhoE)) * (∫⁻ u : ℝ, ENNReal.ofReal (g u) ∂volume) := by
    intro n
    simp_rw [hsum_step_eq n]
    rw [MeasureTheory.lintegral_finsetSum _ fun k _ =>
      (measurable_unfoldedMinorCount_real L Finset.univ E rhoE hrho (cell n k)).ennreal_ofReal.const_mul _]
    have hterm_le : ∀ k ∈ Finset.Ico (-(n : ℤ) * (2 ^ n : ℤ)) ((n : ℤ) * (2 ^ n : ℤ)),
        (∫⁻ V, ENNReal.ofReal (cellVal n k) *
          ENNReal.ofReal (unfoldedMinorCount L Finset.univ E rhoE (cell n k) V : ℝ) ∂μ) ≤
        ENNReal.ofReal (4 / (lam * rhoE)) *
          (ENNReal.ofReal (cellVal n k) * ENNReal.ofReal (cell n k).length) := by
      intro k _
      rw [MeasureTheory.lintegral_const_mul _
        (measurable_unfoldedMinorCount_real L Finset.univ E rhoE hrho (cell n k)).ennreal_ofReal]
      have h61 := (concrete_lem_6_1_factorial_counts L law lam E rhoE J_cut hlam hscale hJ hlaw hrho
        (cell n k) 1 Finset.univ).2
      simp only [pow_one, concreteExpectedFallingCount, fallingFactorial, Nat.descFactorial_one] at h61
      have hInt1 := integrable_fallingFactorial_unfoldedMinorCount L law Finset.univ lam E rhoE J_cut
        hlam hrho (cell n k) 1
      simp only [fallingFactorial, Nat.descFactorial_one] at hInt1
      have hl_eq : (∫⁻ V, ENNReal.ofReal (unfoldedMinorCount L Finset.univ E rhoE (cell n k) V : ℝ) ∂μ) =
          ENNReal.ofReal (∫ V, (unfoldedMinorCount L Finset.univ E rhoE (cell n k) V : ℝ) ∂μ) :=
        (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt1
          (Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _)).symm
      rw [hl_eq]
      have hbound : ENNReal.ofReal (∫ V, (unfoldedMinorCount L Finset.univ E rhoE (cell n k) V : ℝ) ∂μ) ≤
          ENNReal.ofReal (4 / (lam * rhoE)) * ENNReal.ofReal (cell n k).length := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal h61
      calc ENNReal.ofReal (cellVal n k) *
            ENNReal.ofReal (∫ V, (unfoldedMinorCount L Finset.univ E rhoE (cell n k) V : ℝ) ∂μ)
          ≤ ENNReal.ofReal (cellVal n k) *
            (ENNReal.ofReal (4 / (lam * rhoE)) * ENNReal.ofReal (cell n k).length) := by
            gcongr
        _ = ENNReal.ofReal (4 / (lam * rhoE)) *
            (ENNReal.ofReal (cellVal n k) * ENNReal.ofReal (cell n k).length) := by ring
    have hsum_cells :
        (∑ k ∈ Finset.Ico (-(n : ℤ) * (2 ^ n : ℤ)) ((n : ℤ) * (2 ^ n : ℤ)),
          ENNReal.ofReal (cellVal n k) * ENNReal.ofReal (cell n k).length) ≤
        ∫⁻ u : ℝ, ENNReal.ofReal (g u) ∂volume := by
      have hvol : ∀ k, ENNReal.ofReal (cell n k).length = volume ((cell n k).toSet) := fun k => by
        have hIco : (cell n k).toSet = Set.Ico (cell n k).a (cell n k).b := by
          ext u; simp [cell, BoundedInterval.toSet, Set.Ico]
        rw [hIco, Real.volume_Ico]
        rfl
      have hstep_int :
          (∑ k ∈ Finset.Ico (-(n : ℤ) * (2 ^ n : ℤ)) ((n : ℤ) * (2 ^ n : ℤ)),
            ENNReal.ofReal (cellVal n k) * ENNReal.ofReal (cell n k).length) =
          ∫⁻ u : ℝ, ENNReal.ofReal (stepFn n u) ∂volume := by
        have hrew : ∀ u : ℝ, ENNReal.ofReal (stepFn n u) =
            ∑ k ∈ Finset.Ico (-(n : ℤ) * (2 ^ n : ℤ)) ((n : ℤ) * (2 ^ n : ℤ)),
              ((cell n k).toSet).indicator (fun _ => ENNReal.ofReal (cellVal n k)) u := by
          intro u
          dsimp only [stepFn]
          rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by split_ifs; exact hcellVal_nn n k; exact le_rfl)]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hu : u ∈ (cell n k).toSet
          · simp [hu]
          · simp [hu]
        simp_rw [hrew]
        rw [MeasureTheory.lintegral_finsetSum]
        · refine Finset.sum_congr rfl fun k _ => ?_
          have hm : MeasurableSet (cell n k).toSet := by
            have : (cell n k).toSet = Set.Ico (cell n k).a (cell n k).b := by
              ext u; simp [cell, BoundedInterval.toSet, Set.Ico]
            rw [this]; exact measurableSet_Ico
          rw [MeasureTheory.lintegral_indicator hm, MeasureTheory.lintegral_const,
              Measure.restrict_apply_univ, hvol k]
        · intro k _
          have hm : MeasurableSet (cell n k).toSet := by
            have : (cell n k).toSet = Set.Ico (cell n k).a (cell n k).b := by
              ext u; simp [cell, BoundedInterval.toSet, Set.Ico]
            rw [this]; exact measurableSet_Ico
          exact measurable_const.indicator hm
      rw [hstep_int]
      exact MeasureTheory.lintegral_mono fun u => ENNReal.ofReal_le_ofReal (hstep_le n u)
    calc (∑ k ∈ Finset.Ico (-(n : ℤ) * (2 ^ n : ℤ)) ((n : ℤ) * (2 ^ n : ℤ)),
            ∫⁻ V, ENNReal.ofReal (cellVal n k) *
              ENNReal.ofReal (unfoldedMinorCount L Finset.univ E rhoE (cell n k) V : ℝ) ∂μ)
        ≤ ∑ k ∈ Finset.Ico (-(n : ℤ) * (2 ^ n : ℤ)) ((n : ℤ) * (2 ^ n : ℤ)),
            ENNReal.ofReal (4 / (lam * rhoE)) *
              (ENNReal.ofReal (cellVal n k) * ENNReal.ofReal (cell n k).length) :=
          Finset.sum_le_sum hterm_le
      _ = ENNReal.ofReal (4 / (lam * rhoE)) *
            ∑ k ∈ Finset.Ico (-(n : ℤ) * (2 ^ n : ℤ)) ((n : ℤ) * (2 ^ n : ℤ)),
              ENNReal.ofReal (cellVal n k) * ENNReal.ofReal (cell n k).length := by
          rw [← Finset.mul_sum]
      _ ≤ ENNReal.ofReal (4 / (lam * rhoE)) * (∫⁻ u : ℝ, ENNReal.ofReal (g u) ∂volume) := by
          gcongr
  have hliminf : ∀ V : Torus3 L → ℝ,
      ENNReal.ofReal (∑ i : Torus3 L, g (unfoldedEigenvalues L E rhoE V i)) =
      Filter.liminf (fun n : ℕ => ENNReal.ofReal (∑ i : Torus3 L, stepFn n (unfoldedEigenvalues L E rhoE V i)))
        Filter.atTop := by
    intro V
    have hlim : Filter.Tendsto (fun n : ℕ =>
        ENNReal.ofReal (∑ i : Torus3 L, stepFn n (unfoldedEigenvalues L E rhoE V i)))
        Filter.atTop (nhds (ENNReal.ofReal (∑ i : Torus3 L, g (unfoldedEigenvalues L E rhoE V i)))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        (tendsto_finsetSum _ fun i _ => hstep_tendsto (unfoldedEigenvalues L E rhoE V i))
    exact hlim.liminf_eq.symm
  simp_rw [hliminf]
  have hmeas_n : ∀ n : ℕ, Measurable (fun V : Torus3 L → ℝ =>
      ENNReal.ofReal (∑ i : Torus3 L, stepFn n (unfoldedEigenvalues L E rhoE V i))) := by
    intro n
    have hEq : (fun V : Torus3 L → ℝ =>
        ENNReal.ofReal (∑ i : Torus3 L, stepFn n (unfoldedEigenvalues L E rhoE V i))) =
        fun V => ∑ k ∈ Finset.Ico (-(n : ℤ) * (2 ^ n : ℤ)) ((n : ℤ) * (2 ^ n : ℤ)),
          ENNReal.ofReal (cellVal n k) *
            ENNReal.ofReal (unfoldedMinorCount L Finset.univ E rhoE (cell n k) V : ℝ) := by
      funext V; exact hsum_step_eq n V
    rw [hEq]
    exact Finset.measurable_sum _ fun k _ =>
      (measurable_unfoldedMinorCount_real L Finset.univ E rhoE hrho (cell n k)).ennreal_ofReal.const_mul _
  calc (∫⁻ V, Filter.liminf (fun n : ℕ =>
          ENNReal.ofReal (∑ i : Torus3 L, stepFn n (unfoldedEigenvalues L E rhoE V i))) Filter.atTop ∂μ)
      ≤ Filter.liminf (fun n : ℕ =>
          ∫⁻ V, ENNReal.ofReal (∑ i : Torus3 L, stepFn n (unfoldedEigenvalues L E rhoE V i)) ∂μ) Filter.atTop :=
        MeasureTheory.lintegral_liminf_le hmeas_n
    _ ≤ ENNReal.ofReal (4 / (lam * rhoE)) * (∫⁻ u : ℝ, ENNReal.ofReal (g u) ∂volume) :=
        Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall hstep_bound)

/-- Measurability of `V ↦ ∑ i, g (unfoldedEigenvalues L E rhoE V i)` for any continuous
nonnegative `g : ℝ → ℝ`. -/
theorem measurable_sum_unfolded_cont (L : ℕ) [NeZero L] (E rhoE : ℝ) (hrho : 0 < rhoE)
    (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_nn : ∀ u, 0 ≤ g u) :
    Measurable (fun V : Torus3 L → ℝ => ∑ i : Torus3 L, g (unfoldedEigenvalues L E rhoE V i)) := by
  classical
  let cell (n : ℕ) (k : ℤ) : BoundedInterval :=
    { a := (k : ℝ) / (2 ^ n : ℝ)
      b := ((k + 1 : ℤ) : ℝ) / (2 ^ n : ℝ)
      hab := by
        have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
        gcongr
        exact_mod_cast (by omega : k ≤ k + 1)
      leftClosed := true
      rightClosed := false }
  let cellVal (n : ℕ) (k : ℤ) : ℝ :=
    sInf (g '' Set.Icc ((cell n k).a) ((cell n k).b))
  let stepFn (n : ℕ) (u : ℝ) : ℝ :=
    ∑ k ∈ Finset.Ico (-(n : ℤ) * (2 ^ n : ℤ)) ((n : ℤ) * (2 ^ n : ℤ)),
      if u ∈ (cell n k).toSet then cellVal n k else 0
  have hcell_disj : ∀ n k₁ k₂, k₁ ≠ k₂ → Disjoint (cell n k₁).toSet (cell n k₂).toSet := by
    intro n k₁ k₂ hne
    rw [Set.disjoint_left]
    intro u h1 h2
    simp only [cell, BoundedInterval.toSet, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at h1 h2
    have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have h1' : (k₁ : ℝ) ≤ u * (2 ^ n : ℝ) ∧ u * (2 ^ n : ℝ) < (k₁ : ℝ) + 1 :=
      ⟨(div_le_iff₀ h2pos).mp h1.1, by have := (lt_div_iff₀ h2pos).mp h1.2; push_cast at this; linarith⟩
    have h2' : (k₂ : ℝ) ≤ u * (2 ^ n : ℝ) ∧ u * (2 ^ n : ℝ) < (k₂ : ℝ) + 1 :=
      ⟨(div_le_iff₀ h2pos).mp h2.1, by have := (lt_div_iff₀ h2pos).mp h2.2; push_cast at this; linarith⟩
    have hk1 : k₁ < k₂ + 1 := by exact_mod_cast (by linarith : (k₁ : ℝ) < (k₂ : ℝ) + 1)
    have hk2 : k₂ < k₁ + 1 := by exact_mod_cast (by linarith : (k₂ : ℝ) < (k₁ : ℝ) + 1)
    omega
  have hcellVal_le : ∀ n k u, u ∈ (cell n k).toSet → cellVal n k ≤ g u := fun n k u hu => by
    apply csInf_le ⟨0, by rintro _ ⟨v, _, rfl⟩; exact hg_nn v⟩
    refine ⟨u, ?_, rfl⟩
    simp only [cell, BoundedInterval.toSet, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hu
    exact ⟨hu.1, le_of_lt hu.2⟩
  have hstep_tendsto : ∀ u : ℝ, Filter.Tendsto (fun n : ℕ => stepFn n u) Filter.atTop (nhds (g u)) := by
    intro u
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := u)) (ε / 2) (by linarith)
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (|u| + 1)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / δ)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have hn1 : |u| + 1 < (n : ℝ) := lt_of_lt_of_le hN₁ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
    have hn2 : 1 / δ < (n : ℝ) := lt_of_lt_of_le hN₂ (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
    have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have h2n_ge : (n : ℝ) ≤ (2 ^ n : ℝ) := by
      exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := n))
    have hmesh : 1 / (2 ^ n : ℝ) < δ := by
      have : 1 / (2 ^ n : ℝ) ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le (by linarith [abs_nonneg u]) h2n_ge
      have h2 : 1 / (n : ℝ) < δ := (div_lt_iff₀ (by linarith [abs_nonneg u])).mpr
        (by have := (div_lt_iff₀ hδ_pos).mp hn2; linarith)
      linarith
    set k₀ : ℤ := ⌊u * (2 ^ n : ℝ)⌋
    have hk₀_mem : k₀ ∈ Finset.Ico (-(n : ℤ) * (2 ^ n : ℤ)) ((n : ℤ) * (2 ^ n : ℤ)) := by
      rw [Finset.mem_Ico]
      have hlo : -((n : ℝ) * (2 ^ n : ℝ)) ≤ (k₀ : ℝ) := by
        have hu_lo : -(n : ℝ) + 1 ≤ u := by linarith [(abs_lt.mp (by linarith : |u| < (n : ℝ) - 1)).1]
        have h1 : (-(n : ℝ) + 1) * (2 ^ n : ℝ) ≤ u * (2 ^ n : ℝ) := mul_le_mul_of_nonneg_right hu_lo h2n_pos.le
        have h2 : u * (2 ^ n : ℝ) - 1 < (k₀ : ℝ) := Int.sub_one_lt_floor _
        have h3 : (1 : ℝ) ≤ (2 ^ n : ℝ) := one_le_pow₀ (by norm_num)
        linarith
      have hhi : (k₀ : ℝ) < (n : ℝ) * (2 ^ n : ℝ) := by
        have hu_hi : u < (n : ℝ) := by linarith [(abs_lt.mp (by linarith : |u| < (n : ℝ))).2]
        have h1 : (k₀ : ℝ) ≤ u * (2 ^ n : ℝ) := Int.floor_le _
        have h2 : u * (2 ^ n : ℝ) < (n : ℝ) * (2 ^ n : ℝ) := mul_lt_mul_of_pos_right hu_hi h2n_pos
        linarith
      constructor
      · have hlo' : ((-(n : ℤ) * (2 ^ n : ℤ) : ℤ) : ℝ) ≤ (k₀ : ℝ) := by push_cast; linarith
        exact Int.cast_le.mp hlo'
      · have hhi' : (k₀ : ℝ) < (((n : ℤ) * (2 ^ n : ℤ) : ℤ) : ℝ) := by push_cast; linarith
        exact Int.cast_lt.mp hhi'
    have hu_in : u ∈ (cell n k₀).toSet := by
      simp only [cell, BoundedInterval.toSet, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq]
      exact ⟨(div_le_iff₀ h2n_pos).mpr (Int.floor_le _),
        (lt_div_iff₀ h2n_pos).mpr (by have := Int.lt_floor_add_one (u * (2 ^ n : ℝ)); push_cast; linarith)⟩
    have hstep_eq : stepFn n u = cellVal n k₀ := by
      dsimp only [stepFn]
      rw [Finset.sum_eq_single k₀]
      · simp [hu_in]
      · intro k _ hne
        have hnot : u ∉ (cell n k).toSet := Set.disjoint_left.mp (hcell_disj n k₀ k hne.symm) hu_in
        simp [hnot]
      · intro h; exact absurd hk₀_mem h
    rw [Real.dist_eq, hstep_eq, abs_of_nonpos (sub_nonpos.mpr (hcellVal_le n k₀ u hu_in))]
    have hlb : g u - ε / 2 ≤ cellVal n k₀ := by
      apply le_csInf
      · exact ⟨g (cell n k₀).a, (cell n k₀).a, ⟨le_rfl, (cell n k₀).hab⟩, rfl⟩
      rintro _ ⟨v, hv, rfl⟩
      have hdist : dist v u < δ := by
        rw [Real.dist_eq]
        simp only [cell, BoundedInterval.toSet, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hu_in
        have hlen : (cell n k₀).b - (cell n k₀).a = 1 / (2 ^ n : ℝ) := by
          simp only [cell]; push_cast; ring
        rw [abs_lt]; constructor <;> linarith [hv.1, hv.2, hu_in.1, hu_in.2]
      have hgdist := hδ hdist
      rw [Real.dist_eq, abs_lt] at hgdist
      linarith
    linarith
  have hmeas_n : ∀ n : ℕ, Measurable (fun V : Torus3 L → ℝ =>
      ∑ i : Torus3 L, stepFn n (unfoldedEigenvalues L E rhoE V i)) := fun n => by
    have hEq : (fun V : Torus3 L → ℝ => ∑ i : Torus3 L, stepFn n (unfoldedEigenvalues L E rhoE V i)) =
        fun V => ∑ k ∈ Finset.Ico (-(n : ℤ) * (2 ^ n : ℤ)) ((n : ℤ) * (2 ^ n : ℤ)),
          cellVal n k * (unfoldedMinorCount L Finset.univ E rhoE (cell n k) V : ℝ) := by
      funext V
      dsimp only [stepFn]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      exact_mod_cast card_unfoldedEigenvalues_eq_unfoldedMinorCount L V E rhoE (cell n k)
    rw [hEq]
    exact Finset.measurable_sum _ fun k _ =>
      (measurable_unfoldedMinorCount_real L Finset.univ E rhoE hrho (cell n k)).const_mul _
  exact measurable_of_tendsto_metrizable hmeas_n
    (tendsto_pi_nhds.mpr fun V => tendsto_finsetSum _ fun i _ => hstep_tendsto (unfoldedEigenvalues L E rhoE V i))

end Anderson3DGOE.Concrete
