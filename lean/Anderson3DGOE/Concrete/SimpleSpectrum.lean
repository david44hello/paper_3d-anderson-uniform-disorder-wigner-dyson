-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Defs.ConcreteModel
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Tactic

@[expose] public section

namespace Anderson3DGOE.Concrete

open scoped BigOperators Matrix
open MeasureTheory

/-! ### Almost-Sure Simplicity of Finite-Volume Anderson Spectra (Section 6, Proof of Corollary 1.2) -/

private lemma ae_eval_ne_zero_polynomial {Q : Polynomial ℝ} (hQ : Q ≠ 0) :
    ∀ᵐ (x : ℝ) ∂(volume : Measure ℝ), Polynomial.eval x Q ≠ 0 := by
  classical
  rw [ae_iff]
  refine Set.Finite.measure_zero (Q.roots.toFinset.finite_toSet.subset ?_) volume
  intro x hx
  simp only [Set.mem_setOf_eq, not_ne_iff] at hx
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ,
    Polynomial.IsRoot.def]
  exact hx

private lemma exists_ne_zero_and_eval_ne_zero {Q : Polynomial ℝ} (hQ : Q ≠ 0) :
    ∃ s : ℝ, s ≠ 0 ∧ Polynomial.eval s Q ≠ 0 := by
  have h1 : ∀ᵐ (s : ℝ) ∂(volume : Measure ℝ), s ≠ 0 := by
    simpa only [Polynomial.eval_X] using
      ae_eval_ne_zero_polynomial (Polynomial.X_ne_zero : (Polynomial.X : Polynomial ℝ) ≠ 0)
  have h2 : ∀ᵐ (s : ℝ) ∂(volume : Measure ℝ), Polynomial.eval s Q ≠ 0 :=
    ae_eval_ne_zero_polynomial hQ
  have hvol : (volume : Measure ℝ) ≠ 0 := by
    intro h
    have h0 : (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) = 0 := by simp [h]
    rw [Real.volume_Icc] at h0
    simp at h0
  haveI : (ae (volume : Measure ℝ)).NeBot := ae_neBot.mpr hvol
  exact (h1.and h2).exists

private def newtonTraceDet {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) : R :=
  (Matrix.of fun i j : Fin (Fintype.card ι) => Matrix.trace (M ^ (i.val + j.val))).det

private lemma map_newtonTraceDet {R S : Type*} [CommRing R] [CommRing S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : R →+* S) (M : Matrix ι ι R) :
    f (newtonTraceDet M) = newtonTraceDet (M.map f) := by
  unfold newtonTraceDet
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [AddMonoidHom.map_trace f, Matrix.map_pow]

private lemma newtonTraceDet_smul {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (c : R) (M : Matrix ι ι R) :
    newtonTraceDet (c • M) =
      (∏ i : Fin (Fintype.card ι), c ^ i.val) * newtonTraceDet M *
        (∏ j : Fin (Fintype.card ι), c ^ j.val) := by
  unfold newtonTraceDet
  have hmat :
      (Matrix.of fun i j : Fin (Fintype.card ι) => Matrix.trace ((c • M) ^ (i.val + j.val))) =
        Matrix.diagonal (fun i : Fin (Fintype.card ι) => c ^ i.val) *
          (Matrix.of fun i j : Fin (Fintype.card ι) => Matrix.trace (M ^ (i.val + j.val))) *
          Matrix.diagonal (fun j : Fin (Fintype.card ι) => c ^ j.val) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [smul_pow, Matrix.trace_smul, smul_eq_mul, pow_add]
    ring
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]

private lemma newtonTraceDet_eq_sq_det_vandermonde {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin (Fintype.card ι) ≃ ι) (M : Matrix ι ι R) (v : ι → R)
    (htr : ∀ m : ℕ, Matrix.trace (M ^ m) = ∑ x : ι, v x ^ m) :
    newtonTraceDet M = (Matrix.vandermonde (v ∘ e)).det * (Matrix.vandermonde (v ∘ e)).det := by
  unfold newtonTraceDet
  have hmat :
      (Matrix.of fun i j : Fin (Fintype.card ι) => Matrix.trace (M ^ (i.val + j.val))) =
        (Matrix.vandermonde (v ∘ e))ᵀ * Matrix.vandermonde (v ∘ e) := by
    ext i j
    rw [Matrix.of_apply, htr (i.val + j.val), Matrix.vandermonde_transpose_mul_vandermonde]
    simpa only [Function.comp_apply] using (e.sum_comp (fun x => v x ^ (i.val + j.val))).symm
  rw [hmat, Matrix.det_mul, Matrix.det_transpose]

private lemma trace_diagonal_pow {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → R) (m : ℕ) :
    Matrix.trace ((Matrix.diagonal w) ^ m) = ∑ x : ι, w x ^ m := by
  rw [Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

private lemma trace_isHermitian_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (m : ℕ) :
    Matrix.trace (A ^ m) = ∑ x : ι, hA.eigenvalues x ^ m := by
  let Φ := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hA.eigenvectorUnitary
  have hspec : A = Φ (Matrix.diagonal hA.eigenvalues) := by
    simpa [Φ, RCLike.ofReal_real_eq_id] using hA.spectral_theorem
  calc
    Matrix.trace (A ^ m)
        = Matrix.trace ((Φ (Matrix.diagonal hA.eigenvalues)) ^ m) :=
          congrArg (fun M : Matrix ι ι ℝ => Matrix.trace (M ^ m)) hspec
    _ = Matrix.trace (Φ (Matrix.diagonal (hA.eigenvalues ^ m))) := by
          rw [← map_pow, Matrix.diagonal_pow]
    _ = ∑ x : ι, hA.eigenvalues x ^ m := by
          dsimp only [Φ]
          rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
            Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
          rfl

private lemma newtonTraceDet_isHermitian_ne_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    newtonTraceDet A ≠ 0 ↔ Function.Injective hA.eigenvalues := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [newtonTraceDet_eq_sq_det_vandermonde e A hA.eigenvalues (trace_isHermitian_pow hA),
    mul_self_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
  exact e.injective_comp hA.eigenvalues

/-- Existence of a deterministic diagonal potential `V₀` (widely separated diagonal entries)
for which `andersonMatrix L V₀` has all `N = L^3` eigenvalues distinct. -/
theorem exists_simpleSpectrum_potential (L : ℕ) [NeZero L] :
    ∃ V₀ : Torus3 L → ℝ, HasSimpleSpectrum L V₀ := by
  let e : Fin (Fintype.card (Torus3 L)) ≃ Torus3 L := (Fintype.equivFin (Torus3 L)).symm
  let w : Torus3 L → ℝ := fun x => ((e.symm x).val : ℝ)
  let B_poly : Matrix (Torus3 L) (Torus3 L) (Polynomial ℝ) :=
    (hoppingMatrix L).map (fun r => Polynomial.C r * Polynomial.X) +
      Matrix.diagonal (fun x => Polynomial.C (w x))
  let Q : Polynomial ℝ := newtonTraceDet B_poly
  have hQ0 : Polynomial.eval 0 Q ≠ 0 := by
    change (Polynomial.evalRingHom (0 : ℝ)) (newtonTraceDet B_poly) ≠ 0
    rw [map_newtonTraceDet]
    have hB0 : B_poly.map (Polynomial.evalRingHom (0 : ℝ)) = Matrix.diagonal w := by
      ext x y
      by_cases hxy : x = y
      · subst hxy
        simp [B_poly]
      · simp [B_poly, hxy]
    rw [hB0, newtonTraceDet_eq_sq_det_vandermonde e (Matrix.diagonal w) w (trace_diagonal_pow w),
      mul_self_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
    intro i j hij
    simp only [Function.comp_apply, w, Equiv.symm_apply_apply, Nat.cast_inj] at hij
    exact Fin.ext hij
  have hQ : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hQ0
    exact hQ0 rfl
  obtain ⟨s, hs0, hQs⟩ := exists_ne_zero_and_eval_ne_zero hQ
  refine ⟨fun x => s⁻¹ * w x, ?_⟩
  rw [HasSimpleSpectrum, andersonEigenvalues, ← newtonTraceDet_isHermitian_ne_zero_iff]
  have hBs : B_poly.map (Polynomial.evalRingHom s) = s • hoppingMatrix L + Matrix.diagonal w := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp only [B_poly, Matrix.map_apply, Matrix.add_apply, Matrix.diagonal_apply_eq,
        Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
    · simp only [B_poly, Matrix.map_apply, Matrix.add_apply,
        Matrix.diagonal_apply_ne (fun x => Polynomial.C (w x)) hxy,
        Matrix.diagonal_apply_ne w hxy, Matrix.smul_apply, smul_eq_mul, add_zero,
        Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_zero,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
  have hand : andersonMatrix L (fun x => s⁻¹ * w x) =
      s⁻¹ • (B_poly.map (Polynomial.evalRingHom s)) := by
    rw [hBs]
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp only [andersonMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_apply_eq]
      rw [mul_add, inv_mul_cancel_left₀ hs0]
    · simp only [andersonMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_apply_ne _ hxy, add_zero]
      rw [inv_mul_cancel_left₀ hs0]
  rw [hand, newtonTraceDet_smul]
  have hprod : (∏ i : Fin (Fintype.card (Torus3 L)), (s⁻¹) ^ i.val) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact pow_ne_zero i.val (inv_ne_zero hs0)
  have hdetBs : newtonTraceDet (B_poly.map (Polynomial.evalRingHom s)) ≠ 0 := by
    rw [← map_newtonTraceDet]
    exact hQs
  exact mul_ne_zero (mul_ne_zero hprod hdetBs) hprod

private lemma continuous_mvPolynomial_eval {σ : Type*} (P : MvPolynomial σ ℝ) :
    Continuous fun V : σ → ℝ => MvPolynomial.eval V P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C] using continuous_const
  | add p q hp hq =>
    simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp =>
    simpa only [map_mul, MvPolynomial.eval_X] using hp.fun_mul (continuous_apply i)

private lemma ae_ne_zero_mvPolynomial_fin_volume :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℝ), P ≠ 0 →
      ∀ᵐ (V : Fin n → ℝ) ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)),
        MvPolynomial.eval V P ≠ 0
  | 0, P, hP => by
    have hC : P = MvPolynomial.C (P.coeff 0) := MvPolynomial.eq_C_of_isEmpty P
    have hc0 : P.coeff 0 ≠ 0 := by
      intro h0
      apply hP
      rw [hC, h0, map_zero]
    exact Filter.Eventually.of_forall fun V => by
      rw [hC, MvPolynomial.eval_C]
      exact hc0
  | n + 1, P, hP => by
    let Q : Polynomial (MvPolynomial (Fin n) ℝ) := MvPolynomial.finSuccEquiv ℝ n P
    have hQ : Q ≠ 0 := by
      intro h0
      apply hP
      exact (MvPolynomial.finSuccEquiv ℝ n).injective (h0.trans (map_zero _).symm)
    have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    have h_ih := ae_ne_zero_mvPolynomial_fin_volume n Q.leadingCoeff hlc
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have he_symm : ∀ z : ℝ × (Fin n → ℝ), e.symm z = Fin.cons z.1 z.2 :=
      fun z => Fin.insertNth_zero' z.1 z.2
    have hmeasV : MeasurableSet {V : Fin (n + 1) → ℝ | MvPolynomial.eval V P ≠ 0} :=
      (isOpen_ne_fun (continuous_mvPolynomial_eval P) continuous_const).measurableSet
    have hmeasz : MeasurableSet {z : ℝ × (Fin n → ℝ) | MvPolynomial.eval (e.symm z) P ≠ 0} :=
      e.symm.measurable hmeasV
    have hae_prod :
        ∀ᵐ (z : ℝ × (Fin n → ℝ))
          ∂((volume : Measure ℝ).prod (Measure.pi fun _ : Fin n => (volume : Measure ℝ))),
          MvPolynomial.eval (e.symm z) P ≠ 0 := by
      rw [Measure.ae_prod_iff_ae_ae hmeasz, Measure.ae_ae_comm hmeasz]
      filter_upwards [h_ih] with s hs
      have hQs : Polynomial.map (MvPolynomial.eval s) Q ≠ 0 := by
        intro hmap0
        apply hs
        have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff Q.natDegree) hmap0
        simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coeff_natDegree]
          using hcoeff
      filter_upwards [ae_eval_ne_zero_polynomial hQs] with y hy
      rw [he_symm (y, s), MvPolynomial.eval_eq_eval_mv_eval' s y P]
      exact hy
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0
    filter_upwards [hmp.quasiMeasurePreserving.ae hae_prod] with V hV
    change MvPolynomial.eval (e.symm (e V)) P ≠ 0 at hV
    rwa [e.symm_apply_apply] at hV

/-- The zero set of any nonzero multivariate real polynomial on a finite index type `ι` has
product Lebesgue measure zero. -/
theorem ae_ne_zero_mvPolynomial_pi_volume {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial ι ℝ) (hP : P ≠ 0) :
    ∀ᵐ (V : ι → ℝ) ∂(Measure.pi fun _ : ι => (volume : Measure ℝ)),
      MvPolynomial.eval V P ≠ 0 := by
  let f : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let P' : MvPolynomial (Fin (Fintype.card ι)) ℝ := MvPolynomial.rename f P
  have hP' : P' ≠ 0 := by
    intro h0
    apply hP
    exact MvPolynomial.rename_injective f f.injective (h0.trans (map_zero _).symm)
  have hae' := ae_ne_zero_mvPolynomial_fin_volume (Fintype.card ι) P' hP'
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card ι) => (volume : Measure ℝ)) f
  filter_upwards [hmp.quasiMeasurePreserving.ae hae'] with V hV
  have hcomp :
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => ℝ) f V) ∘ f = V := by
    ext i
    rw [Function.comp_apply]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) f V i
  dsimp only [P'] at hV
  rwa [MvPolynomial.eval_rename, hcomp] at hV

/-- Concrete Corollary 1.2 prerequisite: under the independent uniform site law `Unif[-λ, λ]`
(`λ > 0`), the finite-volume Anderson matrix `andersonMatrix L V` has simple spectrum almost surely. -/
theorem ae_hasSimpleSpectrum_uniformProductLaw (L : ℕ) [NeZero L] (lam : ℝ) (hlam : 0 < lam) :
    ∀ᵐ (V : Torus3 L → ℝ) ∂(uniformProductLaw L lam), HasSimpleSpectrum L V := by
  let _ := hlam
  let M_gen : Matrix (Torus3 L) (Torus3 L) (MvPolynomial (Torus3 L) ℝ) :=
    (hoppingMatrix L).map MvPolynomial.C + Matrix.diagonal MvPolynomial.X
  let D : MvPolynomial (Torus3 L) ℝ := newtonTraceDet M_gen
  have heval : ∀ V : Torus3 L → ℝ,
      MvPolynomial.eval V D = newtonTraceDet (andersonMatrix L V) := by
    intro V
    change (MvPolynomial.eval V) (newtonTraceDet M_gen) = newtonTraceDet (andersonMatrix L V)
    rw [map_newtonTraceDet]
    congr 1
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp [M_gen, andersonMatrix]
    · simp [M_gen, andersonMatrix, hxy]
  have hiff : ∀ V : Torus3 L → ℝ,
      HasSimpleSpectrum L V ↔ MvPolynomial.eval V D ≠ 0 := by
    intro V
    rw [heval V, HasSimpleSpectrum, andersonEigenvalues,
      newtonTraceDet_isHermitian_ne_zero_iff]
  obtain ⟨V₀, hV₀⟩ := exists_simpleSpectrum_potential L
  have hD : D ≠ 0 := by
    intro h0
    have hV₀' : MvPolynomial.eval V₀ D ≠ 0 := (hiff V₀).mp hV₀
    rw [h0, map_zero] at hV₀'
    exact hV₀' rfl
  have hae_vol :
      ∀ᵐ (V : Torus3 L → ℝ) ∂(Measure.pi fun _ : Torus3 L => (volume : Measure ℝ)),
        HasSimpleSpectrum L V := by
    filter_upwards [ae_ne_zero_mvPolynomial_pi_volume D hD] with V hV
    exact (hiff V).mpr hV
  let c : ENNReal := ENNReal.ofReal ((lam - -lam)⁻¹)
  haveI : IsFiniteMeasure (uniformSiteLaw lam) := ⟨by
    simp only [uniformSiteLaw, uniformIntervalLaw, Measure.smul_apply,
      Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top⟩
  have hlaw :
      uniformProductLaw L lam =
        (c ^ Fintype.card (Torus3 L)) •
          ((Measure.pi fun _ : Torus3 L => (volume : Measure ℝ)).restrict
            (Set.univ.pi fun _ => Set.Icc (-lam) lam)) := by
    unfold uniformProductLaw
    refine Measure.pi_eq fun s _ => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_pi_pi, Measure.pi_pi]
    simp only [uniformSiteLaw, uniformIntervalLaw, Measure.smul_apply, smul_eq_mul, c,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [hlaw]
  exact Measure.ae_smul_measure (ae_restrict_of_ae hae_vol) (c ^ Fintype.card (Torus3 L))

end Anderson3DGOE.Concrete
