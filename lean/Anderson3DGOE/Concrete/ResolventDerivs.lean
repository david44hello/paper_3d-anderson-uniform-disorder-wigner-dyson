-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Defs.ConcreteModel
public import Anderson3DGOE.Defs.PointProcess
public import Anderson3DGOE.Concrete.PoissonApprox
import Anderson3DGOE.Proofs.MatrixResolvent
import Anderson3DGOE.Proofs.ReplacementTaylor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

@[expose] public section

namespace Anderson3DGOE.Concrete

open scoped BigOperators Matrix
open MeasureTheory

/-! ### Concrete Rank-One Resolvent Uniform Bound & Third-Order Taylor Expansion (Section 6)

100% deterministic finite-dimensional matrix calculus for a single-site potential update
`w ↦ andersonMatrix L (Function.update V x (u_prefix + w))` at site `x ∈ Λ_L`.
-/

private lemma torusSites_pos (L : ℕ) [NeZero L] : (0 : ℝ) < (torusSites L : ℝ) := by
  unfold torusSites
  exact_mod_cast pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) 3

private lemma matrix_map_ofReal_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private lemma matrix_map_ofReal_diagonal {ι : Type*} [DecidableEq ι] (d : ι → ℝ) :
    (Matrix.diagonal d).map Complex.ofReal = Matrix.diagonal (fun i => (d i : ℂ)) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.diagonal, h]

private lemma matrix_map_ofReal_one {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι ℝ).map Complex.ofReal = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma matrix_inv_eq_of_mul_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hAB : A * B = 1) : A⁻¹ = B := by
  have hmul : A.det * B.det = 1 := by
    rw [← Matrix.det_mul, hAB, Matrix.det_one]
  have hdet : IsUnit A.det :=
    ⟨⟨A.det, B.det, hmul, by rw [mul_comm, hmul]⟩, rfl⟩
  calc A⁻¹ = A⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = A⁻¹ * (A * B) := by rw [hAB]
    _ = (A⁻¹ * A) * B := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * B := by rw [Matrix.nonsing_inv_mul A hdet]
    _ = B := Matrix.one_mul _

private lemma matrix_mul_comm_of_eq_one {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {A B : Matrix ι ι R} (hAB : A * B = 1) : B * A = 1 := by
  have hmul : A.det * B.det = 1 := by
    rw [← Matrix.det_mul, hAB, Matrix.det_one]
  have hdet : IsUnit A.det :=
    ⟨⟨A.det, B.det, hmul, by rw [mul_comm, hmul]⟩, rfl⟩
  have hinv : A⁻¹ = B := by
    calc A⁻¹ = A⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = A⁻¹ * (A * B) := by rw [hAB]
      _ = (A⁻¹ * A) * B := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * B := by rw [Matrix.nonsing_inv_mul A hdet]
      _ = B := Matrix.one_mul _
  rw [← hinv, Matrix.nonsing_inv_mul A hdet]

private lemma complex_real_sub_ne_zero (a : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    (a : ℂ) - z ≠ 0 := by
  intro h
  have him := congr_arg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at him
  exact hz him

private lemma inv_sub_mul_I_im_eq (a η : ℝ) :
    ((((a : ℂ) - (η : ℂ) * Complex.I)⁻¹)).im = η / (a ^ 2 + η ^ 2) := by
  rw [Complex.inv_im, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero,
    Complex.sub_im, Complex.mul_im, zero_mul, add_zero, zero_sub, neg_neg]
  ring

private lemma norm_inv_sub_mul_I_le (a η : ℝ) (hη : 0 < η) :
    ‖(((a : ℂ) - (η : ℂ) * Complex.I)⁻¹)‖ ≤ η⁻¹ := by
  have hge : η ≤ ‖(a : ℂ) - (η : ℂ) * Complex.I‖ := by
    have h1 := Complex.abs_im_le_norm ((a : ℂ) - (η : ℂ) * Complex.I)
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_sub, abs_neg,
      abs_of_pos hη] at h1
    exact h1
  rw [norm_inv]
  exact inv_anti₀ hη hge

/-- Spectral decomposition of `fullResolvent L V z` for `z.im ≠ 0`:
invertibility, trace formula, and diagonal formulas for `R` and `R^2`. -/
private lemma fullResolvent_spectral (L : ℕ) [NeZero L] (V : Torus3 L → ℝ)
    {z : ℂ} (hz : z.im ≠ 0) :
    let hA := andersonMatrix_isHermitian L V
    let M := (andersonMatrix L V).map Complex.ofReal - z • (1 : Matrix (Torus3 L) (Torus3 L) ℂ)
    let R := fullResolvent L V z
    M * R = 1 ∧ R * M = 1 ∧
    Matrix.trace R = ∑ i : Torus3 L, ((andersonEigenvalues L V i : ℂ) - z)⁻¹ ∧
    ∀ x : Torus3 L,
      (∀ i : Torus3 L, 0 ≤ (hA.eigenvectorBasis i x) ^ 2) ∧
      (∑ i : Torus3 L, (hA.eigenvectorBasis i x) ^ 2) = 1 ∧
      R x x = ∑ i : Torus3 L,
        (((hA.eigenvectorBasis i x) ^ 2 : ℝ) : ℂ) * ((andersonEigenvalues L V i : ℂ) - z)⁻¹ ∧
      (R ^ 2) x x = ∑ i : Torus3 L,
        (((hA.eigenvectorBasis i x) ^ 2 : ℝ) : ℂ) * (((andersonEigenvalues L V i : ℂ) - z)⁻¹) ^ 2 := by
  intro hA M R
  let U : Matrix (Torus3 L) (Torus3 L) ℝ := Matrix.of fun x i => hA.eigenvectorBasis i x
  have hUTU : Uᵀ * U = 1 := by
    ext i j
    have horth := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i j
    rw [PiLp.inner_apply] at horth
    simp [RCLike.inner_apply] at horth
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [← horth]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hUUT : U * Uᵀ = 1 := matrix_mul_comm_of_eq_one hUTU
  have hAU : andersonMatrix L V * U = U * Matrix.diagonal hA.eigenvalues := by
    ext x i
    have hmv := congr_fun (hA.mulVec_eigenvectorBasis i) x
    simp [Matrix.mulVec, dotProduct] at hmv
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [U, Matrix.of_apply]
    exact hmv.trans (mul_comm _ _)
  have hAspec : andersonMatrix L V = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    calc andersonMatrix L V = andersonMatrix L V * 1 := (Matrix.mul_one _).symm
      _ = andersonMatrix L V * (U * Uᵀ) := by rw [hUUT]
      _ = (andersonMatrix L V * U) * Uᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by rw [hAU]
  let Uc : Matrix (Torus3 L) (Torus3 L) ℂ := U.map Complex.ofReal
  have hUcTUc : Ucᵀ * Uc = 1 := by
    have h := congr_arg (Matrix.map · Complex.ofReal) hUTU
    rw [matrix_map_ofReal_mul, matrix_map_ofReal_one] at h
    exact h
  have hUcUcT : Uc * Ucᵀ = 1 := matrix_mul_comm_of_eq_one hUcTUc
  let D : Matrix (Torus3 L) (Torus3 L) ℂ :=
    Matrix.diagonal (fun i => (andersonEigenvalues L V i : ℂ) - z)
  let Dinv : Matrix (Torus3 L) (Torus3 L) ℂ :=
    Matrix.diagonal (fun i => ((andersonEigenvalues L V i : ℂ) - z)⁻¹)
  have hM_eq : M = Uc * D * Ucᵀ := by
    dsimp only [M]
    have hAc : (andersonMatrix L V).map Complex.ofReal =
        Uc * Matrix.diagonal (fun i => (andersonEigenvalues L V i : ℂ)) * Ucᵀ := by
      have h := congr_arg (Matrix.map · Complex.ofReal) hAspec
      rw [matrix_map_ofReal_mul, matrix_map_ofReal_mul, matrix_map_ofReal_diagonal] at h
      exact h
    rw [hAc]
    have hz1 : z • (1 : Matrix (Torus3 L) (Torus3 L) ℂ) =
        Uc * Matrix.diagonal (fun _ => z) * Ucᵀ := by
      rw [← hUcUcT]
      have hd : Matrix.diagonal (fun _ : Torus3 L => z) = z • (1 : Matrix (Torus3 L) (Torus3 L) ℂ) := by
        ext i j
        by_cases h : i = j <;> simp [Matrix.diagonal, Matrix.one_apply, h]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [hz1, ← sub_mul, ← mul_sub]
    congr 2
    ext i j
    by_cases h : i = j <;> simp [D, Matrix.diagonal, h]
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp [Matrix.diagonal, Matrix.one_apply,
        mul_inv_cancel₀ (complex_real_sub_ne_zero (andersonEigenvalues L V i) hz)]
    · simp [Matrix.diagonal, Matrix.one_apply, h]
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp [Matrix.diagonal, Matrix.one_apply,
        inv_mul_cancel₀ (complex_real_sub_ne_zero (andersonEigenvalues L V i) hz)]
    · simp [Matrix.diagonal, Matrix.one_apply, h]
  let Rcand : Matrix (Torus3 L) (Torus3 L) ℂ := Uc * Dinv * Ucᵀ
  have hMRcand : M * Rcand = 1 := by
    rw [hM_eq]
    dsimp only [Rcand]
    calc (Uc * D * Ucᵀ) * (Uc * Dinv * Ucᵀ)
        = Uc * D * (Ucᵀ * Uc) * Dinv * Ucᵀ := by simp only [Matrix.mul_assoc]
      _ = Uc * (D * Dinv) * Ucᵀ := by rw [hUcTUc, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDDinv, Matrix.mul_one, hUcUcT]
  have hRcandM : Rcand * M = 1 := by
    rw [hM_eq]
    dsimp only [Rcand]
    calc (Uc * Dinv * Ucᵀ) * (Uc * D * Ucᵀ)
        = Uc * Dinv * (Ucᵀ * Uc) * D * Ucᵀ := by simp only [Matrix.mul_assoc]
      _ = Uc * (Dinv * D) * Ucᵀ := by rw [hUcTUc, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDinvD, Matrix.mul_one, hUcUcT]
  have hReq : R = Rcand := matrix_inv_eq_of_mul_eq_one hMRcand
  refine ⟨by rw [hReq]; exact hMRcand, by rw [hReq]; exact hRcandM, ?_, ?_⟩
  · rw [hReq]
    dsimp only [Rcand]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUcTUc, Matrix.one_mul]
    simp [Matrix.trace, Matrix.diag, Dinv]
  · intro x
    refine ⟨fun i => sq_nonneg _, ?_, ?_, ?_⟩
    · have hx := congr_fun (congr_fun hUUT x) x
      simpa [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, sq] using hx
    · rw [hReq]
      dsimp only [Rcand, Dinv]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_diagonal]
      simp only [Uc, U, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply]
      push_cast
      ring
    · have hRsq : R ^ 2 = Uc * Matrix.diagonal (fun i => (((andersonEigenvalues L V i : ℂ) - z)⁻¹) ^ 2) * Ucᵀ := by
        rw [sq, hReq]
        dsimp only [Rcand]
        calc (Uc * Dinv * Ucᵀ) * (Uc * Dinv * Ucᵀ)
            = Uc * Dinv * (Ucᵀ * Uc) * Dinv * Ucᵀ := by simp only [Matrix.mul_assoc]
          _ = Uc * (Dinv * Dinv) * Ucᵀ := by rw [hUcTUc, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Uc * Matrix.diagonal (fun i => (((andersonEigenvalues L V i : ℂ) - z)⁻¹) ^ 2) * Ucᵀ := by
              congr 2
              dsimp only [Dinv]
              rw [Matrix.diagonal_mul_diagonal]
              congr 1
              ext i
              exact (sq _).symm
      rw [hRsq, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_diagonal]
      simp only [Uc, U, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply]
      push_cast
      ring

private lemma fullResolvent_diag_im_pos (L : ℕ) [NeZero L] (V : Torus3 L → ℝ)
    (x : Torus3 L) (u' η : ℝ) (hη : 0 < η) :
    0 < (fullResolvent L V ((u' : ℂ) + (η : ℂ) * Complex.I) x x).im := by
  have hz : ((u' : ℂ) + (η : ℂ) * Complex.I).im ≠ 0 := by simp [hη.ne']
  obtain ⟨_, _, _, hspec⟩ := fullResolvent_spectral L V hz
  obtain ⟨hw_nn, hw_sum, hRxx, _⟩ := hspec x
  rw [hRxx, Complex.im_sum]
  have hterm : ∀ i : Torus3 L,
      ((((andersonMatrix_isHermitian L V).eigenvectorBasis i x ^ 2 : ℝ) : ℂ) *
        ((andersonEigenvalues L V i : ℂ) - ((u' : ℂ) + (η : ℂ) * Complex.I))⁻¹).im =
      (andersonMatrix_isHermitian L V).eigenvectorBasis i x ^ 2 *
        (η / ((andersonEigenvalues L V i - u') ^ 2 + η ^ 2)) := by
    intro i
    have hsub : (andersonEigenvalues L V i : ℂ) - ((u' : ℂ) + (η : ℂ) * Complex.I) =
        ((andersonEigenvalues L V i - u' : ℝ) : ℂ) - (η : ℂ) * Complex.I := by
      push_cast; ring
    rw [hsub, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      inv_sub_mul_I_im_eq]
  simp_rw [hterm]
  have hex : ∃ i₀ : Torus3 L, 0 < (andersonMatrix_isHermitian L V).eigenvectorBasis i₀ x ^ 2 := by
    by_contra hall
    push_neg at hall
    have hzero : ∀ i : Torus3 L, (andersonMatrix_isHermitian L V).eigenvectorBasis i x ^ 2 = 0 :=
      fun i => le_antisymm (hall i) (hw_nn i)
    simp [hzero] at hw_sum
  obtain ⟨i₀, hi₀⟩ := hex
  have hterm_nn : ∀ i : Torus3 L, 0 ≤ (andersonMatrix_isHermitian L V).eigenvectorBasis i x ^ 2 *
      (η / ((andersonEigenvalues L V i - u') ^ 2 + η ^ 2)) := fun i =>
    mul_nonneg (hw_nn i) (div_nonneg hη.le (by positivity))
  have hterm_pos : 0 < (andersonMatrix_isHermitian L V).eigenvectorBasis i₀ x ^ 2 *
      (η / ((andersonEigenvalues L V i₀ - u') ^ 2 + η ^ 2)) :=
    mul_pos hi₀ (div_pos hη (by positivity))
  exact lt_of_lt_of_le hterm_pos
    (Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ i₀))

private lemma fullResolvent_diag_norm_le_inv (L : ℕ) [NeZero L] (V : Torus3 L → ℝ)
    (x : Torus3 L) (u' η : ℝ) (hη : 0 < η) :
    ‖fullResolvent L V ((u' : ℂ) + (η : ℂ) * Complex.I) x x‖ ≤ η⁻¹ := by
  have hz : ((u' : ℂ) + (η : ℂ) * Complex.I).im ≠ 0 := by simp [hη.ne']
  obtain ⟨_, _, _, hspec⟩ := fullResolvent_spectral L V hz
  obtain ⟨hw_nn, hw_sum, hRxx, _⟩ := hspec x
  rw [hRxx]
  calc ‖∑ i : Torus3 L,
        (((andersonMatrix_isHermitian L V).eigenvectorBasis i x ^ 2 : ℝ) : ℂ) *
          ((andersonEigenvalues L V i : ℂ) - ((u' : ℂ) + (η : ℂ) * Complex.I))⁻¹‖
      ≤ ∑ i : Torus3 L,
          ‖(((andersonMatrix_isHermitian L V).eigenvectorBasis i x ^ 2 : ℝ) : ℂ) *
            ((andersonEigenvalues L V i : ℂ) - ((u' : ℂ) + (η : ℂ) * Complex.I))⁻¹‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Torus3 L,
          (andersonMatrix_isHermitian L V).eigenvectorBasis i x ^ 2 * η⁻¹ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn i)]
        have hsub : (andersonEigenvalues L V i : ℂ) - ((u' : ℂ) + (η : ℂ) * Complex.I) =
            ((andersonEigenvalues L V i - u' : ℝ) : ℂ) - (η : ℂ) * Complex.I := by
          push_cast; ring
        rw [hsub]
        exact mul_le_mul_of_nonneg_left
          (norm_inv_sub_mul_I_le (andersonEigenvalues L V i - u') η hη) (hw_nn i)
    _ = (∑ i : Torus3 L, (andersonMatrix_isHermitian L V).eigenvectorBasis i x ^ 2) * η⁻¹ :=
        (Finset.sum_mul _ _ _).symm
    _ = η⁻¹ := by rw [hw_sum, one_mul]

private lemma fullResolvent_sq_diag_norm_le_inv_sq (L : ℕ) [NeZero L] (V : Torus3 L → ℝ)
    (x : Torus3 L) (u' η : ℝ) (hη : 0 < η) :
    ‖((fullResolvent L V ((u' : ℂ) + (η : ℂ) * Complex.I)) ^ 2) x x‖ ≤ η⁻¹ ^ 2 := by
  have hz : ((u' : ℂ) + (η : ℂ) * Complex.I).im ≠ 0 := by simp [hη.ne']
  obtain ⟨_, _, _, hspec⟩ := fullResolvent_spectral L V hz
  obtain ⟨hw_nn, hw_sum, _, hR2xx⟩ := hspec x
  rw [hR2xx]
  calc ‖∑ i : Torus3 L,
        (((andersonMatrix_isHermitian L V).eigenvectorBasis i x ^ 2 : ℝ) : ℂ) *
          (((andersonEigenvalues L V i : ℂ) - ((u' : ℂ) + (η : ℂ) * Complex.I))⁻¹) ^ 2‖
      ≤ ∑ i : Torus3 L,
          ‖(((andersonMatrix_isHermitian L V).eigenvectorBasis i x ^ 2 : ℝ) : ℂ) *
            (((andersonEigenvalues L V i : ℂ) - ((u' : ℂ) + (η : ℂ) * Complex.I))⁻¹) ^ 2‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Torus3 L,
          (andersonMatrix_isHermitian L V).eigenvectorBasis i x ^ 2 * η⁻¹ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn i), norm_pow]
        have hsub : (andersonEigenvalues L V i : ℂ) - ((u' : ℂ) + (η : ℂ) * Complex.I) =
            ((andersonEigenvalues L V i - u' : ℝ) : ℂ) - (η : ℂ) * Complex.I := by
          push_cast; ring
        rw [hsub]
        have hle := norm_inv_sub_mul_I_le (andersonEigenvalues L V i - u') η hη
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) (hw_nn i)
    _ = (∑ i : Torus3 L, (andersonMatrix_isHermitian L V).eigenvectorBasis i x ^ 2) * η⁻¹ ^ 2 :=
        (Finset.sum_mul _ _ _).symm
    _ = η⁻¹ ^ 2 := by rw [hw_sum, one_mul]

private lemma andersonMatrix_update_eq_rankOneUpdate (L : ℕ) [NeZero L]
    (V : Torus3 L → ℝ) (x : Torus3 L) (u₀ t : ℝ) (z : ℂ) :
    (andersonMatrix L (Function.update V x (u₀ + t))).map Complex.ofReal -
      z • (1 : Matrix (Torus3 L) (Torus3 L) ℂ) =
      rankOneUpdate
        ((andersonMatrix L (Function.update V x u₀)).map Complex.ofReal -
          z • (1 : Matrix (Torus3 L) (Torus3 L) ℂ)) x (t : ℂ) := by
  ext i j
  simp only [andersonMatrix, rankOneUpdate, Matrix.sub_apply, Matrix.add_apply,
    Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  rcases eq_or_ne i x with rfl | hi
  · rcases eq_or_ne j i with rfl | hj
    · simp only [Matrix.diagonal_apply_eq, Function.update_self, and_self, ite_true,
        Complex.ofReal_add]
      ring
    · simp [hj, Matrix.diagonal_apply_ne _ (Ne.symm hj)]
  · rcases eq_or_ne i j with rfl | hij
    · simp [hi, Matrix.diagonal_apply_eq, Function.update_of_ne hi]
    · simp [hi, Matrix.diagonal_apply_ne _ hij]

/-- Vertical Lipschitz + Sherman–Morrison rank-one uniform bound on the diagonal resolvent
`fullResolvent L (Function.update V x (u₀ + w)) z x x` over `|w| ≤ r` and `u ∈ [-R, R]`:
if there exists `w₀ ∈ [-r, r]` where the resolvent at height `y ≥ η = b / (N ρ_E)` is bounded
by `M_y` across `u ∈ [-R, R]`, and `2 r · (1 + y / η) M_y ≤ 1 / 2`, then at height `η` the
diagonal resolvent is bounded by `2 (1 + y / η) M_y` simultaneously for ALL `|w| ≤ r` and
ALL `u ∈ [-R, R]`. -/
theorem uniform_rankOne_resolvent_bound (L : ℕ) [NeZero L]
    (V : Torus3 L → ℝ) (x : Torus3 L) (u₀ E rhoE b y R r M_y : ℝ)
    (hrho : 0 < rhoE) (hb : 0 < b) (hr : 0 < r) (hMy : 0 ≤ M_y)
    (hηy : b / ((torusSites L : ℝ) * rhoE) ≤ y)
    (hsmall : 2 * r * ((1 + y / (b / ((torusSites L : ℝ) * rhoE))) * M_y) ≤ (1 : ℝ) / 2)
    (hExists : ∃ w₀ : ℝ, |w₀| ≤ r ∧ ∀ u ∈ Set.Icc (-R) R,
      ‖fullResolvent L (Function.update V x (u₀ + w₀))
        ((E : ℂ) + ((u / ((torusSites L : ℝ) * rhoE) : ℝ) : ℂ) + (y : ℂ) * Complex.I) x x‖ ≤ M_y) :
    ∀ w : ℝ, |w| ≤ r → ∀ u ∈ Set.Icc (-R) R,
      ‖fullResolvent L (Function.update V x (u₀ + w))
        ((E : ℂ) + ((u : ℂ) + (b : ℂ) * Complex.I) /
          ((((torusSites L : ℝ) * rhoE : ℝ) : ℂ))) x x‖ ≤
        2 * ((1 + y / (b / ((torusSites L : ℝ) * rhoE))) * M_y) := by
  have hNpos : (0 : ℝ) < (torusSites L : ℝ) := torusSites_pos L
  set Nrho : ℝ := (torusSites L : ℝ) * rhoE
  have hNrho : 0 < Nrho := mul_pos hNpos hrho
  set η : ℝ := b / Nrho
  have hη : 0 < η := div_pos hb hNrho
  have hy : 0 < y := lt_of_lt_of_le hη hηy
  obtain ⟨w₀, hw₀, hbound₀⟩ := hExists
  intro w hw u hu
  set u' : ℝ := E + u / Nrho
  set z_η : ℂ := (E : ℂ) + ((u : ℂ) + (b : ℂ) * Complex.I) / (Nrho : ℂ)
  set z_y : ℂ := (E : ℂ) + ((u / Nrho : ℝ) : ℂ) + (y : ℂ) * Complex.I
  have hz_η_eq : z_η = (u' : ℂ) + (η : ℂ) * Complex.I := by
    dsimp only [z_η, u', η]
    push_cast
    ring
  have hz_y_eq : z_y = (u' : ℂ) + (y : ℂ) * Complex.I := by
    dsimp only [z_y, u']
    push_cast
    ring
  have hz_η_im : z_η.im ≠ 0 := by
    rw [hz_η_eq]
    simp [hη.ne']
  have hz_y_im : z_y.im ≠ 0 := by
    rw [hz_y_eq]
    simp [hy.ne']
  set V₀ : Torus3 L → ℝ := Function.update V x (u₀ + w₀)
  set Vw : Torus3 L → ℝ := Function.update V x (u₀ + w)
  set R₀_η := fullResolvent L V₀ z_η
  set R₀_y := fullResolvent L V₀ z_y
  set Rw_η := fullResolvent L Vw z_η
  obtain ⟨hM₀R₀, hR₀M₀, _, hspec₀_η⟩ := fullResolvent_spectral L V₀ hz_η_im
  obtain ⟨_, _, _, hspec₀_y⟩ := fullResolvent_spectral L V₀ hz_y_im
  obtain ⟨hMwRw, _, _, _⟩ := fullResolvent_spectral L Vw hz_η_im
  obtain ⟨hw_nn, _, hR₀_η_diag, _⟩ := hspec₀_η x
  obtain ⟨_, _, hR₀_y_diag, _⟩ := hspec₀_y x
  have hR₀_y_le : ‖R₀_y x x‖ ≤ M_y := hbound₀ u hu
  have hsub_η : ∀ i : Torus3 L,
      (andersonEigenvalues L V₀ i : ℂ) - z_η =
        ((andersonEigenvalues L V₀ i - u' : ℝ) : ℂ) - (η : ℂ) * Complex.I := by
    intro i; rw [hz_η_eq]; push_cast; ring
  have hsub_y : ∀ i : Torus3 L,
      (andersonEigenvalues L V₀ i : ℂ) - z_y =
        ((andersonEigenvalues L V₀ i - u' : ℝ) : ℂ) - (y : ℂ) * Complex.I := by
    intro i; rw [hz_y_eq]; push_cast; ring
  have hdiff_le : ‖R₀_η x x - R₀_y x x‖ ≤ (y / η) * M_y := by
    have hdiff_eq : R₀_η x x - R₀_y x x =
        ∑ i : Torus3 L,
          (((andersonMatrix_isHermitian L V₀).eigenvectorBasis i x ^ 2 : ℝ) : ℂ) *
            ((((andersonEigenvalues L V₀ i - u' : ℝ) : ℂ) - (η : ℂ) * Complex.I)⁻¹ -
              (((andersonEigenvalues L V₀ i - u' : ℝ) : ℂ) - (y : ℂ) * Complex.I)⁻¹) := by
      dsimp only [R₀_η, R₀_y]
      rw [hR₀_η_diag, hR₀_y_diag, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsub_η i, hsub_y i, mul_sub]
    have him_eq : (R₀_y x x).im =
        ∑ i : Torus3 L,
          (andersonMatrix_isHermitian L V₀).eigenvectorBasis i x ^ 2 *
            ((((andersonEigenvalues L V₀ i - u' : ℝ) : ℂ) - (y : ℂ) * Complex.I)⁻¹).im := by
      dsimp only [R₀_y]
      rw [hR₀_y_diag, Complex.im_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsub_y i, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    have him_le : (R₀_y x x).im ≤ M_y :=
      le_trans (le_abs_self _) (le_trans (Complex.abs_im_le_norm _) hR₀_y_le)
    rw [hdiff_eq]
    calc ‖∑ i : Torus3 L,
          (((andersonMatrix_isHermitian L V₀).eigenvectorBasis i x ^ 2 : ℝ) : ℂ) *
            ((((andersonEigenvalues L V₀ i - u' : ℝ) : ℂ) - (η : ℂ) * Complex.I)⁻¹ -
              (((andersonEigenvalues L V₀ i - u' : ℝ) : ℂ) - (y : ℂ) * Complex.I)⁻¹)‖
        ≤ ∑ i : Torus3 L,
            ‖(((andersonMatrix_isHermitian L V₀).eigenvectorBasis i x ^ 2 : ℝ) : ℂ) *
              ((((andersonEigenvalues L V₀ i - u' : ℝ) : ℂ) - (η : ℂ) * Complex.I)⁻¹ -
                (((andersonEigenvalues L V₀ i - u' : ℝ) : ℂ) - (y : ℂ) * Complex.I)⁻¹)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : Torus3 L,
            (andersonMatrix_isHermitian L V₀).eigenvectorBasis i x ^ 2 *
              ((y / η) * ((((andersonEigenvalues L V₀ i - u' : ℝ) : ℂ) - (y : ℂ) * Complex.I)⁻¹).im) := by
          apply Finset.sum_le_sum
          intro i _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn i)]
          exact mul_le_mul_of_nonneg_left
            (Proofs.sec_6_resolvent_vertical_lipschitz_scalar (andersonEigenvalues L V₀ i) u' η y hη hηy)
            (hw_nn i)
      _ = (y / η) * (R₀_y x x).im := by
          rw [him_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (y / η) * M_y := mul_le_mul_of_nonneg_left him_le (div_nonneg hy.le hη.le)
  set M_η : ℝ := (1 + y / η) * M_y
  have hMη_nn : 0 ≤ M_η := mul_nonneg (by positivity) hMy
  have hR₀_η_le : ‖R₀_η x x‖ ≤ M_η := by
    have htri : ‖R₀_η x x‖ ≤ ‖R₀_η x x - R₀_y x x‖ + ‖R₀_y x x‖ := by
      simpa [sub_add_cancel] using norm_add_le (R₀_η x x - R₀_y x x) (R₀_y x x)
    dsimp only [M_η]
    linarith
  have hw_dist : ‖(w : ℂ) - (w₀ : ℂ)‖ ≤ 2 * r := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |w - w₀| ≤ |w| + |w₀| := by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le w (-w₀)
    linarith
  have hsmall_w : ‖(w : ℂ) - (w₀ : ℂ)‖ * M_η ≤ (1 : ℝ) / 2 :=
    le_trans (mul_le_mul_of_nonneg_right hw_dist hMη_nn) hsmall
  have hprod_le : ‖((w : ℂ) - (w₀ : ℂ)) * R₀_η x x‖ ≤ (1 : ℝ) / 2 := by
    rw [norm_mul]
    exact le_trans (mul_le_mul_of_nonneg_left hR₀_η_le (norm_nonneg _)) hsmall_w
  have hdenom : 1 + ((w : ℂ) - (w₀ : ℂ)) * R₀_η x x ≠ 0 := by
    intro h0
    have hneg : ((w : ℂ) - (w₀ : ℂ)) * R₀_η x x = -1 := eq_neg_of_add_eq_zero_right h0
    have h1 : ‖((w : ℂ) - (w₀ : ℂ)) * R₀_η x x‖ = 1 := by rw [hneg, norm_neg, norm_one]
    linarith
  set M₀ : Matrix (Torus3 L) (Torus3 L) ℂ :=
    (andersonMatrix L (Function.update V x u₀)).map Complex.ofReal -
      z_η • (1 : Matrix (Torus3 L) (Torus3 L) ℂ)
  rw [andersonMatrix_update_eq_rankOneUpdate L V x u₀ w₀ z_η] at hM₀R₀ hR₀M₀
  rw [andersonMatrix_update_eq_rankOneUpdate L V x u₀ w z_η] at hMwRw
  have hsm := Proofs.sec_6_sherman_morrison_diag M₀ R₀_η Rw_η x (w₀ : ℂ) (w : ℂ)
    hM₀R₀ hMwRw hR₀M₀ hdenom
  exact Proofs.sec_6_rank_one_uniform_bound (R₀_η x x) (Rw_η x x) (w₀ : ℂ) (w : ℂ) M_η
    hMη_nn hR₀_η_le hsmall_w hsm

/-! ### Full-Matrix Rank-One Sherman–Morrison Identities and Calculus Helpers -/

private def rankOneBasis {ι : Type*} [DecidableEq ι] (x : ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if i = x ∧ j = x then 1 else 0

private lemma rankOneBasis_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι) (B : Matrix ι ι ℂ) (i j : ι) :
    (rankOneBasis x * B) i j = if i = x then B x j else 0 := by
  simp only [Matrix.mul_apply, rankOneBasis, Matrix.of_apply]
  by_cases hi : i = x <;> simp [hi, ite_mul]

private lemma mul_rankOneBasis_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (x : ι) (B : Matrix ι ι ℂ) (i j : ι) :
    (A * rankOneBasis x * B) i j = A i x * B x j := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp [rankOneBasis_mul_apply, mul_ite]

private lemma rankOneBasis_mul_mul_rankOneBasis_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℂ) (x : ι) :
    rankOneBasis x * (R * rankOneBasis x * R) = R x x • (rankOneBasis x * R) := by
  ext i j
  rw [rankOneBasis_mul_apply, Matrix.smul_apply, smul_eq_mul,
    rankOneBasis_mul_apply, mul_rankOneBasis_mul_apply]
  split_ifs <;> ring

private lemma trace_mul_rankOneBasis_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℂ) (x : ι) :
    Matrix.trace (R * rankOneBasis x * R) = (R ^ 2) x x := by
  rw [Matrix.trace, sq, Matrix.mul_apply]
  simp only [Matrix.diag, mul_rankOneBasis_mul_apply]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma rankOneUpdate_add {ι : Type*} [DecidableEq ι]
    (M₀ : Matrix ι ι ℂ) (x : ι) (w h : ℂ) :
    rankOneUpdate M₀ x (w + h) = rankOneUpdate M₀ x w + h • rankOneBasis x := by
  ext i j
  by_cases hi : i = x <;> by_cases hj : j = x <;>
    simp [rankOneUpdate, rankOneBasis, hi, hj, add_assoc]

private lemma sherman_morrison_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A R R' : Matrix ι ι ℂ} {x : ι} {h : ℂ}
    (hAR : A * R = 1)
    (hR'A : R' * (A + h • rankOneBasis x) = 1)
    (hdenom : 1 + h * R x x ≠ 0) :
    R' = R - (h / (1 + h * R x x)) • (R * rankOneBasis x * R) := by
  set c : ℂ := h / (1 + h * R x x)
  set S : Matrix ι ι ℂ := R - c • (R * rankOneBasis x * R)
  have h1 : A * (R * rankOneBasis x * R) = rankOneBasis x * R := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hAR, Matrix.one_mul]
  have h2 : rankOneBasis x * (R * rankOneBasis x * R) = R x x • (rankOneBasis x * R) :=
    rankOneBasis_mul_mul_rankOneBasis_mul R x
  have hAS : (A + h • rankOneBasis x) * S = 1 := by
    dsimp only [S]
    rw [add_mul, mul_sub, mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, hAR, h1, h2, smul_smul, smul_smul]
    have hcoeff : h - c - h * (c * R x x) = 0 := by
      dsimp only [c]
      field_simp [hdenom]
      ring
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply]
    linear_combination hcoeff * (rankOneBasis x * R) i j
  calc R' = R' * 1 := (Matrix.mul_one _).symm
    _ = R' * ((A + h • rankOneBasis x) * S) := by rw [hAS]
    _ = (R' * (A + h • rankOneBasis x)) * S := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * S := by rw [hR'A]
    _ = S := Matrix.one_mul _

/-- Exact algebraic finite-difference identities for `Tr R`, `- (R^2)_{xx}`, and
`2 R_{xx} (R^2)_{xx}` under a real rank-one perturbation `w ↦ w + h`. -/
private lemma rankOne_resolvent_finite_diffs (L : ℕ) [NeZero L]
    (V : Torus3 L → ℝ) (x : Torus3 L) (u₀ w h u' η : ℝ) (hη : 0 < η) :
    let z : ℂ := (u' : ℂ) + (η : ℂ) * Complex.I
    let R := fullResolvent L (Function.update V x (u₀ + w)) z
    let R' := fullResolvent L (Function.update V x (u₀ + (w + h))) z
    let r := R x x
    let r' := R' x x
    let s := (R ^ 2) x x
    let s' := (R' ^ 2) x x
    Matrix.trace R' - Matrix.trace R - (h : ℂ) * (-s) = (h : ℂ) ^ 2 * s * r' ∧
    (-s') - (-s) - (h : ℂ) * (2 * r * s) = -(h : ℂ) ^ 2 * s * (2 * r * r' + r' ^ 2) ∧
    (2 * r' * s') - (2 * r * s) - (h : ℂ) * (-6 * r ^ 2 * s) =
      (h : ℂ) ^ 2 * r * s * (6 * r * r' + 6 * r' ^ 2 - 2 * (h : ℂ) * r' ^ 3) := by
  intro z R R' r r' s s'
  have hz : z.im ≠ 0 := by simp [z, hη.ne']
  obtain ⟨hAR, _, _, _⟩ := fullResolvent_spectral L (Function.update V x (u₀ + w)) hz
  obtain ⟨_, hR'A', _, _⟩ := fullResolvent_spectral L (Function.update V x (u₀ + (w + h))) hz
  have hRim : 0 < r.im := fullResolvent_diag_im_pos L (Function.update V x (u₀ + w)) x u' η hη
  have hdenom : 1 + (h : ℂ) * r ≠ 0 := by
    by_cases hh : h = 0
    · simp [hh]
    · intro h0
      have him := congr_arg Complex.im h0
      simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, zero_add, Complex.zero_im] at him
      exact (mul_ne_zero hh hRim.ne') him
  set M₀ : Matrix (Torus3 L) (Torus3 L) ℂ :=
    (andersonMatrix L (Function.update V x u₀)).map Complex.ofReal -
      z • (1 : Matrix (Torus3 L) (Torus3 L) ℂ)
  rw [andersonMatrix_update_eq_rankOneUpdate L V x u₀ w z] at hAR
  rw [andersonMatrix_update_eq_rankOneUpdate L V x u₀ (w + h) z, Complex.ofReal_add,
    rankOneUpdate_add] at hR'A'
  have hsm : R' = R - ((h : ℂ) / (1 + (h : ℂ) * r)) • (R * rankOneBasis x * R) :=
    sherman_morrison_matrix hAR hR'A' hdenom
  set q : ℂ := (1 + (h : ℂ) * r)⁻¹
  have hq : (1 + (h : ℂ) * r) * q = 1 := mul_inv_cancel₀ hdenom
  have hr' : r' = r * q := by
    dsimp only [r']
    rw [hsm]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_rankOneBasis_mul_apply,
      div_eq_mul_inv]
    change r - (h : ℂ) * q * (r * r) = r * q
    linear_combination -r * hq
  have htr : Matrix.trace R' - Matrix.trace R = -((h : ℂ) * q) * s := by
    rw [hsm, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, trace_mul_rankOneBasis_mul,
      div_eq_mul_inv]
    change (Matrix.trace R - (h : ℂ) * q * s) - Matrix.trace R = -((h : ℂ) * q) * s
    ring
  have hs' : s' = s * q ^ 2 := by
    dsimp only [s', s]
    rw [hsm, sq, sq, sub_mul, mul_sub, mul_sub]
    simp only [Matrix.sub_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    have hA_mat : R * (R * rankOneBasis x * R) = (R * R) * rankOneBasis x * R := by
      simp only [Matrix.mul_assoc]
    have hB_mat : (R * rankOneBasis x * R) * R = R * rankOneBasis x * (R * R) := by
      simp only [Matrix.mul_assoc]
    have hC_mat : (R * rankOneBasis x * R) * (R * rankOneBasis x * R) =
        R * rankOneBasis x * ((R * R) * rankOneBasis x * R) := by
      simp only [Matrix.mul_assoc]
    rw [hA_mat, hB_mat, hC_mat]
    simp only [mul_rankOneBasis_mul_apply, div_eq_mul_inv]
    change (R * R) x x - (h : ℂ) * q * ((R * R) x x * r) -
        ((h : ℂ) * q * (r * (R * R) x x) -
          (h : ℂ) * q * ((h : ℂ) * q * (r * ((R * R) x x * r)))) =
      (R * R) x x * q ^ 2
    linear_combination -((R * R) x x) * (1 - (h : ℂ) * r * q + q) * hq
  refine ⟨?_, ?_, ?_⟩
  · rw [htr, hr']
    linear_combination -(h : ℂ) * s * hq
  · rw [hs', hr']
    linear_combination s * (((h : ℂ) * r - 1) * q + (2 * (h : ℂ) * r - 1)) * hq
  · rw [hs', hr']
    linear_combination
      2 * r * s *
        (((h : ℂ) ^ 2 * r ^ 2 - (h : ℂ) * r + 1) * q ^ 2 +
          (1 - 2 * (h : ℂ) * r) * q + (1 - 3 * (h : ℂ) * r)) * hq

private lemma hasDerivAt_of_sq_remainder {G : ℝ → ℝ} {w G' C : ℝ} (hC : 0 ≤ C)
    (hrem : ∀ h : ℝ, |h| ≤ 1 → |G (w + h) - G w - h * G'| ≤ C * h ^ 2) :
    HasDerivAt G G' w := by
  rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < min 1 (ε / (C + 1)) := lt_min one_pos (div_pos hε (by linarith))
  filter_upwards [Metric.ball_mem_nhds w hδ] with y hy
  have habs : |y - w| < min 1 (ε / (C + 1)) := by
    simpa [Metric.mem_ball, Real.dist_eq] using hy
  have habs1 : |y - w| ≤ 1 := (lt_of_lt_of_le habs (min_le_left _ _)).le
  have habsε : |y - w| < ε / (C + 1) := lt_of_lt_of_le habs (min_le_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  simp only [Real.norm_eq_abs, smul_eq_mul]
  by_cases hyw : y = w
  · simp [hyw, hε]
  · have hpos : 0 < |y - w| := abs_pos.mpr (sub_ne_zero.mpr hyw)
    have hrem' := hrem (y - w) habs1
    have hwy : w + (y - w) = y := by ring
    rw [hwy] at hrem'
    calc |y - w|⁻¹ * |G y - G w - (y - w) * G'|
        ≤ |y - w|⁻¹ * (C * (y - w) ^ 2) :=
          mul_le_mul_of_nonneg_left hrem' (inv_nonneg.mpr hpos.le)
      _ = C * |y - w| := by
          rw [← sq_abs (y - w), sq]
          calc |y - w|⁻¹ * (C * (|y - w| * |y - w|))
              = C * ((|y - w|⁻¹ * |y - w|) * |y - w|) := by ring
            _ = C * |y - w| := by rw [inv_mul_cancel₀ hpos.ne', one_mul]
      _ ≤ (C + 1) * |y - w| := by nlinarith
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left habsε (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma integral_sq_remainder_bound
    {f g0 g1 g2 : ℝ → ℝ} {c_scale h C₀ : ℝ}
    (hc : 0 ≤ c_scale)
    (hf : IsNonnegCompactCont f)
    (hg0 : Continuous g0) (hg1 : Continuous g1) (hg2 : Continuous g2)
    (hpt : ∀ u : ℝ, |g1 u - g0 u - h * g2 u| ≤ C₀ * h ^ 2) :
    |(c_scale * ∫ u : ℝ, f u * g1 u) - (c_scale * ∫ u : ℝ, f u * g0 u) -
      h * (c_scale * ∫ u : ℝ, f u * g2 u)| ≤
      (c_scale * C₀ * ∫ u : ℝ, f u) * h ^ 2 := by
  have hint0 : Integrable (fun u : ℝ => f u * g0 u) volume :=
    (hf.1.mul hg0).integrable_of_hasCompactSupport
      (hf.2.1.mul_right : HasCompactSupport (f * g0))
  have hint1 : Integrable (fun u : ℝ => f u * g1 u) volume :=
    (hf.1.mul hg1).integrable_of_hasCompactSupport
      (hf.2.1.mul_right : HasCompactSupport (f * g1))
  have hint2 : Integrable (fun u : ℝ => f u * g2 u) volume :=
    (hf.1.mul hg2).integrable_of_hasCompactSupport
      (hf.2.1.mul_right : HasCompactSupport (f * g2))
  have hintf : Integrable f volume :=
    hf.1.integrable_of_hasCompactSupport hf.2.1
  have hcomb :
      (c_scale * ∫ u : ℝ, f u * g1 u) - (c_scale * ∫ u : ℝ, f u * g0 u) -
        h * (c_scale * ∫ u : ℝ, f u * g2 u) =
      c_scale * ∫ u : ℝ, f u * (g1 u - g0 u - h * g2 u) := by
    have hint10 : Integrable (fun u : ℝ => f u * g1 u - f u * g0 u) volume := hint1.sub hint0
    have hint2h : Integrable (fun u : ℝ => h * (f u * g2 u)) volume := hint2.const_mul h
    have hsub : (∫ u : ℝ, f u * g1 u) - (∫ u : ℝ, f u * g0 u) -
        h * (∫ u : ℝ, f u * g2 u) =
        ∫ u : ℝ, f u * (g1 u - g0 u - h * g2 u) := by
      rw [← MeasureTheory.integral_const_mul h (fun u => f u * g2 u),
        ← MeasureTheory.integral_sub hint1 hint0,
        ← MeasureTheory.integral_sub hint10 hint2h]
      congr 1
      ext u
      ring
    rw [← hsub]
    ring
  rw [hcomb, abs_mul, abs_of_nonneg hc]
  let gd : ℝ → ℝ := fun u => g1 u - g0 u - h * g2 u
  have hint_diff : Integrable (fun u : ℝ => f u * (g1 u - g0 u - h * g2 u)) volume :=
    (hf.1.mul ((hg1.sub hg0).sub (continuous_const.mul hg2))).integrable_of_hasCompactSupport
      (hf.2.1.mul_right : HasCompactSupport (f * gd))
  have hint_abs : Integrable (fun u : ℝ => |f u * (g1 u - g0 u - h * g2 u)|) volume := by
    simpa only [Real.norm_eq_abs] using hint_diff.norm
  have habs_le : |∫ u : ℝ, f u * (g1 u - g0 u - h * g2 u)| ≤
      ∫ u : ℝ, |f u * (g1 u - g0 u - h * g2 u)| := by
    simpa only [Real.norm_eq_abs] using
      MeasureTheory.norm_integral_le_integral_norm
        (fun u : ℝ => f u * (g1 u - g0 u - h * g2 u))
  have hmono : (∫ u : ℝ, |f u * (g1 u - g0 u - h * g2 u)|) ≤
      ∫ u : ℝ, f u * (C₀ * h ^ 2) := by
    apply MeasureTheory.integral_mono hint_abs (hintf.mul_const (C₀ * h ^ 2))
    intro u
    dsimp only
    rw [abs_mul, abs_of_nonneg (hf.2.2 u)]
    exact mul_le_mul_of_nonneg_left (hpt u) (hf.2.2 u)
  calc c_scale * |∫ u : ℝ, f u * (g1 u - g0 u - h * g2 u)|
      ≤ c_scale * ∫ u : ℝ, f u * (C₀ * h ^ 2) :=
        mul_le_mul_of_nonneg_left (le_trans habs_le hmono) hc
    _ = (c_scale * C₀ * ∫ u : ℝ, f u) * h ^ 2 := by
        rw [MeasureTheory.integral_mul_const]
        ring

private lemma nonneg_on_Icc_of_hasDerivAt_nonneg {φ φ' : ℝ → ℝ} {r : ℝ}
    (h0 : 0 ≤ φ 0)
    (hderiv : ∀ t ∈ Set.Icc 0 r, HasDerivAt φ (φ' t) t)
    (hnonneg : ∀ t ∈ Set.Icc 0 r, 0 ≤ φ' t) :
    ∀ t ∈ Set.Icc 0 r, 0 ≤ φ t := by
  have hmono : MonotoneOn φ (Set.Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t (interior_subset ht)).deriv]
      exact hnonneg t (interior_subset ht)
  intro t ht
  exact le_trans h0 (hmono ⟨le_rfl, le_trans ht.1 ht.2⟩ ht ht.1)

private lemma taylor_third_order_upper {g g1 g2 g3 : ℝ → ℝ} {r M3 : ℝ}
    (hg : ∀ t ∈ Set.Icc 0 r, HasDerivAt g (g1 t) t)
    (hg1 : ∀ t ∈ Set.Icc 0 r, HasDerivAt g1 (g2 t) t)
    (hg2 : ∀ t ∈ Set.Icc 0 r, HasDerivAt g2 (g3 t) t)
    (hM3 : ∀ t ∈ Set.Icc 0 r, g3 t ≤ M3) :
    ∀ w ∈ Set.Icc 0 r,
      g w - (g 0 + g1 0 * w + (g2 0 / 2) * w ^ 2) ≤ (M3 / 6) * w ^ 3 := by
  have hsq : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := fun t => by
    have h := (hasDerivAt_id t).mul (hasDerivAt_id t)
    have hf : (id * id : ℝ → ℝ) = fun s => s ^ 2 := funext fun s => (sq s).symm
    have hd : (1 : ℝ) * id t + id t * 1 = 2 * t := by simp only [id_eq]; ring
    rwa [hf, hd] at h
  have hcb : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := fun t => by
    have h := (hsq t).mul (hasDerivAt_id t)
    have hf : ((fun s : ℝ => s ^ 2) * id) = fun s => s ^ 3 := funext fun s => by
      change s ^ 2 * s = s ^ 3; ring
    have hd : 2 * t * id t + t ^ 2 * 1 = 3 * t ^ 2 := by simp only [id_eq]; ring
    rwa [hf, hd] at h
  let φ2 : ℝ → ℝ := fun t => M3 * t - g2 t + g2 0
  let φ1 : ℝ → ℝ := fun t => (M3 / 2) * t ^ 2 - g1 t + g1 0 + g2 0 * t
  let φ0 : ℝ → ℝ := fun t => (M3 / 6) * t ^ 3 - g t + g 0 + g1 0 * t + (g2 0 / 2) * t ^ 2
  have hφ2_nn : ∀ t ∈ Set.Icc 0 r, 0 ≤ φ2 t := by
    apply nonneg_on_Icc_of_hasDerivAt_nonneg (φ' := fun t => M3 - g3 t)
    · dsimp only [φ2]; linarith
    · intro t ht
      have hlin : HasDerivAt (fun s : ℝ => M3 * s) M3 t := by
        simpa using (hasDerivAt_id t).const_mul M3
      convert (hlin.sub (hg2 t ht)).add (hasDerivAt_const t (g2 0)) using 1
      ring
    · intro t ht
      linarith [hM3 t ht]
  have hφ1_nn : ∀ t ∈ Set.Icc 0 r, 0 ≤ φ1 t := by
    apply nonneg_on_Icc_of_hasDerivAt_nonneg (φ' := φ2)
    · dsimp only [φ1]; ring_nf; linarith
    · intro t ht
      have h1 : HasDerivAt (fun s : ℝ => (M3 / 2) * s ^ 2) (M3 * t) t := by
        convert (hsq t).const_mul (M3 / 2) using 1
        ring
      have h2 : HasDerivAt (fun s : ℝ => g2 0 * s) (g2 0) t := by
        simpa using (hasDerivAt_id t).const_mul (g2 0)
      convert ((h1.sub (hg1 t ht)).add (hasDerivAt_const t (g1 0))).add h2 using 1
      dsimp only [φ2]; ring
    · exact hφ2_nn
  have hφ0_nn : ∀ t ∈ Set.Icc 0 r, 0 ≤ φ0 t := by
    apply nonneg_on_Icc_of_hasDerivAt_nonneg (φ' := φ1)
    · dsimp only [φ0]; ring_nf; linarith
    · intro t ht
      have h1 : HasDerivAt (fun s : ℝ => (M3 / 6) * s ^ 3) ((M3 / 2) * t ^ 2) t := by
        convert (hcb t).const_mul (M3 / 6) using 1
        ring
      have h2 : HasDerivAt (fun s : ℝ => g1 0 * s) (g1 0) t := by
        simpa using (hasDerivAt_id t).const_mul (g1 0)
      have h3 : HasDerivAt (fun s : ℝ => (g2 0 / 2) * s ^ 2) (g2 0 * t) t := by
        convert (hsq t).const_mul (g2 0 / 2) using 1
        ring
      convert (((h1.sub (hg t ht)).add (hasDerivAt_const t (g 0))).add h2).add h3 using 1
      dsimp only [φ1]; ring
    · exact hφ1_nn
  intro w hw
  have h := hφ0_nn w hw
  dsimp only [φ0] at h
  linarith

private lemma taylor_third_order_abs {g g1 g2 g3 : ℝ → ℝ} {r M3 : ℝ}
    (hg : ∀ t : ℝ, |t| ≤ r → HasDerivAt g (g1 t) t)
    (hg1 : ∀ t : ℝ, |t| ≤ r → HasDerivAt g1 (g2 t) t)
    (hg2 : ∀ t : ℝ, |t| ≤ r → HasDerivAt g2 (g3 t) t)
    (hM3 : ∀ t : ℝ, |t| ≤ r → |g3 t| ≤ M3) :
    ∀ w : ℝ, |w| ≤ r →
      |g w - (g 0 + g1 0 * w + (g2 0 / 2) * w ^ 2)| ≤ (M3 / 6) * |w| ^ 3 := by
  intro w hw
  rcases le_total 0 w with hw0 | hw0
  · have hwIcc : w ∈ Set.Icc 0 r := ⟨hw0, (abs_of_nonneg hw0) ▸ hw⟩
    have hup := taylor_third_order_upper
      (fun t ht => hg t (by rw [abs_of_nonneg ht.1]; exact ht.2))
      (fun t ht => hg1 t (by rw [abs_of_nonneg ht.1]; exact ht.2))
      (fun t ht => hg2 t (by rw [abs_of_nonneg ht.1]; exact ht.2))
      (fun t ht => le_trans (le_abs_self _) (hM3 t (by rw [abs_of_nonneg ht.1]; exact ht.2)))
      w hwIcc
    have hlo := taylor_third_order_upper
      (fun t ht => (hg t (by rw [abs_of_nonneg ht.1]; exact ht.2)).neg)
      (fun t ht => (hg1 t (by rw [abs_of_nonneg ht.1]; exact ht.2)).neg)
      (fun t ht => (hg2 t (by rw [abs_of_nonneg ht.1]; exact ht.2)).neg)
      (fun t ht => le_trans (neg_le_abs _) (hM3 t (by rw [abs_of_nonneg ht.1]; exact ht.2)))
      w hwIcc
    simp only [Pi.neg_apply] at hlo
    rw [abs_of_nonneg hw0, abs_le]
    constructor <;> linarith
  · have hnwIcc : -w ∈ Set.Icc 0 r := ⟨neg_nonneg.mpr hw0, (abs_of_nonpos hw0) ▸ hw⟩
    have hmem_neg : ∀ t ∈ Set.Icc 0 r, |-t| ≤ r := fun t ht => by
      rw [abs_neg, abs_of_nonneg ht.1]; exact ht.2
    have hg_neg : ∀ t ∈ Set.Icc 0 r, HasDerivAt (fun s => g (-s)) (-g1 (-t)) t := fun t ht => by
      have h := (hg (-t) (hmem_neg t ht)).comp t (hasDerivAt_neg t)
      rw [show g1 (-t) * -1 = -g1 (-t) by ring] at h
      exact h
    have hg1_neg : ∀ t ∈ Set.Icc 0 r, HasDerivAt (fun s => -g1 (-s)) (g2 (-t)) t := fun t ht => by
      have h := ((hg1 (-t) (hmem_neg t ht)).comp t (hasDerivAt_neg t)).neg
      rw [show -(g2 (-t) * -1) = g2 (-t) by ring] at h
      exact h
    have hg2_neg : ∀ t ∈ Set.Icc 0 r, HasDerivAt (fun s => g2 (-s)) (-g3 (-t)) t := fun t ht => by
      have h := (hg2 (-t) (hmem_neg t ht)).comp t (hasDerivAt_neg t)
      rw [show g3 (-t) * -1 = -g3 (-t) by ring] at h
      exact h
    have hup := taylor_third_order_upper hg_neg hg1_neg hg2_neg
      (fun t ht => le_trans (neg_le_abs _) (hM3 (-t) (hmem_neg t ht))) (-w) hnwIcc
    have hlo := taylor_third_order_upper
      (fun t ht => (hg_neg t ht).neg)
      (fun t ht => (hg1_neg t ht).neg)
      (fun t ht => (hg2_neg t ht).neg)
      (fun t ht => by
        rw [neg_neg]
        exact le_trans (le_abs_self _) (hM3 (-t) (hmem_neg t ht)))
      (-w) hnwIcc
    simp only [Pi.neg_apply, neg_neg, neg_zero, neg_mul_neg, mul_neg, neg_mul, neg_sq, neg_div] at hup hlo
    rw [abs_of_nonpos hw0, abs_le]
    constructor <;> linarith

/-- Third-order Taylor bound for `w ↦ exp(-smoothedFunctional L E rhoE b f (Function.update V x (u₀ + w)))`
on `|w| ≤ r`, given a uniform diagonal resolvent bound `M` over `|w| ≤ r` and `u ∈ [-R, R]`
(with `tsupport f ⊆ [-R, R]`). Combines `smoothedFunctional_eq_trace_integral`,
`sec_6_resolvent_ward_sq_bound`, and `sec_6_exp_neg_deriv_bounds`. -/
theorem smoothedExp_taylor_bound (L : ℕ) [NeZero L]
    (V : Torus3 L → ℝ) (x : Torus3 L) (u₀ E rhoE b R r M : ℝ)
    (hrho : 0 < rhoE) (hb : 0 < b) (hr : 0 < r) (hM : 0 ≤ M)
    (f : ℝ → ℝ) (hf : IsNonnegCompactCont f) (hsupp : ∀ u : ℝ, u ∉ Set.Icc (-R) R → f u = 0)
    (hres : ∀ w : ℝ, |w| ≤ r → ∀ u ∈ Set.Icc (-R) R,
      ‖fullResolvent L (Function.update V x (u₀ + w))
        ((E : ℂ) + ((u : ℂ) + (b : ℂ) * Complex.I) /
          ((((torusSites L : ℝ) * rhoE : ℝ) : ℂ))) x x‖ ≤ M) :
    let K : ℝ := (∫ u : ℝ, f u) / (Real.pi * b)
    let B1 : ℝ := K * M
    let B2 : ℝ := 2 * K * M ^ 2
    let B3 : ℝ := 6 * K * M ^ 3
    ∃ a0 a1 a2 : ℝ,
      |a0| ≤ 1 ∧
      |a1| ≤ B1 ∧
      |a2| ≤ (B1 ^ 2 + B2) / 2 ∧
      ∀ w : ℝ, |w| ≤ r →
        |Real.exp (-(smoothedFunctional L E rhoE b f (Function.update V x (u₀ + w)))) -
          (a0 + a1 * w + a2 * w ^ 2)| ≤
          ((B1 ^ 3 + 3 * B1 * B2 + B3) / 6) * |w| ^ 3 := by
  intro K B1 B2 B3
  have hNpos : (0 : ℝ) < (torusSites L : ℝ) := torusSites_pos L
  set Nrho : ℝ := (torusSites L : ℝ) * rhoE
  have hNrho : 0 < Nrho := mul_pos hNpos hrho
  set η : ℝ := b / Nrho
  have hη : 0 < η := div_pos hb hNrho
  have hc_pos : 0 < (Real.pi * Nrho)⁻¹ := inv_pos.mpr (mul_pos Real.pi_pos hNrho)
  set z : ℝ → ℂ := fun u => (E : ℂ) + ((u : ℂ) + (b : ℂ) * Complex.I) / (Nrho : ℂ)
  have hz_eq : ∀ u : ℝ, z u = ((E + u / Nrho : ℝ) : ℂ) + (η : ℂ) * Complex.I := by
    intro u; dsimp only [z, η]; push_cast; ring
  have hz_im : ∀ u : ℝ, (z u).im ≠ 0 := fun u => by rw [hz_eq u]; simp [hη.ne']
  have hz_cont : Continuous z :=
    continuous_const.add ((Complex.continuous_ofReal.add continuous_const).div_const _)
  set Rmat : ℝ → ℝ → Matrix (Torus3 L) (Torus3 L) ℂ :=
    fun w u => fullResolvent L (Function.update V x (u₀ + w)) (z u)
  -- Continuity in `u` of `trace (R w u)`, `R w u x x`, and `((R w u) ^ 2) x x`.
  have hcont_inv : ∀ (V' : Torus3 L → ℝ) (i : Torus3 L),
      Continuous (fun u : ℝ => ((andersonEigenvalues L V' i : ℂ) - z u)⁻¹) := fun V' i =>
    (continuous_const.sub hz_cont).inv₀ fun u =>
      complex_real_sub_ne_zero (andersonEigenvalues L V' i) (hz_im u)
  have hcont_trace : ∀ w : ℝ, Continuous (fun u : ℝ => (Matrix.trace (Rmat w u)).im) := by
    intro w
    have hEq : (fun u : ℝ => Matrix.trace (Rmat w u)) =
        fun u : ℝ => ∑ i : Torus3 L,
          ((andersonEigenvalues L (Function.update V x (u₀ + w)) i : ℂ) - z u)⁻¹ := by
      ext u
      exact (fullResolvent_spectral L (Function.update V x (u₀ + w)) (hz_im u)).2.2.1
    exact Complex.continuous_im.comp (by
      rw [hEq]
      exact continuous_finset_sum _ fun i _ => hcont_inv _ i)
  have hcont_r : ∀ w : ℝ, Continuous (fun u : ℝ => Rmat w u x x) := by
    intro w
    have hEq : (fun u : ℝ => Rmat w u x x) =
        fun u : ℝ => ∑ i : Torus3 L,
          ((((andersonMatrix_isHermitian L (Function.update V x (u₀ + w))).eigenvectorBasis i x) ^ 2 : ℝ) : ℂ) *
            ((andersonEigenvalues L (Function.update V x (u₀ + w)) i : ℂ) - z u)⁻¹ := by
      ext u
      exact ((fullResolvent_spectral L (Function.update V x (u₀ + w)) (hz_im u)).2.2.2 x).2.2.1
    rw [hEq]
    exact continuous_finset_sum _ fun i _ => continuous_const.mul (hcont_inv _ i)
  have hcont_s : ∀ w : ℝ, Continuous (fun u : ℝ => ((Rmat w u) ^ 2) x x) := by
    intro w
    have hEq : (fun u : ℝ => ((Rmat w u) ^ 2) x x) =
        fun u : ℝ => ∑ i : Torus3 L,
          ((((andersonMatrix_isHermitian L (Function.update V x (u₀ + w))).eigenvectorBasis i x) ^ 2 : ℝ) : ℂ) *
            (((andersonEigenvalues L (Function.update V x (u₀ + w)) i : ℂ) - z u)⁻¹) ^ 2 := by
      ext u
      exact ((fullResolvent_spectral L (Function.update V x (u₀ + w)) (hz_im u)).2.2.2 x).2.2.2
    rw [hEq]
    exact continuous_finset_sum _ fun i _ => continuous_const.mul ((hcont_inv _ i).pow 2)
  have hcont_g1 : ∀ w : ℝ, Continuous (fun u : ℝ => (-(((Rmat w u) ^ 2) x x)).im) := fun w =>
    Complex.continuous_im.comp (hcont_s w).neg
  have hcont_g2 : ∀ w : ℝ, Continuous (fun u : ℝ => (2 * Rmat w u x x * ((Rmat w u) ^ 2) x x).im) := fun w =>
    Complex.continuous_im.comp ((continuous_const.mul (hcont_r w)).mul (hcont_s w))
  have hcont_g3 : ∀ w : ℝ, Continuous (fun u : ℝ => (-6 * (Rmat w u x x) ^ 2 * ((Rmat w u) ^ 2) x x).im) := fun w =>
    Complex.continuous_im.comp ((continuous_const.mul ((hcont_r w).pow 2)).mul (hcont_s w))
  -- Universal `η`-bounds on `Rmat w u x x` and `((Rmat w u) ^ 2) x x`.
  have hr_univ : ∀ w u : ℝ, ‖Rmat w u x x‖ ≤ η⁻¹ := fun w u => by
    dsimp only [Rmat]; rw [hz_eq u]
    exact fullResolvent_diag_norm_le_inv L (Function.update V x (u₀ + w)) x (E + u / Nrho) η hη
  have hs_univ : ∀ w u : ℝ, ‖((Rmat w u) ^ 2) x x‖ ≤ η⁻¹ ^ 2 := fun w u => by
    dsimp only [Rmat]; rw [hz_eq u]
    exact fullResolvent_sq_diag_norm_le_inv_sq L (Function.update V x (u₀ + w)) x (E + u / Nrho) η hη
  -- Define `F, d1, d2, d3` and establish `HasDerivAt` everywhere on `ℝ`.
  let F : ℝ → ℝ := fun w => smoothedFunctional L E rhoE b f (Function.update V x (u₀ + w))
  let d1 : ℝ → ℝ := fun w => (Real.pi * Nrho)⁻¹ * ∫ u : ℝ, f u * (-(((Rmat w u) ^ 2) x x)).im
  let d2 : ℝ → ℝ := fun w =>
    (Real.pi * Nrho)⁻¹ * ∫ u : ℝ, f u * (2 * Rmat w u x x * ((Rmat w u) ^ 2) x x).im
  let d3 : ℝ → ℝ := fun w =>
    (Real.pi * Nrho)⁻¹ * ∫ u : ℝ, f u * (-6 * (Rmat w u x x) ^ 2 * ((Rmat w u) ^ 2) x x).im
  have hF_eq : ∀ w : ℝ, F w = (Real.pi * Nrho)⁻¹ * ∫ u : ℝ, f u * (Matrix.trace (Rmat w u)).im :=
    fun w => smoothedFunctional_eq_trace_integral L E rhoE b hrho hb f hf (Function.update V x (u₀ + w))
  have hint_f_nn : 0 ≤ ∫ u : ℝ, f u := MeasureTheory.integral_nonneg hf.2.2
  have hmul_im : ∀ (a : ℝ) (w' : ℂ), ((a : ℂ) * w').im = a * w'.im := fun a w' => by
    simp [Complex.mul_im]
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hnorm6 : ‖(6 : ℂ)‖ = 6 := by
    rw [show (6 : ℂ) = ((6 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hnorm_neg6 : ‖(-6 : ℂ)‖ = 6 := by
    rw [norm_neg, hnorm6]
  have hcancel : (Real.pi * Nrho)⁻¹ * (Nrho / b) = (Real.pi * b)⁻¹ := by
    have hpb : Real.pi * b ≠ 0 := mul_ne_zero Real.pi_pos.ne' hb.ne'
    have hpn : Real.pi * Nrho ≠ 0 := mul_ne_zero Real.pi_pos.ne' hNrho.ne'
    apply mul_right_cancel₀ hpb
    rw [inv_mul_cancel₀ hpb]
    calc (Real.pi * Nrho)⁻¹ * (Nrho / b) * (Real.pi * b)
        = ((Real.pi * Nrho)⁻¹ * (Real.pi * Nrho)) * (b⁻¹ * b) := by
            rw [div_eq_mul_inv]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hpn, inv_mul_cancel₀ hb.ne', mul_one]
  have hF_deriv : ∀ w : ℝ, HasDerivAt F (d1 w) w := by
    intro w
    apply hasDerivAt_of_sq_remainder (C := (Real.pi * Nrho)⁻¹ * η⁻¹ ^ 3 * ∫ u : ℝ, f u)
    · positivity
    · intro h _hh
      rw [hF_eq (w + h), hF_eq w]
      dsimp only [d1]
      apply integral_sq_remainder_bound hc_pos.le hf
        (hcont_trace w) (hcont_trace (w + h)) (hcont_g1 w)
      intro u
      have hfd := (rankOne_resolvent_finite_diffs L V x u₀ w h (E + u / Nrho) η hη).1
      have hdiff_im :
          (Matrix.trace (Rmat (w + h) u)).im - (Matrix.trace (Rmat w u)).im -
            h * (-(((Rmat w u) ^ 2) x x)).im =
          ((h : ℂ) ^ 2 * ((Rmat w u) ^ 2) x x * Rmat (w + h) u x x).im := by
        dsimp only [Rmat]
        rw [hz_eq u, ← hfd, Complex.sub_im, Complex.sub_im, hmul_im]
      rw [hdiff_im]
      calc |((h : ℂ) ^ 2 * ((Rmat w u) ^ 2) x x * Rmat (w + h) u x x).im|
          ≤ ‖(h : ℂ) ^ 2 * ((Rmat w u) ^ 2) x x * Rmat (w + h) u x x‖ :=
            Complex.abs_im_le_norm _
        _ = h ^ 2 * ‖((Rmat w u) ^ 2) x x‖ * ‖Rmat (w + h) u x x‖ := by
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        _ ≤ h ^ 2 * η⁻¹ ^ 2 * η⁻¹ := by
            have h1 := mul_le_mul_of_nonneg_left (hs_univ w u) (sq_nonneg h)
            have h2 := mul_le_mul h1 (hr_univ (w + h) u) (norm_nonneg _) (by positivity)
            exact h2
        _ = η⁻¹ ^ 3 * h ^ 2 := by ring
  have hd1_deriv : ∀ w : ℝ, HasDerivAt d1 (d2 w) w := by
    intro w
    apply hasDerivAt_of_sq_remainder (C := (Real.pi * Nrho)⁻¹ * (3 * η⁻¹ ^ 4) * ∫ u : ℝ, f u)
    · positivity
    · intro h _hh
      dsimp only [d1, d2]
      apply integral_sq_remainder_bound hc_pos.le hf
        (hcont_g1 w) (hcont_g1 (w + h)) (hcont_g2 w)
      intro u
      have hfd := (rankOne_resolvent_finite_diffs L V x u₀ w h (E + u / Nrho) η hη).2.1
      have hdiff_im :
          (-(((Rmat (w + h) u) ^ 2) x x)).im - (-(((Rmat w u) ^ 2) x x)).im -
            h * (2 * Rmat w u x x * ((Rmat w u) ^ 2) x x).im =
          (-(h : ℂ) ^ 2 * ((Rmat w u) ^ 2) x x *
            (2 * Rmat w u x x * Rmat (w + h) u x x + (Rmat (w + h) u x x) ^ 2)).im := by
        dsimp only [Rmat]
        rw [hz_eq u, ← hfd, Complex.sub_im, Complex.sub_im, hmul_im]
      rw [hdiff_im]
      have hbr : ‖2 * Rmat w u x x * Rmat (w + h) u x x + (Rmat (w + h) u x x) ^ 2‖ ≤
          3 * η⁻¹ ^ 2 := by
        calc ‖2 * Rmat w u x x * Rmat (w + h) u x x + (Rmat (w + h) u x x) ^ 2‖
            ≤ ‖2 * Rmat w u x x * Rmat (w + h) u x x‖ + ‖(Rmat (w + h) u x x) ^ 2‖ :=
              norm_add_le _ _
          _ = 2 * ‖Rmat w u x x‖ * ‖Rmat (w + h) u x x‖ + ‖Rmat (w + h) u x x‖ ^ 2 := by
              rw [norm_mul, norm_mul, norm_pow, hnorm2]
          _ ≤ 2 * η⁻¹ * η⁻¹ + η⁻¹ ^ 2 := by
              have h1 := mul_le_mul
                (mul_le_mul_of_nonneg_left (hr_univ w u) (by norm_num : (0 : ℝ) ≤ 2))
                (hr_univ (w + h) u) (norm_nonneg _) (by positivity)
              have h2 := pow_le_pow_left₀ (norm_nonneg _) (hr_univ (w + h) u) 2
              linarith
          _ = 3 * η⁻¹ ^ 2 := by ring
      calc |(-(h : ℂ) ^ 2 * ((Rmat w u) ^ 2) x x *
              (2 * Rmat w u x x * Rmat (w + h) u x x + (Rmat (w + h) u x x) ^ 2)).im|
          ≤ ‖-(h : ℂ) ^ 2 * ((Rmat w u) ^ 2) x x *
              (2 * Rmat w u x x * Rmat (w + h) u x x + (Rmat (w + h) u x x) ^ 2)‖ :=
            Complex.abs_im_le_norm _
        _ = h ^ 2 * ‖((Rmat w u) ^ 2) x x‖ *
              ‖2 * Rmat w u x x * Rmat (w + h) u x x + (Rmat (w + h) u x x) ^ 2‖ := by
            rw [norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        _ ≤ h ^ 2 * η⁻¹ ^ 2 * (3 * η⁻¹ ^ 2) := by
            have h1 := mul_le_mul_of_nonneg_left (hs_univ w u) (sq_nonneg h)
            exact mul_le_mul h1 hbr (norm_nonneg _) (by positivity)
        _ = (3 * η⁻¹ ^ 4) * h ^ 2 := by ring
  have hd2_deriv : ∀ w : ℝ, HasDerivAt d2 (d3 w) w := by
    intro w
    apply hasDerivAt_of_sq_remainder
      (C := (Real.pi * Nrho)⁻¹ * (12 * η⁻¹ ^ 5 + 2 * η⁻¹ ^ 6) * ∫ u : ℝ, f u)
    · positivity
    · intro h hh
      dsimp only [d2, d3]
      apply integral_sq_remainder_bound hc_pos.le hf
        (hcont_g2 w) (hcont_g2 (w + h)) (hcont_g3 w)
      intro u
      have hfd := (rankOne_resolvent_finite_diffs L V x u₀ w h (E + u / Nrho) η hη).2.2
      have hdiff_im :
          (2 * Rmat (w + h) u x x * ((Rmat (w + h) u) ^ 2) x x).im -
            (2 * Rmat w u x x * ((Rmat w u) ^ 2) x x).im -
            h * (-6 * (Rmat w u x x) ^ 2 * ((Rmat w u) ^ 2) x x).im =
          ((h : ℂ) ^ 2 * Rmat w u x x * ((Rmat w u) ^ 2) x x *
            (6 * Rmat w u x x * Rmat (w + h) u x x + 6 * (Rmat (w + h) u x x) ^ 2 -
              2 * (h : ℂ) * (Rmat (w + h) u x x) ^ 3)).im := by
        dsimp only [Rmat]
        rw [hz_eq u, ← hfd, Complex.sub_im, Complex.sub_im, hmul_im]
      rw [hdiff_im]
      have hh_norm : ‖(h : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hh
      have hbr :
          ‖6 * Rmat w u x x * Rmat (w + h) u x x + 6 * (Rmat (w + h) u x x) ^ 2 -
            2 * (h : ℂ) * (Rmat (w + h) u x x) ^ 3‖ ≤ 12 * η⁻¹ ^ 2 + 2 * η⁻¹ ^ 3 := by
        calc ‖6 * Rmat w u x x * Rmat (w + h) u x x + 6 * (Rmat (w + h) u x x) ^ 2 -
                2 * (h : ℂ) * (Rmat (w + h) u x x) ^ 3‖
            ≤ ‖6 * Rmat w u x x * Rmat (w + h) u x x + 6 * (Rmat (w + h) u x x) ^ 2‖ +
                ‖2 * (h : ℂ) * (Rmat (w + h) u x x) ^ 3‖ := norm_sub_le _ _
          _ ≤ ‖6 * Rmat w u x x * Rmat (w + h) u x x‖ + ‖6 * (Rmat (w + h) u x x) ^ 2‖ +
                ‖2 * (h : ℂ) * (Rmat (w + h) u x x) ^ 3‖ := by
              linarith [norm_add_le (6 * Rmat w u x x * Rmat (w + h) u x x)
                (6 * (Rmat (w + h) u x x) ^ 2)]
          _ = 6 * ‖Rmat w u x x‖ * ‖Rmat (w + h) u x x‖ + 6 * ‖Rmat (w + h) u x x‖ ^ 2 +
                2 * ‖(h : ℂ)‖ * ‖Rmat (w + h) u x x‖ ^ 3 := by
              rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_mul, norm_mul, norm_pow,
                hnorm6, hnorm2]
          _ ≤ 6 * η⁻¹ * η⁻¹ + 6 * η⁻¹ ^ 2 + 2 * 1 * η⁻¹ ^ 3 := by
              have h1 := mul_le_mul
                (mul_le_mul_of_nonneg_left (hr_univ w u) (by norm_num : (0 : ℝ) ≤ 6))
                (hr_univ (w + h) u) (norm_nonneg _) (by positivity)
              have h2 := mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (hr_univ (w + h) u) 2) (by norm_num : (0 : ℝ) ≤ 6)
              have h3 := mul_le_mul
                (mul_le_mul_of_nonneg_left hh_norm (by norm_num : (0 : ℝ) ≤ 2))
                (pow_le_pow_left₀ (norm_nonneg _) (hr_univ (w + h) u) 3) (by positivity) (by positivity)
              linarith
          _ = 12 * η⁻¹ ^ 2 + 2 * η⁻¹ ^ 3 := by ring
      calc |((h : ℂ) ^ 2 * Rmat w u x x * ((Rmat w u) ^ 2) x x *
              (6 * Rmat w u x x * Rmat (w + h) u x x + 6 * (Rmat (w + h) u x x) ^ 2 -
                2 * (h : ℂ) * (Rmat (w + h) u x x) ^ 3)).im|
          ≤ ‖(h : ℂ) ^ 2 * Rmat w u x x * ((Rmat w u) ^ 2) x x *
              (6 * Rmat w u x x * Rmat (w + h) u x x + 6 * (Rmat (w + h) u x x) ^ 2 -
                2 * (h : ℂ) * (Rmat (w + h) u x x) ^ 3)‖ :=
            Complex.abs_im_le_norm _
        _ = h ^ 2 * ‖Rmat w u x x‖ * ‖((Rmat w u) ^ 2) x x‖ *
              ‖6 * Rmat w u x x * Rmat (w + h) u x x + 6 * (Rmat (w + h) u x x) ^ 2 -
                2 * (h : ℂ) * (Rmat (w + h) u x x) ^ 3‖ := by
            rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        _ ≤ h ^ 2 * η⁻¹ * η⁻¹ ^ 2 * (12 * η⁻¹ ^ 2 + 2 * η⁻¹ ^ 3) := by
            have h1 := mul_le_mul_of_nonneg_left (hr_univ w u) (sq_nonneg h)
            have h2 := mul_le_mul h1 (hs_univ w u) (norm_nonneg _) (by positivity)
            exact mul_le_mul h2 hbr (norm_nonneg _) (by positivity)
        _ = (12 * η⁻¹ ^ 5 + 2 * η⁻¹ ^ 6) * h ^ 2 := by ring
  -- Bounds on `|d1 w|`, `|d2 w|`, `|d3 w|` for `|w| ≤ r` using `sec_6_resolvent_ward_sq_bound`.
  have hward : ∀ w : ℝ, |w| ≤ r → ∀ u ∈ Set.Icc (-R) R,
      ‖((Rmat w u) ^ 2) x x‖ ≤ (Nrho / b) * M := by
    intro w hw u hu
    set Vw := Function.update V x (u₀ + w)
    obtain ⟨_, _, _, hspec⟩ := fullResolvent_spectral L Vw (hz_im u)
    obtain ⟨hw_nn, _, hRxx, hR2xx⟩ := hspec x
    set u' : ℝ := E + u / Nrho
    have hsub : ∀ i : Torus3 L,
        (andersonEigenvalues L Vw i : ℂ) - z u =
          ((andersonEigenvalues L Vw i - u' : ℝ) : ℂ) - (η : ℂ) * Complex.I := by
      intro i; rw [hz_eq u]; dsimp only [u']; rw [Complex.ofReal_sub]; ring
    have hRxx' : Rmat w u x x = ∑ i : Torus3 L,
        (((andersonMatrix_isHermitian L Vw).eigenvectorBasis i x ^ 2 : ℝ) : ℂ) *
          (((andersonEigenvalues L Vw i - u' : ℝ) : ℂ) - (η : ℂ) * Complex.I)⁻¹ := by
      change fullResolvent L Vw (z u) x x = _
      rw [hRxx]; refine Finset.sum_congr rfl fun i _ => by rw [hsub i]
    have hR2xx' : ((Rmat w u) ^ 2) x x = ∑ i : Torus3 L,
        (((andersonMatrix_isHermitian L Vw).eigenvectorBasis i x ^ 2 : ℝ) : ℂ) *
          ((((andersonEigenvalues L Vw i - u' : ℝ) : ℂ) - (η : ℂ) * Complex.I)⁻¹) ^ 2 := by
      change ((fullResolvent L Vw (z u)) ^ 2) x x = _
      rw [hR2xx]; refine Finset.sum_congr rfl fun i _ => by rw [hsub i]
    have hwb := Proofs.sec_6_resolvent_ward_sq_bound (andersonEigenvalues L Vw)
      (fun i => (andersonMatrix_isHermitian L Vw).eigenvectorBasis i x ^ 2) hw_nn u' η hη
    rw [← hR2xx', ← hRxx'] at hwb
    have him_le : (Rmat w u x x).im ≤ M :=
      le_trans (le_abs_self _) (le_trans (Complex.abs_im_le_norm _) (hres w hw u hu))
    calc ‖((Rmat w u) ^ 2) x x‖
        ≤ (Rmat w u x x).im / η := hwb
      _ ≤ M / η := div_le_div_of_nonneg_right him_le hη.le
      _ = (Nrho / b) * M := by dsimp only [η]; rw [div_div_eq_mul_div]; ring
  have hint_f : Integrable f volume := hf.1.integrable_of_hasCompactSupport hf.2.1
  have hbound_int : ∀ {g : ℝ → ℝ} {C : ℝ}, Continuous g →
      (∀ u ∈ Set.Icc (-R) R, |g u| ≤ C) →
      |(Real.pi * Nrho)⁻¹ * ∫ u : ℝ, f u * g u| ≤ (Real.pi * Nrho)⁻¹ * ((∫ u : ℝ, f u) * C) := by
    intro g C hg hC
    rw [abs_mul, abs_of_nonneg hc_pos.le]
    have hint_fg : Integrable (fun u : ℝ => f u * g u) volume :=
      (hf.1.mul hg).integrable_of_hasCompactSupport
        (hf.2.1.mul_right : HasCompactSupport (f * g))
    have hint_abs : Integrable (fun u : ℝ => |f u * g u|) volume := by
      simpa only [Real.norm_eq_abs] using hint_fg.norm
    have habs_le : |∫ u : ℝ, f u * g u| ≤ ∫ u : ℝ, |f u * g u| := by
      simpa only [Real.norm_eq_abs] using
        MeasureTheory.norm_integral_le_integral_norm (fun u : ℝ => f u * g u)
    have hmono : (∫ u : ℝ, |f u * g u|) ≤ ∫ u : ℝ, f u * C := by
      apply MeasureTheory.integral_mono hint_abs (hint_f.mul_const C)
      intro u
      dsimp only
      by_cases hu : u ∈ Set.Icc (-R) R
      · rw [abs_mul, abs_of_nonneg (hf.2.2 u)]
        exact mul_le_mul_of_nonneg_left (hC u hu) (hf.2.2 u)
      · simp [hsupp u hu]
    calc (Real.pi * Nrho)⁻¹ * |∫ u : ℝ, f u * g u|
        ≤ (Real.pi * Nrho)⁻¹ * ∫ u : ℝ, f u * C :=
          mul_le_mul_of_nonneg_left (le_trans habs_le hmono) hc_pos.le
      _ = (Real.pi * Nrho)⁻¹ * ((∫ u : ℝ, f u) * C) := by
          rw [MeasureTheory.integral_mul_const]
  have hd1_bound : ∀ w : ℝ, |w| ≤ r → |d1 w| ≤ B1 := by
    intro w hw
    have h := hbound_int (hcont_g1 w) (C := (Nrho / b) * M)
      (fun u hu => by
        calc |(-(((Rmat w u) ^ 2) x x)).im|
            ≤ ‖-(((Rmat w u) ^ 2) x x)‖ := Complex.abs_im_le_norm _
          _ = ‖((Rmat w u) ^ 2) x x‖ := norm_neg _
          _ ≤ (Nrho / b) * M := hward w hw u hu)
    refine le_trans h (le_of_eq ?_)
    dsimp only [B1, K]
    rw [show (∫ u : ℝ, f u) / (Real.pi * b) = (∫ u : ℝ, f u) * (Real.pi * b)⁻¹ from div_eq_mul_inv _ _,
      ← hcancel]
    ring
  have hd2_bound : ∀ w : ℝ, |w| ≤ r → |d2 w| ≤ B2 := by
    intro w hw
    have h := hbound_int (hcont_g2 w) (C := 2 * (Nrho / b) * M ^ 2)
      (fun u hu => by
        calc |(2 * Rmat w u x x * ((Rmat w u) ^ 2) x x).im|
            ≤ ‖2 * Rmat w u x x * ((Rmat w u) ^ 2) x x‖ := Complex.abs_im_le_norm _
          _ = 2 * ‖Rmat w u x x‖ * ‖((Rmat w u) ^ 2) x x‖ := by
              rw [norm_mul, norm_mul, hnorm2]
          _ ≤ 2 * M * ((Nrho / b) * M) := by
              have h1 := mul_le_mul_of_nonneg_left (hres w hw u hu) (by norm_num : (0 : ℝ) ≤ 2)
              exact mul_le_mul h1 (hward w hw u hu) (norm_nonneg _) (by positivity)
          _ = 2 * (Nrho / b) * M ^ 2 := by ring)
    refine le_trans h (le_of_eq ?_)
    dsimp only [B2, K]
    rw [show (∫ u : ℝ, f u) / (Real.pi * b) = (∫ u : ℝ, f u) * (Real.pi * b)⁻¹ from div_eq_mul_inv _ _,
      ← hcancel]
    ring
  have hd3_bound : ∀ w : ℝ, |w| ≤ r → |d3 w| ≤ B3 := by
    intro w hw
    have h := hbound_int (hcont_g3 w) (C := 6 * (Nrho / b) * M ^ 3)
      (fun u hu => by
        calc |(-6 * (Rmat w u x x) ^ 2 * ((Rmat w u) ^ 2) x x).im|
            ≤ ‖-6 * (Rmat w u x x) ^ 2 * ((Rmat w u) ^ 2) x x‖ := Complex.abs_im_le_norm _
          _ = 6 * ‖Rmat w u x x‖ ^ 2 * ‖((Rmat w u) ^ 2) x x‖ := by
              rw [norm_mul, norm_mul, norm_pow, hnorm_neg6]
          _ ≤ 6 * M ^ 2 * ((Nrho / b) * M) := by
              have h1 := mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (hres w hw u hu) 2) (by norm_num : (0 : ℝ) ≤ 6)
              exact mul_le_mul h1 (hward w hw u hu) (norm_nonneg _) (by positivity)
          _ = 6 * (Nrho / b) * M ^ 3 := by ring)
    refine le_trans h (le_of_eq ?_)
    dsimp only [B3, K]
    rw [show (∫ u : ℝ, f u) / (Real.pi * b) = (∫ u : ℝ, f u) * (Real.pi * b)⁻¹ from div_eq_mul_inv _ _,
      ← hcancel]
    ring
  -- Apply `sec_6_exp_neg_deriv_bounds` and third-order Taylor remainder on `|w| ≤ r`.
  let g : ℝ → ℝ := fun w => Real.exp (-F w)
  let g1 : ℝ → ℝ := fun w => Real.exp (-F w) * (-d1 w)
  let g2 : ℝ → ℝ := fun w => Real.exp (-F w) * (d1 w ^ 2 - d2 w)
  let g3 : ℝ → ℝ := fun w => Real.exp (-F w) * (-(d1 w ^ 3) + 3 * d1 w * d2 w - d3 w)
  have hF_nn : ∀ w : ℝ, 0 ≤ F w := fun w =>
    smoothedFunctional_nonneg L E rhoE b hb f hf (Function.update V x (u₀ + w))
  have hexp : ∀ w : ℝ, |w| ≤ r →
      HasDerivAt g (g1 w) w ∧ HasDerivAt g1 (g2 w) w ∧ HasDerivAt g2 (g3 w) w ∧
      |g1 w| ≤ B1 ∧ |g2 w| ≤ B1 ^ 2 + B2 ∧ |g3 w| ≤ B1 ^ 3 + 3 * B1 * B2 + B3 := fun w hw =>
    Proofs.sec_6_exp_neg_deriv_bounds F d1 d2 d3 w B1 B2 B3
      hF_deriv hd1_deriv hd2_deriv (hF_nn w) (hd1_bound w hw) (hd2_bound w hw) (hd3_bound w hw)
  have h0_le : |(0 : ℝ)| ≤ r := by simp [hr.le]
  have hexp0 := hexp 0 h0_le
  refine ⟨g 0, g1 0, g2 0 / 2, ?_, hexp0.2.2.2.1, ?_, ?_⟩
  · dsimp only [g]
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hF_nn 0))
  · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right hexp0.2.2.2.2.1 (by norm_num)
  · exact taylor_third_order_abs
      (fun t ht => (hexp t ht).1)
      (fun t ht => (hexp t ht).2.1)
      (fun t ht => (hexp t ht).2.2.1)
      (fun t ht => (hexp t ht).2.2.2.2.2)

end Anderson3DGOE.Concrete
