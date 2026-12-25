-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Defs.ConcreteModel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

namespace Anderson3DGOE.Concrete

open scoped BigOperators ENNReal Matrix
open MeasureTheory

/-! ### Concrete One-Site Spectral Averaging (Section 6, Proof of Lemma 6.1) -/

private lemma im_inv_ofReal_sub (r : ℝ) (z : ℂ) :
    (((r : ℂ) - z)⁻¹).im = z.im / ((r - z.re) ^ 2 + z.im ^ 2) := by
  rw [Complex.inv_im, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_sub,
    neg_neg]
  congr 1 <;> ring

private lemma ofReal_sub_ne_zero (r : ℝ) {z : ℂ} (hz : z.im ≠ 0) : (r : ℂ) - z ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.zero_im, neg_eq_zero] at him
  exact hz him

private lemma realHermitian_resolvent_mul_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    (H.map Complex.ofReal - z • (1 : Matrix ι ι ℂ)) *
      ((hH.eigenvectorUnitary : Matrix ι ι ℝ).map Complex.ofReal *
        Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) - z)⁻¹) *
        (star (hH.eigenvectorUnitary : Matrix ι ι ℝ)).map Complex.ofReal) = 1 := by
  let φ : Matrix ι ι ℝ →+* Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix
  let U : Matrix ι ι ℂ := φ (hH.eigenvectorUnitary : Matrix ι ι ℝ)
  let U_star : Matrix ι ι ℂ := φ (star (hH.eigenvectorUnitary : Matrix ι ι ℝ))
  have hUU : U * U_star = 1 := by
    dsimp only [U, U_star]
    rw [← map_mul, Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.prop, map_one]
  have hU_starU : U_star * U = 1 := by
    dsimp only [U, U_star]
    rw [← map_mul, Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.prop, map_one]
  have hH_eq : H = (hH.eigenvectorUnitary : Matrix ι ι ℝ) *
      Matrix.diagonal hH.eigenvalues * star (hH.eigenvectorUnitary : Matrix ι ι ℝ) := by
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Unitary.coe_star] using hH.spectral_theorem
  have hHC : H.map Complex.ofReal =
      U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * U_star := by
    change φ H = _
    refine (congrArg φ hH_eq).trans ?_
    rw [map_mul, map_mul]
    dsimp only [U, U_star]
    congr 2
    change (Matrix.diagonal hH.eigenvalues).map Complex.ofReal = _
    exact Matrix.diagonal_map Complex.ofReal_zero
  have hz1 : z • (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ : ι => z) * U_star := by
    have hdiag : Matrix.diagonal (fun _ : ι => z) = z • (1 : Matrix ι ι ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, mul_one, hUU]
  have hsub : H.map Complex.ofReal - z • (1 : Matrix ι ι ℂ) =
      U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ) - z) * U_star := by
    rw [hHC, hz1, ← sub_mul, ← mul_sub, Matrix.diagonal_sub]
  change (H.map Complex.ofReal - z • (1 : Matrix ι ι ℂ)) *
    (U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) - z)⁻¹) * U_star) = 1
  rw [hsub]
  calc (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ) - z) * U_star) *
        (U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) - z)⁻¹) * U_star)
      = U * (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ) - z) *
          ((U_star * U) * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) - z)⁻¹))) *
          U_star := by
        simp only [mul_assoc]
    _ = U * (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ) - z) *
          Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) - z)⁻¹)) * U_star := by
        rw [hU_starU, one_mul]
    _ = U * (1 : Matrix ι ι ℂ) * U_star := by
        congr 2
        rw [Matrix.diagonal_mul_diagonal]
        have hinv : (fun i => ((hH.eigenvalues i : ℂ) - z) * ((hH.eigenvalues i : ℂ) - z)⁻¹) =
            fun _ => (1 : ℂ) := by
          funext i
          exact mul_inv_cancel₀ (ofReal_sub_ne_zero (hH.eigenvalues i) hz)
        rw [hinv, Matrix.diagonal_one]
    _ = 1 := by rw [mul_one, hUU]

private lemma realHermitian_mul_resolvent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    (H.map Complex.ofReal - z • (1 : Matrix ι ι ℂ)) *
      (H.map Complex.ofReal - z • (1 : Matrix ι ι ℂ))⁻¹ = 1 := by
  rw [Matrix.inv_eq_right_inv (realHermitian_resolvent_mul_right H hH hz)]
  exact realHermitian_resolvent_mul_right H hH hz

private lemma realHermitian_resolvent_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    (H.map Complex.ofReal - z • (1 : Matrix ι ι ℂ))⁻¹ *
      (H.map Complex.ofReal - z • (1 : Matrix ι ι ℂ)) = 1 :=
  mul_eq_one_comm.mp (realHermitian_mul_resolvent H hH hz)

private lemma realHermitian_resolvent_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hH : H.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (j k : ι) :
    (H.map Complex.ofReal - z • (1 : Matrix ι ι ℂ))⁻¹ j k =
      ∑ i : ι, ((hH.eigenvectorBasis i j : ℝ) : ℂ) *
        ((hH.eigenvectorBasis i k : ℝ) : ℂ) *
        (((hH.eigenvalues i : ℝ) : ℂ) - z)⁻¹ := by
  rw [Matrix.inv_eq_right_inv (realHermitian_resolvent_mul_right H hH hz)]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal]
  simp only [Matrix.map_apply, Matrix.star_apply, star_trivial,
    Matrix.IsHermitian.eigenvectorUnitary_apply]
  ring

/-- Spectral representation of the imaginary part of a diagonal entry of the minor resolvent
`(H_S - (u + i y) I)^{-1}` for `y > 0`. -/
theorem minorResolvent_diag_im_spectral (L : ℕ) (V : Torus3 L → ℝ) (S : Finset (Torus3 L))
    (x : {y : Torus3 L // y ∈ S}) (u y : ℝ) (hy : 0 < y) :
    ((minorResolvent L V S ((u : ℂ) + (y : ℂ) * Complex.I)) x x).im =
      ∑ i : {y : Torus3 L // y ∈ S},
        siteSpectralWeight L V S x i *
          (y / ((minorEigenvalues L V S i - u) ^ 2 + y ^ 2)) := by
  let z : ℂ := (u : ℂ) + (y : ℂ) * Complex.I
  have hzim : z.im = y := by simp [z]
  have hzre : z.re = u := by simp [z]
  have hzne : z.im ≠ 0 := by
    rw [hzim]
    exact hy.ne'
  change (((principalMinorMatrix L V S).map Complex.ofReal -
      z • (1 : Matrix {y : Torus3 L // y ∈ S} {y : Torus3 L // y ∈ S} ℂ))⁻¹ x x).im = _
  rw [realHermitian_resolvent_apply (principalMinorMatrix L V S)
    (principalMinorMatrix_isHermitian L V S) hzne x x]
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw : (((principalMinorMatrix_isHermitian L V S).eigenvectorBasis i x : ℝ) : ℂ) *
      (((principalMinorMatrix_isHermitian L V S).eigenvectorBasis i x : ℝ) : ℂ) =
      ((siteSpectralWeight L V S x i : ℝ) : ℂ) := by
    simp only [siteSpectralWeight, sq, Complex.ofReal_mul]
  rw [hw, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    im_inv_ofReal_sub, hzim, hzre]
  rfl

private lemma hoppingMatrix_diag_zero (L : ℕ) (a : Torus3 L) : hoppingMatrix L a a = 0 := by
  simp [hoppingMatrix, IsNeighbor3, isUnitStep]

private lemma principalMinorMatrix_update_self (L : ℕ) (V : Torus3 L → ℝ)
    (S : Finset (Torus3 L)) (x : {y : Torus3 L // y ∈ S}) (t : ℝ) :
    principalMinorMatrix L (Function.update V x.1 t) S x x = t := by
  simp [principalMinorMatrix, andersonMatrix, hoppingMatrix_diag_zero]

private lemma principalMinorMatrix_update_of_ne (L : ℕ) (V : Torus3 L → ℝ)
    (S : Finset (Torus3 L)) (x u v : {y : Torus3 L // y ∈ S}) (t : ℝ)
    (h : u ≠ x ∨ v ≠ x) :
    principalMinorMatrix L (Function.update V x.1 t) S u v =
      principalMinorMatrix L V S u v := by
  simp only [principalMinorMatrix, Matrix.submatrix_apply, andersonMatrix, Matrix.add_apply]
  congr 1
  by_cases huv : u.1 = v.1
  · have hux : u.1 ≠ x.1 := by
      intro hx
      have hux' : u = x := Subtype.ext hx
      have hvx' : v = x := Subtype.ext (huv.symm.trans hx)
      rcases h with h1 | h2
      · exact h1 hux'
      · exact h2 hvx'
    rw [← huv]
    simp [Matrix.diagonal, Function.update_of_ne hux]
  · simp [Matrix.diagonal, huv]

private noncomputable def schurParam (L : ℕ) (V : Torus3 L → ℝ) (S : Finset (Torus3 L))
    (x : {y : Torus3 L // y ∈ S}) (z : ℂ) : ℂ :=
  let H₀ := principalMinorMatrix L V S
  let hH' := (principalMinorMatrix_isHermitian L V S).submatrix
    (Subtype.val : {y : {w : Torus3 L // w ∈ S} // y ≠ x} → {w : Torus3 L // w ∈ S})
  z + ∑ j : {y : {w : Torus3 L // w ∈ S} // y ≠ x},
    ((((∑ y : {y : {w : Torus3 L // w ∈ S} // y ≠ x},
        H₀ y.1 x * hH'.eigenvectorBasis j y) ^ 2 : ℝ)) : ℂ) *
      (((hH'.eigenvalues j : ℝ) : ℂ) - z)⁻¹

private lemma schurParam_im_ge (L : ℕ) (V : Torus3 L → ℝ) (S : Finset (Torus3 L))
    (x : {y : Torus3 L // y ∈ S}) (z : ℂ) (hz : 0 < z.im) :
    z.im ≤ (schurParam L V S x z).im := by
  dsimp only [schurParam]
  rw [Complex.add_im, Complex.im_sum]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => ?_)
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    im_inv_ofReal_sub]
  exact mul_nonneg (sq_nonneg _) (div_nonneg hz.le (add_nonneg (sq_nonneg _) (sq_nonneg _)))

private lemma minorResolvent_eq_schurParam (L : ℕ) (V : Torus3 L → ℝ) (S : Finset (Torus3 L))
    (x : {y : Torus3 L // y ∈ S}) (z : ℂ) (hz : 0 < z.im) (t : ℝ) :
    minorResolvent L (Function.update V x.1 t) S z x x =
      ((t : ℂ) - schurParam L V S x z)⁻¹ := by
  let Idx := {y : Torus3 L // y ∈ S}
  let S' := {y : Idx // y ≠ x}
  let H₀ : Matrix Idx Idx ℝ := principalMinorMatrix L V S
  let hH₀ : H₀.IsHermitian := principalMinorMatrix_isHermitian L V S
  let H' : Matrix S' S' ℝ := H₀.submatrix Subtype.val Subtype.val
  let hH' : H'.IsHermitian := hH₀.submatrix Subtype.val
  let M' : Matrix S' S' ℂ := H'.map Complex.ofReal - z • (1 : Matrix S' S' ℂ)
  let R' : Matrix S' S' ℂ := M'⁻¹
  let w : S' → ℝ := fun y => H₀ y.1 x
  let wC : S' → ℂ := fun y => (w y : ℂ)
  let q : S' → ℂ := R' *ᵥ wC
  let b : ℂ := schurParam L V S x z
  have hb_eq : b = z + ∑ y : S', wC y * q y := by
    dsimp only [b, schurParam]
    congr 1
    let c : S' → ℝ := fun j => ∑ y : S', w y * hH'.eigenvectorBasis j y
    have hR' : ∀ y y' : S', R' y y' =
        ∑ j : S', ((hH'.eigenvectorBasis j y : ℝ) : ℂ) *
          ((hH'.eigenvectorBasis j y' : ℝ) : ℂ) *
          (((hH'.eigenvalues j : ℝ) : ℂ) - z)⁻¹ :=
      realHermitian_resolvent_apply H' hH' hz.ne'
    calc (∑ j : S', ((c j ^ 2 : ℝ) : ℂ) * (((hH'.eigenvalues j : ℝ) : ℂ) - z)⁻¹)
        = ∑ j : S', ∑ y : S', ∑ y' : S',
            wC y * (((hH'.eigenvectorBasis j y : ℝ) : ℂ) *
              ((hH'.eigenvectorBasis j y' : ℝ) : ℂ) *
              (((hH'.eigenvalues j : ℝ) : ℂ) - z)⁻¹) * wC y' := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hcj : ((c j : ℝ) : ℂ) = ∑ y : S', wC y * ((hH'.eigenvectorBasis j y : ℝ) : ℂ) := by
            simp [c, wC]
          rw [sq, Complex.ofReal_mul, hcj, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y' _ => ?_
          ring
      _ = ∑ y : S', ∑ j : S', ∑ y' : S',
            wC y * (((hH'.eigenvectorBasis j y : ℝ) : ℂ) *
              ((hH'.eigenvectorBasis j y' : ℝ) : ℂ) *
              (((hH'.eigenvalues j : ℝ) : ℂ) - z)⁻¹) * wC y' := by
          rw [Finset.sum_comm]
      _ = ∑ y : S', ∑ y' : S', ∑ j : S',
            wC y * (((hH'.eigenvectorBasis j y : ℝ) : ℂ) *
              ((hH'.eigenvectorBasis j y' : ℝ) : ℂ) *
              (((hH'.eigenvalues j : ℝ) : ℂ) - z)⁻¹) * wC y' := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ y : S', wC y * q y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          dsimp only [q]
          rw [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y' _ => ?_
          rw [hR' y y', Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
  have hbim : 0 < b.im := hz.trans_le (schurParam_im_ge L V S x z hz)
  have htb : (t : ℂ) - b ≠ 0 := ofReal_sub_ne_zero t hbim.ne'
  let α : ℂ := ((t : ℂ) - b)⁻¹
  let v : Idx → ℂ := fun u => if h : u = x then α else -α * q ⟨u, h⟩
  let Vt : Torus3 L → ℝ := Function.update V x.1 t
  let Ht : Matrix Idx Idx ℝ := principalMinorMatrix L Vt S
  let hHt : Ht.IsHermitian := principalMinorMatrix_isHermitian L Vt S
  let Mt : Matrix Idx Idx ℂ := complexMinor L Vt S - z • (1 : Matrix Idx Idx ℂ)
  have hM'q : M' *ᵥ q = wC := by
    dsimp only [q, R']
    rw [Matrix.mulVec_mulVec, realHermitian_mul_resolvent H' hH' hz.ne', Matrix.one_mulVec]
  have hMtxx : Mt x x = (t : ℂ) - z := by
    simp [Mt, Vt, complexMinor, principalMinorMatrix_update_self]
  have hMtxy : ∀ y : S', Mt x y.1 = wC y := fun y => by
    have hne : x ≠ y.1 := y.2.symm
    have hH : principalMinorMatrix L Vt S x y.1 = H₀ y.1 x := by
      rw [principalMinorMatrix_update_of_ne L V S x x y.1 t (Or.inr y.2)]
      exact (andersonMatrix_isSymm L V).apply y.1.1 x.1
    simp [Mt, complexMinor, hH, Matrix.one_apply_ne hne, wC, w]
  have hMtux : ∀ u' : S', Mt u'.1 x = wC u' := fun u' => by
    have hH : principalMinorMatrix L Vt S u'.1 x = H₀ u'.1 x :=
      principalMinorMatrix_update_of_ne L V S x u'.1 x t (Or.inl u'.2)
    simp [Mt, complexMinor, hH, Matrix.one_apply_ne u'.2, wC, w]
  have hMtuy : ∀ u' y : S', Mt u'.1 y.1 = M' u' y := fun u' y => by
    have hH : principalMinorMatrix L Vt S u'.1 y.1 = H₀ u'.1 y.1 :=
      principalMinorMatrix_update_of_ne L V S x u'.1 y.1 t (Or.inl u'.2)
    have hone : (1 : Matrix Idx Idx ℂ) u'.1 y.1 = (1 : Matrix S' S' ℂ) u' y := by
      by_cases h : u' = y
      · rw [h]
        exact (Matrix.one_apply_eq (α := ℂ) y.1).trans (Matrix.one_apply_eq (α := ℂ) y).symm
      · have h' : u'.1 ≠ y.1 := fun h1 => h (Subtype.ext h1)
        exact (Matrix.one_apply_ne (α := ℂ) h').trans (Matrix.one_apply_ne (α := ℂ) h).symm
    simp [Mt, M', H', complexMinor, hH, hone]
  have hMv : Mt *ᵥ v = Pi.single x (1 : ℂ) := by
    funext u
    rw [Matrix.mulVec_apply_eq_sum, Fintype.sum_eq_add_sum_subtype_ne _ x]
    have hvx : v x = α := dif_pos rfl
    have hvy : ∀ y : S', v y.1 = -α * q y := fun y => dif_neg y.2
    rw [hvx]
    by_cases hux : u = x
    · rw [hux, Pi.single_eq_same, hMtxx]
      have hsum : (∑ y : S', Mt x y.1 * v y.1) = (-α) * ∑ y : S', wC y * q y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hMtxy y, hvy y]
        ring
      rw [hsum]
      have hlin : ((t : ℂ) - z) * α + (-α) * (∑ y : S', wC y * q y) = ((t : ℂ) - b) * α := by
        rw [hb_eq]
        ring
      rw [hlin]
      exact mul_inv_cancel₀ htb
    · let u' : S' := ⟨u, hux⟩
      rw [Pi.single_eq_of_ne hux]
      change Mt u'.1 x * α + ∑ y : S', Mt u'.1 y.1 * v y.1 = 0
      rw [hMtux u']
      have hsum : (∑ y : S', Mt u'.1 y.1 * v y.1) = (-α) * (M' *ᵥ q) u' := by
        rw [Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hMtuy u' y, hvy y]
        ring
      rw [hsum, hM'q]
      ring
  have hcol : Mt⁻¹ *ᵥ Pi.single x (1 : ℂ) = v := by
    rw [← hMv, Matrix.mulVec_mulVec]
    change ((Ht.map Complex.ofReal - z • (1 : Matrix Idx Idx ℂ))⁻¹ *
      (Ht.map Complex.ofReal - z • (1 : Matrix Idx Idx ℂ))) *ᵥ v = v
    rw [realHermitian_resolvent_mul Ht hHt hz.ne', Matrix.one_mulVec]
  have hxx : Mt⁻¹ x x = v x := by
    have h1 := congr_fun hcol x
    rwa [Matrix.mulVec_single_one, Matrix.col_apply] at h1
  change Mt⁻¹ x x = α
  rw [hxx]
  exact dif_pos rfl

/-- Rank-one Schur complement representation at site `x ∈ S`: fixing all other site potentials
and varying `t = V x`, for every `z : ℂ` with `0 < z.im` there exists `b : ℂ` with `z.im ≤ b.im`
(independent of `t`) such that `((H_S(t) - z I)^{-1})_{xx} = (t - b)^{-1}`. -/
theorem minorResolvent_rankOne_schur (L : ℕ) (V : Torus3 L → ℝ) (S : Finset (Torus3 L))
    (x : {y : Torus3 L // y ∈ S}) (z : ℂ) (hz : 0 < z.im) :
    ∃ b : ℂ, z.im ≤ b.im ∧ ∀ t : ℝ,
      minorResolvent L (Function.update V x.1 t) S z x x = ((t : ℂ) - b)⁻¹ :=
  ⟨schurParam L V S x z, schurParam_im_ge L V S x z hz, minorResolvent_eq_schurParam L V S x z hz⟩

private lemma cauchy_kernel_rewrite (b : ℂ) (hb : 0 < b.im) (s : ℝ) :
    b.im / (s ^ 2 + b.im ^ 2) = b.im⁻¹ * (1 + (b.im⁻¹ * s) ^ 2)⁻¹ := by
  have h1 : b.im ≠ 0 := hb.ne'
  have h2 : s ^ 2 + b.im ^ 2 = (1 + (b.im⁻¹ * s) ^ 2) * b.im * b.im := by
    calc s ^ 2 + b.im ^ 2 = (b.im * b.im⁻¹) ^ 2 * s ^ 2 + b.im ^ 2 := by
          rw [mul_inv_cancel₀ h1, one_pow, one_mul]
      _ = (1 + (b.im⁻¹ * s) ^ 2) * b.im * b.im := by ring
  rw [h2, div_eq_mul_inv, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ h1, one_mul, mul_inv_rev]

/-- Elementary Cauchy integral: for any `b : ℂ` with `0 < b.im`,
`∫_{-∞}^{∞} Im((t - b)^{-1}) dt = π`. -/
theorem integral_im_inv_sub_complex (b : ℂ) (hb : 0 < b.im) :
    (∫ t : ℝ, (((t : ℂ) - b)⁻¹).im) = Real.pi := by
  have h1 : b.im ≠ 0 := hb.ne'
  have hfun1 : (fun t : ℝ => (((t : ℂ) - b)⁻¹).im) =
      fun t : ℝ => b.im / ((t - b.re) ^ 2 + b.im ^ 2) := by
    funext t
    exact im_inv_ofReal_sub t b
  rw [hfun1, integral_sub_right_eq_self (fun t : ℝ => b.im / (t ^ 2 + b.im ^ 2)) b.re]
  have hfun2 : (fun t : ℝ => b.im / (t ^ 2 + b.im ^ 2)) =
      fun t : ℝ => b.im⁻¹ * (1 + (b.im⁻¹ * t) ^ 2)⁻¹ :=
    funext (cauchy_kernel_rewrite b hb)
  rw [hfun2, MeasureTheory.integral_const_mul, integral_univ_inv_one_add_mul_sq,
    abs_inv, abs_of_pos hb, div_inv_eq_mul, ← mul_assoc, mul_comm b.im⁻¹ Real.pi,
    mul_assoc, inv_mul_cancel₀ h1, mul_one]

private lemma integrable_im_inv_sub_complex (b : ℂ) (hb : 0 < b.im) :
    Integrable (fun t : ℝ => (((t : ℂ) - b)⁻¹).im) := by
  have hbase : Integrable (fun s : ℝ => b.im / (s ^ 2 + b.im ^ 2)) := by
    have h1 : Integrable (fun s : ℝ => b.im⁻¹ * (1 + (b.im⁻¹ * s) ^ 2)⁻¹) :=
      (integrable_inv_one_add_mul_sq (inv_ne_zero hb.ne')).const_mul b.im⁻¹
    refine h1.congr (Filter.Eventually.of_forall fun s => ?_)
    exact (cauchy_kernel_rewrite b hb s).symm
  have hshift : Integrable (fun t : ℝ => b.im / ((t - b.re) ^ 2 + b.im ^ 2)) :=
    hbase.comp_sub_right b.re
  refine hshift.congr (Filter.Eventually.of_forall fun t => ?_)
  exact (im_inv_ofReal_sub t b).symm

private lemma lintegral_im_inv_sub_complex (b : ℂ) (hb : 0 < b.im) :
    (∫⁻ t : ℝ, ENNReal.ofReal ((((t : ℂ) - b)⁻¹).im)) = ENNReal.ofReal Real.pi := by
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (integrable_im_inv_sub_complex b hb)]
  · rw [integral_im_inv_sub_complex b hb]
  · refine Filter.Eventually.of_forall fun t => ?_
    change 0 ≤ (((t : ℂ) - b)⁻¹).im
    rw [im_inv_ofReal_sub]
    exact div_nonneg hb.le (add_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma continuous_schurParam_line (L : ℕ) (V : Torus3 L → ℝ) (S : Finset (Torus3 L))
    (x : {y : Torus3 L // y ∈ S}) {y : ℝ} (hy : 0 < y) :
    Continuous (fun u : ℝ => schurParam L V S x ((u : ℂ) + (y : ℂ) * Complex.I)) := by
  dsimp only [schurParam]
  have hz : Continuous (fun u : ℝ => (u : ℂ) + (y : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  refine hz.add (continuous_finsetSum Finset.univ fun j _ => ?_)
  refine continuous_const.mul (Continuous.inv₀ (continuous_const.sub hz) fun u => ?_)
  apply ofReal_sub_ne_zero
  simp [hy.ne']

private lemma continuous_resolvent_diag_im_uncurry (L : ℕ) (V : Torus3 L → ℝ)
    (S : Finset (Torus3 L)) (x : {y : Torus3 L // y ∈ S}) {y : ℝ} (hy : 0 < y) :
    Continuous (fun p : ℝ × ℝ =>
      (((minorResolvent L (Function.update V x.1 p.1) S
        ((p.2 : ℂ) + (y : ℂ) * Complex.I)) x x).im)) := by
  have heq : (fun p : ℝ × ℝ =>
      (((minorResolvent L (Function.update V x.1 p.1) S
        ((p.2 : ℂ) + (y : ℂ) * Complex.I)) x x).im)) =
      fun p : ℝ × ℝ =>
        (((p.1 : ℂ) - schurParam L V S x ((p.2 : ℂ) + (y : ℂ) * Complex.I))⁻¹).im := by
    funext p
    have hzim : 0 < (((p.2 : ℂ) + (y : ℂ) * Complex.I)).im := by simpa using hy
    rw [minorResolvent_eq_schurParam L V S x _ hzim p.1]
  rw [heq]
  have hb : Continuous (fun p : ℝ × ℝ =>
      schurParam L V S x ((p.2 : ℂ) + (y : ℂ) * Complex.I)) :=
    (continuous_schurParam_line L V S x hy).comp continuous_snd
  have hsub : Continuous (fun p : ℝ × ℝ =>
      (p.1 : ℂ) - schurParam L V S x ((p.2 : ℂ) + (y : ℂ) * Complex.I)) :=
    (Complex.continuous_ofReal.comp continuous_fst).sub hb
  refine Complex.continuous_im.comp (Continuous.inv₀ hsub fun p => ?_)
  apply ofReal_sub_ne_zero
  have hzim : 0 < (((p.2 : ℂ) + (y : ℂ) * Complex.I)).im := by simpa using hy
  exact (hzim.trans_le (schurParam_im_ge L V S x _ hzim)).ne'

private lemma setIntegral_cauchy_ge_two_arctan {a b ε y lam : ℝ}
    (hab : a ≤ b) (hε : 0 < ε) (hy : 0 < y) (hlam : lam ∈ Set.Icc a b) :
    2 * Real.arctan (ε / y) ≤
      ∫ u in Set.Icc (a - ε) (b + ε), (y / ((lam - u) ^ 2 + y ^ 2)) := by
  have hab_eps : a - ε ≤ b + ε := by linarith
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab_eps]
  have hfun : (fun u : ℝ => y / ((lam - u) ^ 2 + y ^ 2)) =
      fun u : ℝ => y / (y ^ 2 + (u - lam) ^ 2) := by
    funext u
    congr 1
    ring
  rw [hfun, intervalIntegral.integral_comp_sub_right (fun s : ℝ => y / (y ^ 2 + s ^ 2)) lam,
    integral_div_sq_add_sq]
  have h1 : Real.arctan (ε / y) ≤ Real.arctan ((b + ε - lam) / y) := by
    apply Real.arctan_strictMono.monotone
    exact div_le_div_of_nonneg_right (by linarith [hlam.2]) hy.le
  have h2 : Real.arctan ((a - ε - lam) / y) ≤ -Real.arctan (ε / y) := by
    rw [← Real.arctan_neg, ← neg_div]
    apply Real.arctan_strictMono.monotone
    exact div_le_div_of_nonneg_right (by linarith [hlam.1]) hy.le
  linarith

private lemma pointwise_siteSpectralMass_Icc_le (L : ℕ) (V : Torus3 L → ℝ)
    (S : Finset (Torus3 L)) (x : {y : Torus3 L // y ∈ S})
    {a b ε y : ℝ} (hab : a ≤ b) (hε : 0 < ε) (hy : 0 < y) (t : ℝ) :
    (2 * Real.arctan (ε / y)) *
        siteSpectralMass L (Function.update V x.1 t) S x (Set.Icc a b) ≤
      ∫ u in Set.Icc (a - ε) (b + ε),
        ((minorResolvent L (Function.update V x.1 t) S
          ((u : ℂ) + (y : ℂ) * Complex.I)) x x).im := by
  let Vt := Function.update V x.1 t
  let K : Set ℝ := Set.Icc (a - ε) (b + ε)
  have hspec : (fun u : ℝ =>
      ((minorResolvent L Vt S ((u : ℂ) + (y : ℂ) * Complex.I)) x x).im) =
      fun u : ℝ => ∑ i : {w : Torus3 L // w ∈ S},
        siteSpectralWeight L Vt S x i *
          (y / ((minorEigenvalues L Vt S i - u) ^ 2 + y ^ 2)) := by
    funext u
    exact minorResolvent_diag_im_spectral L Vt S x u y hy
  rw [hspec]
  have hint : ∀ i : {w : Torus3 L // w ∈ S},
      IntegrableOn (fun u : ℝ =>
        siteSpectralWeight L Vt S x i *
          (y / ((minorEigenvalues L Vt S i - u) ^ 2 + y ^ 2))) K := fun i => by
    refine Continuous.integrableOn_Icc ?_
    refine continuous_const.mul (Continuous.div continuous_const ?_ fun u => ?_)
    · exact ((continuous_const.sub continuous_id).pow 2).add continuous_const
    · positivity
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hint i)]
  simp only [siteSpectralMass]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [MeasureTheory.integral_const_mul]
  have hw_nn : 0 ≤ siteSpectralWeight L Vt S x i := sq_nonneg _
  by_cases hi : minorEigenvalues L Vt S i ∈ Set.Icc a b
  · rw [if_pos hi, mul_comm (2 * Real.arctan (ε / y))]
    exact mul_le_mul_of_nonneg_left (setIntegral_cauchy_ge_two_arctan hab hε hy hi) hw_nn
  · rw [if_neg hi, mul_zero]
    refine mul_nonneg hw_nn ?_
    exact MeasureTheory.setIntegral_nonneg measurableSet_Icc fun u _ => by positivity

/-- Concrete one-site spectral averaging bound: integrating the diagonal spectral mass
`μ_{S,x}([a, b])` over the single site potential `V_x = t ∈ ℝ` with respect to Lebesgue measure
yields at most `b - a`. -/
theorem lintegral_siteSpectralMass_Icc_le (L : ℕ) (V : Torus3 L → ℝ) (S : Finset (Torus3 L))
    (x : {y : Torus3 L // y ∈ S}) (a b : ℝ) (hab : a ≤ b) :
    (∫⁻ t : ℝ, ENNReal.ofReal (siteSpectralMass L (Function.update V x.1 t) S x (Set.Icc a b))) ≤
      ENNReal.ofReal (b - a) := by
  let M : ℝ≥0∞ :=
    ∫⁻ t : ℝ, ENNReal.ofReal (siteSpectralMass L (Function.update V x.1 t) S x (Set.Icc a b))
  have h_eps_y : ∀ {ε y : ℝ}, 0 < ε → 0 < y →
      M ≤ ENNReal.ofReal ((Real.pi * (b - a + 2 * ε)) / (2 * Real.arctan (ε / y))) := by
    intro ε y hε hy
    let K : Set ℝ := Set.Icc (a - ε) (b + ε)
    have hr_pos : 0 < 2 * Real.arctan (ε / y) :=
      mul_pos zero_lt_two (Real.arctan_pos.mpr (div_pos hε hy))
    have hpt : ∀ t : ℝ,
        ENNReal.ofReal (2 * Real.arctan (ε / y)) *
          ENNReal.ofReal (siteSpectralMass L (Function.update V x.1 t) S x (Set.Icc a b)) ≤
        ∫⁻ u in K, ENNReal.ofReal
          (((minorResolvent L (Function.update V x.1 t) S
            ((u : ℂ) + (y : ℂ) * Complex.I)) x x).im) := fun t => by
      have h1 := (ENNReal.ofReal_mul (q :=
        siteSpectralMass L (Function.update V x.1 t) S x (Set.Icc a b)) hr_pos.le).symm
      have h2 := ENNReal.ofReal_le_ofReal (pointwise_siteSpectralMass_Icc_le L V S x hab hε hy t)
      have hcont_u := continuous_curry t (continuous_resolvent_diag_im_uncurry L V S x hy)
      have hfi :=
        (hcont_u.integrableOn_Icc (a := a - ε) (b := b + ε) (μ := volume)).integrable
      have h3 := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hfi
        (Filter.Eventually.of_forall fun u => by
          have hsum_nn : 0 ≤ ∑ i : {y : Torus3 L // y ∈ S},
              siteSpectralWeight L (Function.update V x.1 t) S x i *
                (y / ((minorEigenvalues L (Function.update V x.1 t) S i - u) ^ 2 + y ^ 2)) :=
            Finset.sum_nonneg fun _ _ =>
              mul_nonneg (sq_nonneg _) (div_nonneg hy.le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
          exact hsum_nn.trans_eq
            (minorResolvent_diag_im_spectral L (Function.update V x.1 t) S x u y hy).symm)
      exact (h1.trans_le h2).trans_eq h3
    have hint_le : ENNReal.ofReal (2 * Real.arctan (ε / y)) * M ≤
        ∫⁻ t : ℝ, ∫⁻ u in K, ENNReal.ofReal
          (((minorResolvent L (Function.update V x.1 t) S
            ((u : ℂ) + (y : ℂ) * Complex.I)) x x).im) := by
      dsimp only [M]
      rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact MeasureTheory.lintegral_mono hpt
    have hmeas :=
      (ENNReal.continuous_ofReal.comp' (continuous_resolvent_diag_im_uncurry L V S x hy)).measurable
    have hrhs : (∫⁻ t : ℝ, ∫⁻ u in K, ENNReal.ofReal
          (((minorResolvent L (Function.update V x.1 t) S
            ((u : ℂ) + (y : ℂ) * Complex.I)) x x).im)) =
        ENNReal.ofReal (Real.pi * (b - a + 2 * ε)) := by
      rw [MeasureTheory.lintegral_lintegral_swap]
      · have hinner : ∀ u : ℝ,
            (∫⁻ t : ℝ, ENNReal.ofReal
              (((minorResolvent L (Function.update V x.1 t) S
                ((u : ℂ) + (y : ℂ) * Complex.I)) x x).im)) = ENNReal.ofReal Real.pi := fun u => by
          have hz : 0 < (((u : ℂ) + (y : ℂ) * Complex.I)).im := by simpa using hy
          obtain ⟨bu, hbu, hres⟩ :=
            minorResolvent_rankOne_schur L V S x ((u : ℂ) + (y : ℂ) * Complex.I) hz
          have hcongr : (fun t : ℝ => ENNReal.ofReal
              (((minorResolvent L (Function.update V x.1 t) S
                ((u : ℂ) + (y : ℂ) * Complex.I)) x x).im)) =
              fun t : ℝ => ENNReal.ofReal ((((t : ℂ) - bu)⁻¹).im) := by
            funext t
            rw [hres t]
          rw [hcongr]
          exact lintegral_im_inv_sub_complex bu (hz.trans_le hbu)
        simp_rw [hinner]
        dsimp only [K]
        rw [MeasureTheory.setLIntegral_const, Real.volume_Icc,
          ← ENNReal.ofReal_mul Real.pi_pos.le]
        congr 1
        ring
      · exact hmeas.aemeasurable
    rw [hrhs] at hint_le
    have hmul : ENNReal.ofReal (Real.pi * (b - a + 2 * ε)) =
        ENNReal.ofReal (2 * Real.arctan (ε / y)) *
          ENNReal.ofReal ((Real.pi * (b - a + 2 * ε)) / (2 * Real.arctan (ε / y))) := by
      rw [← ENNReal.ofReal_mul hr_pos.le, mul_div_cancel₀ _ hr_pos.ne']
    rw [hmul] at hint_le
    exact (ENNReal.mul_le_mul_iff_right
      (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top).mp hint_le
  let seq : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal ((Real.pi * (b - a + 2 * (n : ℝ)⁻¹)) / (2 * Real.arctan (n : ℝ)))
  have hev : ∀ᶠ n : ℕ in Filter.atTop, M ≤ seq n := by
    refine (Filter.eventually_ge_atTop 1).mono fun n hn => ?_
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hε : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
    have hy : 0 < ((n : ℝ) ^ 2)⁻¹ := inv_pos.mpr (pow_pos hn_pos 2)
    have hquot : (n : ℝ)⁻¹ / ((n : ℝ) ^ 2)⁻¹ = (n : ℝ) := by
      rw [div_inv_eq_mul, sq, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    have hstep := h_eps_y hε hy
    rwa [hquot] at hstep
  have hlim_real : Filter.Tendsto
      (fun n : ℕ => (Real.pi * (b - a + 2 * (n : ℝ)⁻¹)) / (2 * Real.arctan (n : ℝ)))
      Filter.atTop (nhds (b - a)) := by
    have hnum : Filter.Tendsto
        (fun n : ℕ => Real.pi * (b - a + 2 * (n : ℝ)⁻¹))
        Filter.atTop (nhds (Real.pi * (b - a))) := by
      have h1 : Filter.Tendsto (fun n : ℕ => b - a + 2 * (n : ℝ)⁻¹)
          Filter.atTop (nhds (b - a + 2 * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_nhds_zero_nat)
      rw [mul_zero, add_zero] at h1
      exact tendsto_const_nhds.mul h1
    have hden : Filter.Tendsto
        (fun n : ℕ => 2 * Real.arctan (n : ℝ))
        Filter.atTop (nhds Real.pi) := by
      have h1 : Filter.Tendsto (fun n : ℕ => 2 * Real.arctan (n : ℝ))
          Filter.atTop (nhds (2 * (Real.pi / 2))) :=
        tendsto_const_nhds.mul
          ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
            tendsto_natCast_atTop_atTop)
      have h2 : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
      rwa [h2] at h1
    have hdiv : Filter.Tendsto
        (fun n : ℕ => (Real.pi * (b - a + 2 * (n : ℝ)⁻¹)) / (2 * Real.arctan (n : ℝ)))
        Filter.atTop (nhds ((Real.pi * (b - a)) / Real.pi)) :=
      hnum.div hden Real.pi_ne_zero
    rwa [mul_div_cancel_left₀ (b - a) Real.pi_ne_zero] at hdiv
  have hlim : Filter.Tendsto seq Filter.atTop (nhds (ENNReal.ofReal (b - a))) :=
    (ENNReal.continuous_ofReal.tendsto (b - a)).comp hlim_real
  exact ge_of_tendsto hlim hev

private lemma siteSpectralMass_mono (L : ℕ) (V : Torus3 L → ℝ) (S : Finset (Torus3 L))
    (x : {y : Torus3 L // y ∈ S}) {I₁ I₂ : Set ℝ} (hI : I₁ ⊆ I₂) :
    siteSpectralMass L V S x I₁ ≤ siteSpectralMass L V S x I₂ := by
  simp only [siteSpectralMass]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h1 : minorEigenvalues L V S i ∈ I₁
  · rw [if_pos h1, if_pos (hI h1)]
  · rw [if_neg h1]
    by_cases h2 : minorEigenvalues L V S i ∈ I₂
    · rw [if_pos h2]
      exact sq_nonneg _
    · rw [if_neg h2]

/-- Corollary for any rescaled `BoundedInterval J`: integrating the diagonal spectral mass
over `V_x = t ∈ ℝ` against Lebesgue measure gives at most `|J| / (N ρ_E)`. -/
theorem lintegral_siteSpectralMass_unfolded_le (L : ℕ) [NeZero L] (V : Torus3 L → ℝ)
    (S : Finset (Torus3 L)) (x : {y : Torus3 L // y ∈ S})
    (E rhoE : ℝ) (hrho : 0 < rhoE) (J : BoundedInterval) :
    (∫⁻ t : ℝ, ENNReal.ofReal
      (siteSpectralMass L (Function.update V x.1 t) S x
        {lam : ℝ | (torusSites L : ℝ) * rhoE * (lam - E) ∈ J.toSet})) ≤
      ENNReal.ofReal (J.length / ((torusSites L : ℝ) * rhoE)) := by
  let c : ℝ := (torusSites L : ℝ) * rhoE
  have hN_pos : 0 < (torusSites L : ℝ) :=
    Nat.cast_pos.mpr (pow_pos (Nat.pos_of_neZero L) 3)
  have hc : 0 < c := mul_pos hN_pos hrho
  let a' : ℝ := E + J.a / c
  let b' : ℝ := E + J.b / c
  have hab' : a' ≤ b' := by
    dsimp only [a', b']
    linarith [div_le_div_of_nonneg_right J.hab hc.le]
  have hsub : {lam : ℝ | c * (lam - E) ∈ J.toSet} ⊆ Set.Icc a' b' := by
    intro lam hlam
    dsimp only [Set.mem_setOf_eq, BoundedInterval.toSet] at hlam
    rcases hlam with ⟨hleft, hright⟩
    have h1 : J.a ≤ c * (lam - E) := by
      split_ifs at hleft
      · exact hleft
      · exact hleft.le
    have h2 : c * (lam - E) ≤ J.b := by
      split_ifs at hright
      · exact hright
      · exact hright.le
    have h1' : J.a / c ≤ lam - E := by
      have hdiv := div_le_div_of_nonneg_right h1 hc.le
      rwa [mul_div_cancel_left₀ (lam - E) hc.ne'] at hdiv
    have h2' : lam - E ≤ J.b / c := by
      have hdiv := div_le_div_of_nonneg_right h2 hc.le
      rwa [mul_div_cancel_left₀ (lam - E) hc.ne'] at hdiv
    exact ⟨by dsimp only [a']; linarith, by dsimp only [b']; linarith⟩
  have hmono : (∫⁻ t : ℝ, ENNReal.ofReal
      (siteSpectralMass L (Function.update V x.1 t) S x
        {lam : ℝ | c * (lam - E) ∈ J.toSet})) ≤
      ∫⁻ t : ℝ, ENNReal.ofReal
        (siteSpectralMass L (Function.update V x.1 t) S x (Set.Icc a' b')) := by
    refine MeasureTheory.lintegral_mono fun t => ?_
    exact ENNReal.ofReal_le_ofReal
      (siteSpectralMass_mono L (Function.update V x.1 t) S x hsub)
  refine hmono.trans ((lintegral_siteSpectralMass_Icc_le L V S x a' b' hab').trans_eq ?_)
  congr 1
  dsimp only [a', b', BoundedInterval.length, c]
  rw [add_sub_add_left_eq_sub, ← sub_div]

end Anderson3DGOE.Concrete
