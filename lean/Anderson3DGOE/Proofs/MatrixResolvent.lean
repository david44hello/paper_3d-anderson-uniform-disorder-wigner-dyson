-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Defs.Model
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Anderson3DGOE.Proofs

open scoped BigOperators

private lemma inv_sub_mul_I_im (a y : ℝ) :
    ((((a : ℂ) - (y : ℂ) * Complex.I)⁻¹)).im = y / (a ^ 2 + y ^ 2) := by
  rw [Complex.inv_im]
  have hre : ((a : ℂ) - (y : ℂ) * Complex.I).re = a := by simp
  have him : ((a : ℂ) - (y : ℂ) * Complex.I).im = -y := by simp
  have hns : Complex.normSq ((a : ℂ) - (y : ℂ) * Complex.I) = a ^ 2 + y ^ 2 := by
    rw [Complex.normSq_apply, hre, him]
    ring
  rw [him, hns]
  ring

private lemma norm_sq_sub_mul_I (a y : ℝ) :
    ‖(a : ℂ) - (y : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + y ^ 2 := by
  have hre : ((a : ℂ) - (y : ℂ) * Complex.I).re = a := by simp
  have him : ((a : ℂ) - (y : ℂ) * Complex.I).im = -y := by simp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  ring

/-- Section 3 Eq. (3.1) (rectangular Schur lift identity). -/
theorem sec_3_rect_schur_lift {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (M_AA : Matrix α α ℂ) (M_AB : Matrix α β ℂ) (M_BA : Matrix β α ℂ) (M_BB : Matrix β β ℂ)
    (G_AA : Matrix α α ℂ) (G_AB : Matrix α β ℂ) (G_BA : Matrix β α ℂ) (G_BB : Matrix β β ℂ)
    (L_A : Matrix β α ℂ) (L_B : Matrix β β ℂ)
    (hSymmM : (Matrix.fromBlocks M_AA M_AB M_BA M_BB).transpose =
      Matrix.fromBlocks M_AA M_AB M_BA M_BB)
    (hInv : Matrix.fromBlocks M_AA M_AB M_BA M_BB *
      Matrix.fromBlocks G_AA G_AB G_BA G_BB = 1)
    (_hInvR : Matrix.fromBlocks G_AA G_AB G_BA G_BB *
      Matrix.fromBlocks M_AA M_AB M_BA M_BB = 1)
    (hLeftInv : L_A * M_AB + L_B * M_BB = 1) :
    let J_B : Matrix β α ℂ := -(L_A * M_AA + L_B * M_BA)
    let J_full : Matrix (α ⊕ β) α ℂ := fun i j => Sum.casesOn i (fun a => (1 : Matrix α α ℂ) a j) (fun b => J_B b j)
    let W_full : Matrix (α ⊕ β) (α ⊕ β) ℂ := Matrix.fromBlocks 0 0 L_A L_B
    let W_colA : Matrix (α ⊕ β) α ℂ := fun i j => W_full i (Sum.inl j)
    Matrix.fromBlocks G_AA G_AB G_BA G_BB =
      J_full * G_AA * J_full.transpose + J_full * W_colA.transpose + W_full := by
  intro J_B J_full W_full W_colA
  set M := Matrix.fromBlocks M_AA M_AB M_BA M_BB
  set G := Matrix.fromBlocks G_AA G_AB G_BA G_BB
  have hSymmG : G.transpose = G := by
    have h1 : G.transpose * M = 1 := by
      calc G.transpose * M = G.transpose * M.transpose := by rw [hSymmM]
        _ = (M * G).transpose := (Matrix.transpose_mul M G).symm
        _ = (1 : Matrix (α ⊕ β) (α ⊕ β) ℂ).transpose := by rw [hInv]
        _ = 1 := Matrix.transpose_one
    calc G.transpose = G.transpose * 1 := (Matrix.mul_one _).symm
      _ = G.transpose * (M * G) := by rw [hInv]
      _ = (G.transpose * M) * G := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * G := by rw [h1]
      _ = G := Matrix.one_mul _
  have hSymmG_blocks :
      G_AA.transpose = G_AA ∧ G_BA.transpose = G_AB ∧
      G_AB.transpose = G_BA ∧ G_BB.transpose = G_BB := by
    have h := hSymmG
    simp only [G, Matrix.fromBlocks_transpose, Matrix.fromBlocks_inj] at h
    exact h
  obtain ⟨hSymmGAA, hSymmGBA, _, _⟩ := hSymmG_blocks
  have hMG_blocks :
      M_AA * G_AA + M_AB * G_BA = 1 ∧
      M_AA * G_AB + M_AB * G_BB = 0 ∧
      M_BA * G_AA + M_BB * G_BA = 0 ∧
      M_BA * G_AB + M_BB * G_BB = 1 := by
    have h := hInv
    rw [← Matrix.fromBlocks_one] at h
    simp only [M, G, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at h
    exact h
  obtain ⟨hMG11, hMG12, hMG21, hMG22⟩ := hMG_blocks
  have hGBA : G_BA = J_B * G_AA + L_A := by
    have h1 := congrArg (L_A * ·) hMG11
    have h2 := congrArg (L_B * ·) hMG21
    have hsum : L_A * (M_AA * G_AA + M_AB * G_BA) + L_B * (M_BA * G_AA + M_BB * G_BA) =
        L_A * (1 : Matrix α α ℂ) + L_B * (0 : Matrix β α ℂ) := by rw [h1, h2]
    have hlhs : (L_A * M_AA + L_B * M_BA) * G_AA + (L_A * M_AB + L_B * M_BB) * G_BA = L_A := by
      simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_one,
        Matrix.mul_zero, add_zero, add_assoc, add_left_comm, add_comm] using hsum
    rw [hLeftInv, Matrix.one_mul] at hlhs
    calc G_BA = -((L_A * M_AA + L_B * M_BA) * G_AA) +
            ((L_A * M_AA + L_B * M_BA) * G_AA + G_BA) := by abel
      _ = -((L_A * M_AA + L_B * M_BA) * G_AA) + L_A := by rw [hlhs]
      _ = J_B * G_AA + L_A := by rw [← Matrix.neg_mul]
  have hGBB0 : G_BB = J_B * G_AB + L_B := by
    have h1 := congrArg (L_A * ·) hMG12
    have h2 := congrArg (L_B * ·) hMG22
    have hsum : L_A * (M_AA * G_AB + M_AB * G_BB) + L_B * (M_BA * G_AB + M_BB * G_BB) =
        L_A * (0 : Matrix α β ℂ) + L_B * (1 : Matrix β β ℂ) := by rw [h1, h2]
    have hlhs : (L_A * M_AA + L_B * M_BA) * G_AB + (L_A * M_AB + L_B * M_BB) * G_BB = L_B := by
      simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_one,
        Matrix.mul_zero, zero_add, add_zero, add_assoc, add_left_comm, add_comm] using hsum
    rw [hLeftInv, Matrix.one_mul] at hlhs
    calc G_BB = -((L_A * M_AA + L_B * M_BA) * G_AB) +
            ((L_A * M_AA + L_B * M_BA) * G_AB + G_BB) := by abel
      _ = -((L_A * M_AA + L_B * M_BA) * G_AB) + L_B := by rw [hlhs]
      _ = J_B * G_AB + L_B := by rw [← Matrix.neg_mul]
  have hGAB : G_AB = G_AA * J_B.transpose + L_A.transpose := by
    calc G_AB = G_BA.transpose := hSymmGBA.symm
      _ = (J_B * G_AA + L_A).transpose := by rw [hGBA]
      _ = G_AA.transpose * J_B.transpose + L_A.transpose := by
            rw [Matrix.transpose_add, Matrix.transpose_mul]
      _ = G_AA * J_B.transpose + L_A.transpose := by rw [hSymmGAA]
  have hGBB : G_BB = J_B * G_AA * J_B.transpose + J_B * L_A.transpose + L_B := by
    rw [hGBB0, hGAB, Matrix.mul_add, Matrix.mul_assoc]
  have hJG_inl : ∀ a k, (J_full * G_AA) (Sum.inl a) k = G_AA a k := by
    intro a k
    rw [Matrix.mul_apply]
    simp [J_full, Matrix.one_apply]
  have hJG_inr : ∀ b k, (J_full * G_AA) (Sum.inr b) k = (J_B * G_AA) b k := by
    intro b k
    rw [Matrix.mul_apply, Matrix.mul_apply]
  have hJW_inl : ∀ a j, (J_full * W_colA.transpose) (Sum.inl a) j = W_colA j a := by
    intro a j
    rw [Matrix.mul_apply]
    simp [J_full, Matrix.one_apply, Matrix.transpose_apply]
  have hJW_inr : ∀ b j, (J_full * W_colA.transpose) (Sum.inr b) j =
      ∑ k : α, J_B b k * W_colA j k := by
    intro b j
    rw [Matrix.mul_apply]
    rfl
  ext i j
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply]
  cases i with
  | inl a =>
    cases j with
    | inl a' =>
      rw [hJW_inl]
      simp_rw [hJG_inl]
      dsimp only [G]
      simp [J_full, W_full, W_colA, Matrix.one_apply]
    | inr b' =>
      rw [hJW_inl]
      simp_rw [hJG_inl]
      dsimp only [G]
      have h := congrFun (congrFun hGAB a) b'
      simpa [J_full, W_full, W_colA, Matrix.mul_apply, Matrix.transpose_apply] using h
  | inr b =>
    cases j with
    | inl a' =>
      rw [hJW_inr]
      simp_rw [hJG_inr]
      dsimp only [G]
      have h := congrFun (congrFun hGBA b) a'
      simpa [J_full, W_full, W_colA, Matrix.one_apply] using h
    | inr b' =>
      rw [hJW_inr]
      simp_rw [hJG_inr]
      dsimp only [G]
      have h := congrFun (congrFun hGBB b) b'
      simpa [J_full, W_full, W_colA, Matrix.mul_apply, Matrix.transpose_apply] using h

/-- Section 3 (Proposition 3.1 eigenvector delocalization step). -/
theorem sec_3_eigenvector_deloc_from_resolvent {ι : Type*} [Fintype ι]
    (evals weights : ι → ℝ) (hw : ∀ i : ι, 0 ≤ weights i) (k : ι) (y : ℝ) (hy : 0 < y) :
    weights k ≤
      y * (∑ i : ι, (weights i : ℂ) * (((evals i - evals k : ℝ) : ℂ) - (y : ℂ) * Complex.I)⁻¹).im := by
  have him_sum :
      (∑ i : ι, (weights i : ℂ) * (((evals i - evals k : ℝ) : ℂ) - (y : ℂ) * Complex.I)⁻¹).im =
      ∑ i : ι, weights i * (y / ((evals i - evals k) ^ 2 + y ^ 2)) := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [inv_sub_mul_I_im]
  rw [him_sum]
  have hsingle : weights k * (y / ((evals k - evals k) ^ 2 + y ^ 2)) ≤
      ∑ i : ι, weights i * (y / ((evals i - evals k) ^ 2 + y ^ 2)) := by
    refine Finset.single_le_sum
      (f := fun i => weights i * (y / ((evals i - evals k) ^ 2 + y ^ 2)))
      (fun i _ => mul_nonneg (hw i) (div_nonneg hy.le (add_nonneg (sq_nonneg (evals i - evals k)) (sq_nonneg y))))
      (Finset.mem_univ k)
  have hcalc : y * (weights k * (y / ((evals k - evals k) ^ 2 + y ^ 2))) = weights k := by
    have hy0 : y ≠ 0 := hy.ne'
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    field_simp
  calc weights k
      = y * (weights k * (y / ((evals k - evals k) ^ 2 + y ^ 2))) := hcalc.symm
    _ ≤ y * ∑ i : ι, weights i * (y / ((evals i - evals k) ^ 2 + y ^ 2)) :=
        mul_le_mul_of_nonneg_left hsingle hy.le

/-- Section 4.2 Eq. (4.3) (scalar identity): `2 (Im z)^2 = ‖z‖^2 - Re(z^2)`. -/
theorem sec_4_2_physical_comparison_scalar (z : ℂ) :
    2 * z.im ^ 2 = ‖z‖ ^ 2 - (z ^ 2).re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq z, Complex.mul_re]
  ring

/-- Section 4.2 Eq. (4.3) (trace identity). -/
theorem sec_4_2_physical_comparison_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (hSymm : G.transpose = G) (h : ℝ) (b : ι → ℝ) :
    2 * h * Matrix.trace
      (G.map Complex.im * Matrix.diagonal b * G.map Complex.im * Matrix.diagonal b) =
      ∑ i : ι, ∑ j : ι, b i * (h * ‖G i j‖ ^ 2 - h * ((G i j) ^ 2).re) * b j := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.map_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hji : G j i = G i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hSymm i) j
  rw [hji]
  have hsc := sec_4_2_physical_comparison_scalar (G i j)
  linarith [show 2 * h * ((G i j).im * b j * (G i j).im * b i) =
      b i * (h * (2 * (G i j).im ^ 2)) * b j by ring,
    show b i * (h * (2 * (G i j).im ^ 2)) * b j =
      b i * (h * (‖G i j‖ ^ 2 - ((G i j) ^ 2).re)) * b j by rw [hsc],
    show b i * (h * (‖G i j‖ ^ 2 - ((G i j) ^ 2).re)) * b j =
      b i * (h * ‖G i j‖ ^ 2 - h * ((G i j) ^ 2).re) * b j by ring]

/-- Section 6 (Proof of Theorem 1.1): Exact Poisson-kernel identity for the unfolded resolvent. -/
theorem sec_6_poisson_resolvent_identity (lam E Nrho u b : ℝ)
    (hNrho : 0 < Nrho) (hb : 0 < b) :
    ((((((lam - E : ℝ) : ℂ) - ((u : ℂ) + (b : ℂ) * Complex.I) / (Nrho : ℂ))⁻¹).im) /
      (Real.pi * Nrho)) =
    poissonKernel b (Nrho * (lam - E) - u) := by
  have hN0 : Nrho ≠ 0 := hNrho.ne'
  have hz : (((lam - E : ℝ) : ℂ) - ((u : ℂ) + (b : ℂ) * Complex.I) / (Nrho : ℂ)) =
      (((lam - E - u / Nrho : ℝ) : ℂ) - ((b / Nrho : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
      rw [Complex.div_ofReal_re]
      simp [sub_eq_add_neg]
    · simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
        Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_sub]
      rw [Complex.div_ofReal_im]
      simp
  rw [hz, inv_sub_mul_I_im, poissonKernel]
  have hden1 : (Nrho * (lam - E) - u) ^ 2 + b ^ 2 ≠ 0 := by positivity
  have hden2 : (lam - E - u / Nrho) ^ 2 + (b / Nrho) ^ 2 ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Section 6 (Proof of Theorem 1.1): Vertical spectral denominator ratio bound. -/
theorem sec_6_resolvent_vertical_lipschitz_scalar (lam u η y : ℝ)
    (hη : 0 < η) (hηy : η ≤ y) :
    ‖((((lam - u : ℝ) : ℂ) - (η : ℂ) * Complex.I)⁻¹ -
      (((lam - u : ℝ) : ℂ) - (y : ℂ) * Complex.I)⁻¹)‖ ≤
    (y / η) * ((((lam - u : ℝ) : ℂ) - (y : ℂ) * Complex.I)⁻¹).im := by
  set a : ℝ := lam - u
  set zη : ℂ := (a : ℂ) - (η : ℂ) * Complex.I
  set zy : ℂ := (a : ℂ) - (y : ℂ) * Complex.I
  have hy : 0 < y := lt_of_lt_of_le hη hηy
  have hzη0 : zη ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [zη] at him
    linarith
  have hzy0 : zy ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [zy] at him
    linarith
  have hdiff : zη⁻¹ - zy⁻¹ = ((η - y : ℝ) : ℂ) * Complex.I * (zη * zy)⁻¹ := by
    have hsub : zy - zη = ((η - y : ℝ) : ℂ) * Complex.I := by
      simp only [zη, zy, Complex.ofReal_sub]
      ring
    rw [← hsub]
    field_simp [hzη0, hzy0]
  rw [hdiff, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
    norm_inv, norm_mul, inv_sub_mul_I_im]
  have habs : |η - y| = y - η := by
    rw [abs_of_nonpos (by linarith)]
    ring
  rw [habs]
  have hnzη : 0 < ‖zη‖ := norm_pos_iff.mpr hzη0
  have hnzy : 0 < ‖zy‖ := norm_pos_iff.mpr hzy0
  have hsqη : ‖zη‖ ^ 2 = a ^ 2 + η ^ 2 := norm_sq_sub_mul_I a η
  have hsqy : ‖zy‖ ^ 2 = a ^ 2 + y ^ 2 := norm_sq_sub_mul_I a y
  have hratio : (η / y) * ‖zy‖ ≤ ‖zη‖ := by
    have hsq_le : ((η / y) * ‖zy‖) ^ 2 ≤ ‖zη‖ ^ 2 := by
      rw [mul_pow, hsqy, hsqη]
      have h1 : (η / y) ^ 2 ≤ 1 := by
        rw [div_pow, div_le_one (by positivity)]
        nlinarith
      have h2 : (η / y) ^ 2 * y ^ 2 = η ^ 2 := by
        have hy0 : y ≠ 0 := hy.ne'
        field_simp
      nlinarith [sq_nonneg a]
    nlinarith [mul_nonneg (div_nonneg hη.le hy.le) hnzy.le, hnzη.le]
  have hstep1 : (y - η) * (‖zη‖ * ‖zy‖)⁻¹ ≤ y * (((η / y) * ‖zy‖) * ‖zy‖)⁻¹ := by
    have hpos1 : 0 < (η / y) * ‖zy‖ * ‖zy‖ := by positivity
    have hinv_le : (‖zη‖ * ‖zy‖)⁻¹ ≤ ((η / y) * ‖zy‖ * ‖zy‖)⁻¹ :=
      inv_anti₀ hpos1 (mul_le_mul_of_nonneg_right hratio hnzy.le)
    have hnum_le : y - η ≤ y := by linarith
    calc (y - η) * (‖zη‖ * ‖zy‖)⁻¹
        ≤ y * (‖zη‖ * ‖zy‖)⁻¹ := mul_le_mul_of_nonneg_right hnum_le (by positivity)
      _ ≤ y * (((η / y) * ‖zy‖) * ‖zy‖)⁻¹ := mul_le_mul_of_nonneg_left hinv_le hy.le
  have hrhs : y * (((η / y) * ‖zy‖) * ‖zy‖)⁻¹ = (y / η) * (y / (a ^ 2 + y ^ 2)) := by
    have hsqy' : ‖zy‖ * ‖zy‖ = a ^ 2 + y ^ 2 := by rw [← sq, hsqy]
    have hden0 : a ^ 2 + y ^ 2 ≠ 0 := by positivity
    have hη0 : η ≠ 0 := hη.ne'
    have hy0 : y ≠ 0 := hy.ne'
    rw [mul_assoc, hsqy']
    field_simp
  linarith

/-- Section 6 (Proof of Theorem 1.1): Exact Sherman–Morrison rank-one diagonal resolvent
identity `R'_{xx} = R_{xx} / (1 + (w' - w) R_{xx})`. -/
theorem sec_6_sherman_morrison_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M₀ R R' : Matrix ι ι ℂ) (x : ι) (w w' : ℂ)
    (_hR : rankOneUpdate M₀ x w * R = 1)
    (hR' : rankOneUpdate M₀ x w' * R' = 1)
    (hRL : R * rankOneUpdate M₀ x w = 1)
    (hdenom : 1 + (w' - w) * R x x ≠ 0) :
    R' x x = R x x / (1 + (w' - w) * R x x) := by
  set E : Matrix ι ι ℂ := Matrix.of fun i j => if i = x ∧ j = x then w' - w else 0
  have hdiff : rankOneUpdate M₀ x w' = rankOneUpdate M₀ x w + E := by
    ext i j
    simp only [rankOneUpdate, E, Matrix.add_apply, Matrix.of_apply]
    split_ifs <;> ring
  have hmat : R = R' + R * E * R' := by
    calc R = R * 1 := (Matrix.mul_one R).symm
      _ = R * (rankOneUpdate M₀ x w' * R') := by rw [hR']
      _ = (R * (rankOneUpdate M₀ x w + E)) * R' := by rw [hdiff, Matrix.mul_assoc]
      _ = (R * rankOneUpdate M₀ x w + R * E) * R' := by rw [Matrix.mul_add]
      _ = (1 + R * E) * R' := by rw [hRL]
      _ = R' + R * E * R' := by rw [Matrix.add_mul, Matrix.one_mul]
  have hentry := congrFun (congrFun hmat x) x
  have hRER : (R * E * R') x x = R x x * (w' - w) * R' x x := by
    simp only [Matrix.mul_apply, E, Matrix.of_apply]
    have hinner : ∀ k : ι, (∑ j : ι, R x j * (if j = x ∧ k = x then w' - w else 0)) =
        if k = x then R x x * (w' - w) else 0 := by
      intro k
      by_cases hk : k = x
      · simp [hk]
      · simp [hk]
    simp_rw [hinner]
    simp
  rw [Matrix.add_apply, hRER] at hentry
  have hlin : R x x = R' x x * (1 + (w' - w) * R x x) := by
    linear_combination hentry
  exact (eq_div_iff hdenom).mpr hlin.symm

/-- Section 6 (Proof of Theorem 1.1): Uniform-in-`w'` rank-one resolvent bound. -/
theorem sec_6_rank_one_uniform_bound (r r' w w' : ℂ) (M : ℝ)
    (hM : 0 ≤ M) (hr : ‖r‖ ≤ M) (hw : ‖w' - w‖ * M ≤ (1 : ℝ) / 2)
    (hsm : r' = r / (1 + (w' - w) * r)) :
    ‖r'‖ ≤ 2 * M := by
  have hprod : ‖(w' - w) * r‖ ≤ (1 : ℝ) / 2 := by
    rw [norm_mul]
    calc ‖w' - w‖ * ‖r‖ ≤ ‖w' - w‖ * M := mul_le_mul_of_nonneg_left hr (norm_nonneg _)
      _ ≤ (1 : ℝ) / 2 := hw
  have hden : (1 : ℝ) / 2 ≤ ‖(1 : ℂ) + (w' - w) * r‖ := by
    have htri : (1 : ℝ) ≤ ‖(1 : ℂ) + (w' - w) * r‖ + ‖(w' - w) * r‖ := by
      have h1 : (1 : ℂ) = (1 + (w' - w) * r) - (w' - w) * r := by ring
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
        _ = ‖(1 + (w' - w) * r) - (w' - w) * r‖ := by rw [← h1]
        _ ≤ ‖(1 : ℂ) + (w' - w) * r‖ + ‖(w' - w) * r‖ := norm_sub_le _ _
    linarith
  rw [hsm, norm_div]
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- Section 6 (Proof of Theorem 1.1): Spectral Ward bound for the squared diagonal resolvent. -/
theorem sec_6_resolvent_ward_sq_bound {ι : Type*} [Fintype ι]
    (evals weights : ι → ℝ) (hw : ∀ i : ι, 0 ≤ weights i) (u y : ℝ) (hy : 0 < y) :
    ‖∑ i : ι, (weights i : ℂ) * ((((evals i - u : ℝ) : ℂ) - (y : ℂ) * Complex.I)⁻¹) ^ 2‖ ≤
      (∑ i : ι, (weights i : ℂ) * (((evals i - u : ℝ) : ℂ) - (y : ℂ) * Complex.I)⁻¹).im / y := by
  have htri :
      ‖∑ i : ι, (weights i : ℂ) * ((((evals i - u : ℝ) : ℂ) - (y : ℂ) * Complex.I)⁻¹) ^ 2‖ ≤
      ∑ i : ι, ‖(weights i : ℂ) * ((((evals i - u : ℝ) : ℂ) - (y : ℂ) * Complex.I)⁻¹) ^ 2‖ :=
    norm_sum_le _ _
  have hrhs :
      (∑ i : ι, (weights i : ℂ) * (((evals i - u : ℝ) : ℂ) - (y : ℂ) * Complex.I)⁻¹).im / y =
      ∑ i : ι, ‖(weights i : ℂ) * ((((evals i - u : ℝ) : ℂ) - (y : ℂ) * Complex.I)⁻¹) ^ 2‖ := by
    rw [Complex.im_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      inv_sub_mul_I_im, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hw i), norm_pow, norm_inv, inv_pow, norm_sq_sub_mul_I]
    have hy0 : y ≠ 0 := hy.ne'
    have hden0 : (evals i - u) ^ 2 + y ^ 2 ≠ 0 := by positivity
    field_simp
  linarith

end Anderson3DGOE.Proofs
