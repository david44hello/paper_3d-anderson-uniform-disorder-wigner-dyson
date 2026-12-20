-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Defs.Model
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section

namespace Anderson3DGOE.Proofs

open scoped BigOperators

/-! ### Section 4.3: Fourth-Order Covariance Tensor Expansion and Mixing Cancellation -/

private lemma sum_mul_kronDelta {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (i : ι) :
    (∑ j : ι, f j * kronDelta i j) = f i := by
  simp only [kronDelta, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma sum_kronDelta_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ) (i : ι) :
    (∑ j : ι, kronDelta i j * f j) = f i := by
  simp only [kronDelta, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma toSiteBasis_mul_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : ι → ι → ℝ)
    (hOrtho : ∀ i j : ι, ∑ x : ι, ψ i x * ψ j x = kronDelta i j)
    (U : Matrix ι ι ℝ) (x y : ι) :
    (toSiteBasis ψ U * toSiteBasis ψ U) x y =
      ∑ i : ι, ∑ j : ι, ψ i x * (U * U) i j * ψ j y := by
  simp only [Matrix.mul_apply, toSiteBasis, Matrix.of_apply]
  have hstep :
      (∑ z : ι, (∑ i : ι, ∑ k : ι, ψ i x * U i k * ψ k z) *
        (∑ l : ι, ∑ j : ι, ψ l z * U l j * ψ j y)) =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        ψ i x * U i k * U l j * ψ j y * (∑ z : ι, ψ k z * ψ l z) := by
    have hL :
        (∑ z : ι, (∑ i : ι, ∑ k : ι, ψ i x * U i k * ψ k z) *
          (∑ l : ι, ∑ j : ι, ψ l z * U l j * ψ j y)) =
        ∑ z : ι, ∑ i : ι, ∑ k : ι, ∑ l : ι, ∑ j : ι,
          ψ i x * U i k * U l j * ψ j y * (ψ k z * ψ l z) := by
      refine Finset.sum_congr rfl (fun z _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [hL]
    -- Move z to the innermost sum and j next to i via Fintype.sum_prod_type
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    -- Now: ∑ z, ∑ k, ∑ l, ∑ j, ...  =  ∑ j, ∑ k, ∑ l, ∑ z, ...
    have hswap1 :
        (∑ z : ι, ∑ k : ι, ∑ l : ι, ∑ j : ι, ψ i x * U i k * U l j * ψ j y * (ψ k z * ψ l z)) =
        ∑ k : ι, ∑ l : ι, ∑ j : ι, ∑ z : ι, ψ i x * U i k * U l j * ψ j y * (ψ k z * ψ l z) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun l _ => Finset.sum_comm)
    rw [hswap1]
    have hswap2 :
        (∑ k : ι, ∑ l : ι, ∑ j : ι, ∑ z : ι, ψ i x * U i k * U l j * ψ j y * (ψ k z * ψ l z)) =
        ∑ j : ι, ∑ k : ι, ∑ l : ι, ∑ z : ι, ψ i x * U i k * U l j * ψ j y * (ψ k z * ψ l z) := by
      calc _ = ∑ k : ι, ∑ j : ι, ∑ l : ι, ∑ z : ι, ψ i x * U i k * U l j * ψ j y * (ψ k z * ψ l z) :=
                Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm
    rw [hswap2]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ =>
      Finset.sum_congr rfl (fun l _ => (Finset.mul_sum _ _ _).symm)))
  rw [hstep]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  simp_rw [hOrtho, sum_mul_kronDelta]
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k _ => by ring)

private lemma toSiteBasis_trace_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : ι → ι → ℝ)
    (hOrtho : ∀ i j : ι, ∑ x : ι, ψ i x * ψ j x = kronDelta i j)
    (U : Matrix ι ι ℝ) :
    Matrix.trace (toSiteBasis ψ U * toSiteBasis ψ U) = Matrix.trace (U * U) := by
  simp only [Matrix.trace, Matrix.diag]
  simp_rw [toSiteBasis_mul_entry ψ hOrtho U]
  calc (∑ x : ι, ∑ i : ι, ∑ j : ι, ψ i x * (U * U) i j * ψ j x)
      = ∑ i : ι, ∑ j : ι, (U * U) i j * (∑ x : ι, ψ i x * ψ j x) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => by ring)
    _ = ∑ i : ι, ∑ j : ι, (U * U) i j * kronDelta i j := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [hOrtho i j]))
    _ = ∑ i : ι, (U * U) i i := by
          refine Finset.sum_congr rfl (fun i _ => sum_mul_kronDelta (fun j => (U * U) i j) i)

private lemma toSiteBasis_trace_pow4 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : ι → ι → ℝ)
    (hOrtho : ∀ i j : ι, ∑ x : ι, ψ i x * ψ j x = kronDelta i j)
    (U : Matrix ι ι ℝ) :
    Matrix.trace (toSiteBasis ψ U * toSiteBasis ψ U * toSiteBasis ψ U * toSiteBasis ψ U) =
      Matrix.trace (U * U * U * U) := by
  have hsq : toSiteBasis ψ U * toSiteBasis ψ U = toSiteBasis ψ (U * U) := by
    ext x y
    exact toSiteBasis_mul_entry ψ hOrtho U x y
  have h1 : toSiteBasis ψ U * toSiteBasis ψ U * toSiteBasis ψ U * toSiteBasis ψ U =
      (toSiteBasis ψ U * toSiteBasis ψ U) * (toSiteBasis ψ U * toSiteBasis ψ U) := by
    simp [Matrix.mul_assoc]
  rw [h1, hsq, toSiteBasis_trace_sq ψ hOrtho (U * U)]
  simp [Matrix.mul_assoc]

/-- Bilinear four-leg contraction `B(U, A₁, A₂) = ⟨A₁, U^{⊗ 4} A₂⟩`. -/
private def tensorBilin {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℝ) (A₁ A₂ : ι → ι → ι → ι → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
    ∑ i' : ι, ∑ j' : ι, ∑ k' : ι, ∑ l' : ι,
      A₁ i j k l * U i i' * U j j' * U k k' * U l l' * A₂ i' j' k' l'

private lemma sum_factor4 {ι : Type*} [Fintype ι] (a b c d : ι → ℝ) :
    (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι, a i * b j * c k * d l) =
      (∑ i : ι, a i) * (∑ j : ι, b j) * (∑ k : ι, c k) * (∑ l : ι, d l) := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

private lemma tensorBilin_factor4 {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℝ) (f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ : ι → ℝ) :
    tensorBilin U (fun i j k l => f₁ i * f₂ j * f₃ k * f₄ l)
                  (fun i' j' k' l' => g₁ i' * g₂ j' * g₃ k' * g₄ l') =
      (∑ i : ι, ∑ i' : ι, f₁ i * U i i' * g₁ i') *
      (∑ j : ι, ∑ j' : ι, f₂ j * U j j' * g₂ j') *
      (∑ k : ι, ∑ k' : ι, f₃ k * U k k' * g₃ k') *
      (∑ l : ι, ∑ l' : ι, f₄ l * U l l' * g₄ l') := by
  unfold tensorBilin
  have hinner : ∀ i j k l : ι,
      (∑ i' : ι, ∑ j' : ι, ∑ k' : ι, ∑ l' : ι,
        (f₁ i * f₂ j * f₃ k * f₄ l) * U i i' * U j j' * U k k' * U l l' *
          (g₁ i' * g₂ j' * g₃ k' * g₄ l')) =
      (∑ i' : ι, f₁ i * U i i' * g₁ i') *
      (∑ j' : ι, f₂ j * U j j' * g₂ j') *
      (∑ k' : ι, f₃ k * U k k' * g₃ k') *
      (∑ l' : ι, f₄ l * U l l' * g₄ l') := by
    intro i j k l
    have hrew : ∀ i' j' k' l' : ι,
        (f₁ i * f₂ j * f₃ k * f₄ l) * U i i' * U j j' * U k k' * U l l' *
          (g₁ i' * g₂ j' * g₃ k' * g₄ l') =
        (f₁ i * U i i' * g₁ i') * (f₂ j * U j j' * g₂ j') *
        (f₃ k * U k k' * g₃ k') * (f₄ l * U l l' * g₄ l') := by intros; ring
    simp_rw [hrew]
    exact sum_factor4 _ _ _ _
  simp_rw [hinner]
  exact sum_factor4 _ _ _ _

private lemma tensorBilin_sub_left {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℝ) (A₁ A₂ B : ι → ι → ι → ι → ℝ) :
    tensorBilin U (fun i j k l => A₁ i j k l - A₂ i j k l) B =
      tensorBilin U A₁ B - tensorBilin U A₂ B := by
  unfold tensorBilin
  simp only [sub_mul, Finset.sum_sub_distrib]

private lemma tensorBilin_sub_right {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℝ) (A B₁ B₂ : ι → ι → ι → ι → ℝ) :
    tensorBilin U A (fun i j k l => B₁ i j k l - B₂ i j k l) =
      tensorBilin U A B₁ - tensorBilin U A B₂ := by
  unfold tensorBilin
  simp only [mul_sub, Finset.sum_sub_distrib]

private lemma tensorBilin_add_left {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℝ) (A₁ A₂ B : ι → ι → ι → ι → ℝ) :
    tensorBilin U (fun i j k l => A₁ i j k l + A₂ i j k l) B =
      tensorBilin U A₁ B + tensorBilin U A₂ B := by
  unfold tensorBilin
  simp only [add_mul, Finset.sum_add_distrib]

private lemma tensorBilin_add_right {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℝ) (A B₁ B₂ : ι → ι → ι → ι → ℝ) :
    tensorBilin U A (fun i j k l => B₁ i j k l + B₂ i j k l) =
      tensorBilin U A B₁ + tensorBilin U A B₂ := by
  unfold tensorBilin
  simp only [mul_add, Finset.sum_add_distrib]

private lemma tensorBilin_smul_left {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℝ) (c : ℝ) (A B : ι → ι → ι → ι → ℝ) :
    tensorBilin U (fun i j k l => c * A i j k l) B = c * tensorBilin U A B := by
  unfold tensorBilin
  simp only [mul_assoc, ← Finset.mul_sum]

private lemma tensorBilin_smul_right {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℝ) (c : ℝ) (A B : ι → ι → ι → ι → ℝ) :
    tensorBilin U A (fun i j k l => c * B i j k l) = c * tensorBilin U A B := by
  unfold tensorBilin
  have hrew : ∀ i j k l i' j' k' l' : ι,
      A i j k l * U i i' * U j j' * U k k' * U l l' * (c * B i' j' k' l') =
      c * (A i j k l * U i i' * U j j' * U k k' * U l l' * B i' j' k' l') := by intros; ring
  simp_rw [hrew, ← Finset.mul_sum]

private lemma tensorBilin_symm {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℝ) (hSymm : U.transpose = U) (A B : ι → ι → ι → ι → ℝ) :
    tensorBilin U A B = tensorBilin U B A := by
  have hU : ∀ i j : ι, U i j = U j i := fun i j => by
    have := congr_fun (congr_fun hSymm j) i
    simpa [Matrix.transpose_apply] using this
  unfold tensorBilin
  let F : (ι × ι × ι × ι) → (ι × ι × ι × ι) → ℝ := fun p q =>
    A p.1 p.2.1 p.2.2.1 p.2.2.2 * U p.1 q.1 * U p.2.1 q.2.1 *
    U p.2.2.1 q.2.2.1 * U p.2.2.2 q.2.2.2 * B q.1 q.2.1 q.2.2.1 q.2.2.2
  have hL : (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      ∑ i' : ι, ∑ j' : ι, ∑ k' : ι, ∑ l' : ι,
        A i j k l * U i i' * U j j' * U k k' * U l l' * B i' j' k' l') =
      ∑ p : ι × ι × ι × ι, ∑ q : ι × ι × ι × ι, F p q := by
    simp only [F, Fintype.sum_prod_type]
  have hR : (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      ∑ i' : ι, ∑ j' : ι, ∑ k' : ι, ∑ l' : ι,
        B i j k l * U i i' * U j j' * U k k' * U l l' * A i' j' k' l') =
      ∑ q : ι × ι × ι × ι, ∑ p : ι × ι × ι × ι, F p q := by
    simp only [F, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i' _ => Finset.sum_congr rfl (fun j' _ =>
      Finset.sum_congr rfl (fun k' _ => Finset.sum_congr rfl (fun l' _ =>
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
          Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => by
            rw [hU i' i, hU j' j, hU k' k, hU l' l]; ring))))))))
  rw [hL, hR, Finset.sum_comm]

private lemma tensorBilin_sum_left {ι α : Type*} [Fintype ι] [Fintype α]
    (U : Matrix ι ι ℝ) (A : α → ι → ι → ι → ι → ℝ) (B : ι → ι → ι → ι → ℝ) :
    tensorBilin U (fun i j k l => ∑ x : α, A x i j k l) B =
      ∑ x : α, tensorBilin U (A x) B := by
  unfold tensorBilin
  let G : (ι × ι × ι × ι) → (ι × ι × ι × ι) → α → ℝ := fun p q x =>
    A x p.1 p.2.1 p.2.2.1 p.2.2.2 * U p.1 q.1 * U p.2.1 q.2.1 *
    U p.2.2.1 q.2.2.1 * U p.2.2.2 q.2.2.2 * B q.1 q.2.1 q.2.2.1 q.2.2.2
  have hL : (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      ∑ i' : ι, ∑ j' : ι, ∑ k' : ι, ∑ l' : ι,
        (∑ x : α, A x i j k l) * U i i' * U j j' * U k k' * U l l' * B i' j' k' l') =
      ∑ p : ι × ι × ι × ι, ∑ q : ι × ι × ι × ι, ∑ x : α, G p q x := by
    simp only [G, Fintype.sum_prod_type, Finset.sum_mul]
  have hR : (∑ x : α, ∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
      ∑ i' : ι, ∑ j' : ι, ∑ k' : ι, ∑ l' : ι,
        A x i j k l * U i i' * U j j' * U k k' * U l l' * B i' j' k' l') =
      ∑ x : α, ∑ p : ι × ι × ι × ι, ∑ q : ι × ι × ι × ι, G p q x := by
    simp only [G, Fintype.sum_prod_type]
  rw [hL, hR]
  have h1 : (∑ p : ι × ι × ι × ι, ∑ q : ι × ι × ι × ι, ∑ x : α, G p q x) =
      ∑ p : ι × ι × ι × ι, ∑ x : α, ∑ q : ι × ι × ι × ι, G p q x :=
    Finset.sum_congr rfl (fun p _ => Finset.sum_comm)
  rw [h1, Finset.sum_comm]

private lemma tensorBilin_sum_right {ι α : Type*} [Fintype ι] [Fintype α]
    (U : Matrix ι ι ℝ) (hSymm : U.transpose = U)
    (A : ι → ι → ι → ι → ℝ) (B : α → ι → ι → ι → ι → ℝ) :
    tensorBilin U A (fun i j k l => ∑ x : α, B x i j k l) =
      ∑ x : α, tensorBilin U A (B x) := by
  rw [tensorBilin_symm U hSymm, tensorBilin_sum_left]
  refine Finset.sum_congr rfl (fun x _ => tensorBilin_symm U hSymm _ _)

private lemma quad_trace_pair_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hSymm : U.transpose = U) :
    (∑ i : ι, ∑ j : ι, U i j * U i j) = Matrix.trace (U * U) := by
  have hU : ∀ i j : ι, U i j = U j i := fun i j => by
    have := congr_fun (congr_fun hSymm j) i
    simpa [Matrix.transpose_apply] using this
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [hU j i]))

private lemma quad_trace_4_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hSymm : U.transpose = U) :
    (∑ i : ι, ∑ k : ι, ∑ a : ι, ∑ b : ι, U i a * U k a * U i b * U k b) =
      Matrix.trace (U * U * U * U) := by
  have hU : ∀ i j : ι, U i j = U j i := fun i j => by
    have := congr_fun (congr_fun hSymm j) i
    simpa [Matrix.transpose_apply] using this
  have hR : Matrix.trace (U * U * U * U) =
      ∑ i : ι, ∑ b : ι, ∑ k : ι, ∑ a : ι, U i a * U a k * U k b * U b i := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  rw [hR]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  -- LHS: ∑ k, ∑ a, ∑ b, U i a * U k a * U i b * U k b
  -- RHS: ∑ b, ∑ k, ∑ a, U i a * U a k * U k b * U b i
  calc (∑ k : ι, ∑ a : ι, ∑ b : ι, U i a * U k a * U i b * U k b)
      = ∑ k : ι, ∑ b : ι, ∑ a : ι, U i a * U k a * U i b * U k b :=
          Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
    _ = ∑ b : ι, ∑ k : ι, ∑ a : ι, U i a * U k a * U i b * U k b := Finset.sum_comm
    _ = ∑ b : ι, ∑ k : ι, ∑ a : ι, U i a * U a k * U k b * U b i :=
          Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun k _ =>
            Finset.sum_congr rfl (fun a _ => by rw [hU k a, hU i b]; ring)))

private lemma tensorBilin_perm23 {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℝ) (A B : ι → ι → ι → ι → ℝ) :
    tensorBilin U (fun i j k l => A i k j l) (fun i j k l => B i k j l) = tensorBilin U A B := by
  unfold tensorBilin
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun i' _ => ?_))))
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun k' _ => Finset.sum_congr rfl (fun j' _ =>
    Finset.sum_congr rfl (fun l' _ => by ring)))

private lemma tensorBilin_perm34 {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℝ) (A B : ι → ι → ι → ι → ℝ) :
    tensorBilin U (fun i j k l => A i j l k) (fun i j k l => B i j l k) = tensorBilin U A B := by
  unfold tensorBilin
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k _ =>
    Finset.sum_congr rfl (fun i' _ => Finset.sum_congr rfl (fun j' _ => ?_))))
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun l' _ => Finset.sum_congr rfl (fun k' _ => by ring))

private lemma tensorBilin_perm24 {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℝ) (A B : ι → ι → ι → ι → ℝ) :
    tensorBilin U (fun i j k l => A i l k j) (fun i j k l => B i l k j) = tensorBilin U A B := by
  -- Swap 2-4 = (swap 3-4) ∘ (swap 2-3) ∘ (swap 3-4)!
  have h1 := tensorBilin_perm34 U A B
  have h2 := tensorBilin_perm23 U (fun i j k l => A i j l k) (fun i j k l => B i j l k)
  have h3 := tensorBilin_perm34 U (fun i j k l => A i k l j) (fun i j k l => B i k l j)
  exact h3.trans (h2.trans h1)

theorem sec_4_3_cov_tensor_site_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N cN : ℝ) (ψ : ι → ι → ℝ)
    (hOrtho : ∀ i j : ι, ∑ x : ι, ψ i x * ψ j x = kronDelta i j)
    (_hComplete : ∀ x y : ι, ∑ i : ι, ψ i x * ψ i y = kronDelta x y)
    (U : Matrix ι ι ℝ) (hSymm : U.transpose = U) :
    covEigenContraction N cN ψ U = covSiteExpansion N cN (toSiteBasis ψ U) := by
  have hU : ∀ i j : ι, U i j = U j i := fun i j => by
    have := congr_fun (congr_fun hSymm j) i
    simpa [Matrix.transpose_apply] using this
  let P : ι → ι → ι → ι → ℝ := fun i j k l => ∑ x : ι, ψ i x * ψ j x * ψ k x * ψ l x
  let W₁ : ι → ι → ι → ι → ℝ := fun i j k l => kronDelta i j * kronDelta k l
  let W₂ : ι → ι → ι → ι → ℝ := fun i j k l => kronDelta i k * kronDelta j l
  let W₃ : ι → ι → ι → ι → ℝ := fun i j k l => kronDelta i l * kronDelta j k
  let W : ι → ι → ι → ι → ℝ := wickTensor
  have hW_eq : W = fun i j k l => (W₁ i j k l + W₂ i j k l) + W₃ i j k l := by
    funext i j k l; rfl
  have hexpand : covEigenContraction N cN ψ U =
      N ^ 2 * tensorBilin U P P - 2 * cN * N * tensorBilin U P W + cN ^ 2 * tensorBilin U W W := by
    change tensorBilin U (fun i j k l => N * P i j k l - cN * W i j k l)
                         (fun i j k l => N * P i j k l - cN * W i j k l) = _
    rw [tensorBilin_sub_left, tensorBilin_sub_right, tensorBilin_sub_right,
        tensorBilin_smul_left, tensorBilin_smul_right,
        tensorBilin_smul_left, tensorBilin_smul_right,
        tensorBilin_smul_left, tensorBilin_smul_right,
        tensorBilin_smul_left, tensorBilin_smul_right,
        tensorBilin_symm U hSymm W P]
    ring
  have hPP : tensorBilin U P P = ∑ x : ι, ∑ y : ι, (toSiteBasis ψ U x y) ^ 4 := by
    dsimp only [P]
    rw [tensorBilin_sum_left]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [tensorBilin_sum_right U hSymm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [tensorBilin_factor4]
    simp only [toSiteBasis, Matrix.of_apply]
    ring
  have hVV_diag : ∀ x : ι, (toSiteBasis ψ U * toSiteBasis ψ U) x x =
      ∑ i : ι, ∑ j : ι, ∑ a : ι, ψ i x * ψ j x * U i a * U j a := by
    intro x
    rw [toSiteBasis_mul_entry ψ hOrtho U x x]
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
      Finset.sum_congr rfl (fun a _ => by rw [hU a j]; ring)))
  have hPW1 : tensorBilin U P W₁ = ∑ x : ι, ((toSiteBasis ψ U * toSiteBasis ψ U) x x) ^ 2 := by
    dsimp only [P]
    rw [tensorBilin_sum_left]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    unfold tensorBilin W₁
    have hcollapse : ∀ i j k l : ι,
        (∑ i' : ι, ∑ j' : ι, ∑ k' : ι, ∑ l' : ι,
          (ψ i x * ψ j x * ψ k x * ψ l x) * U i i' * U j j' * U k k' * U l l' *
            (kronDelta i' j' * kronDelta k' l')) =
        (∑ a : ι, ψ i x * ψ j x * U i a * U j a) *
        (∑ b : ι, ψ k x * ψ l x * U k b * U l b) := by
      intro i j k l
      have h1 : ∀ i' j' k' l' : ι,
          (ψ i x * ψ j x * ψ k x * ψ l x) * U i i' * U j j' * U k k' * U l l' *
            (kronDelta i' j' * kronDelta k' l') =
          (ψ i x * ψ j x * U i i' * U j j' * kronDelta i' j') *
          (ψ k x * ψ l x * U k k' * U l l' * kronDelta k' l') := by intros; ring
      simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl (fun a _ => sum_mul_kronDelta (fun j' => ψ i x * ψ j x * U i a * U j j') a)
      · exact Finset.sum_congr rfl (fun b _ => sum_mul_kronDelta (fun l' => ψ k x * ψ l x * U k b * U l l') b)
    simp_rw [hcollapse, ← Finset.mul_sum, ← Finset.sum_mul, hVV_diag x, sq]
  -- By symmetry of P under slot permutations, B(P, W₂) = B(P, W₃) = B(P, W₁)!
  have hP23 : (fun i j k l => P i k j l) = P := by
    funext i j k l; dsimp only [P]; exact Finset.sum_congr rfl (fun x _ => by ring)
  have hP24 : (fun i j k l => P i l k j) = P := by
    funext i j k l; dsimp only [P]; exact Finset.sum_congr rfl (fun x _ => by ring)
  have hW1_23 : (fun i j k l => W₁ i k j l) = W₂ := by funext i j k l; rfl
  have hW1_24 : (fun i j k l => W₁ i l k j) = W₃ := by
    funext i j k l; simp only [W₁, W₃, kronDelta]
    by_cases h1 : i = l <;> by_cases h2 : j = k <;> simp [h1, h2, Ne.symm]
  have hPW2 : tensorBilin U P W₂ = ∑ x : ι, ((toSiteBasis ψ U * toSiteBasis ψ U) x x) ^ 2 := by
    have := tensorBilin_perm23 U P W₁
    rw [hP23, hW1_23] at this
    rw [this, hPW1]
  have hPW3 : tensorBilin U P W₃ = ∑ x : ι, ((toSiteBasis ψ U * toSiteBasis ψ U) x x) ^ 2 := by
    have := tensorBilin_perm24 U P W₁
    rw [hP24, hW1_24] at this
    rw [this, hPW1]
  have hPW : tensorBilin U P W = 3 * ∑ x : ι, ((toSiteBasis ψ U * toSiteBasis ψ U) x x) ^ 2 := by
    rw [hW_eq, tensorBilin_add_right, tensorBilin_add_right, hPW1, hPW2, hPW3]
    ring
  -- Wick-Wick pairings: 3 diagonal = (Tr U^2)^2, 6 off-diagonal = Tr(U^4)
  have hT2 := quad_trace_pair_eq U hSymm
  have hT4 := quad_trace_4_eq U hSymm
  have hW11 : tensorBilin U W₁ W₁ = (Matrix.trace (U * U)) ^ 2 := by
    change (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        ∑ i' : ι, ∑ j' : ι, ∑ k' : ι, ∑ l' : ι,
          (kronDelta i j * kronDelta k l) * U i i' * U j j' * U k k' * U l l' *
            (kronDelta i' j' * kronDelta k' l')) = (Matrix.trace (U * U)) ^ 2
    have hinner : ∀ i j k l : ι,
        (∑ i' : ι, ∑ j' : ι, ∑ k' : ι, ∑ l' : ι,
          (kronDelta i j * kronDelta k l) * U i i' * U j j' * U k k' * U l l' *
            (kronDelta i' j' * kronDelta k' l')) =
        (kronDelta i j * ∑ a : ι, U i a * U j a) *
        (kronDelta k l * ∑ b : ι, U k b * U l b) := by
      intro i j k l
      have h1 : ∀ i' j' k' l' : ι,
          (kronDelta i j * kronDelta k l) * U i i' * U j j' * U k k' * U l l' *
            (kronDelta i' j' * kronDelta k' l') =
          (kronDelta i j * (U i i' * U j j' * kronDelta i' j')) *
          (kronDelta k l * (U k k' * U l l' * kronDelta k' l')) := by intros; ring
      have h2 : (∑ i' : ι, ∑ j' : ι, ∑ k' : ι, ∑ l' : ι,
          (kronDelta i j * (U i i' * U j j' * kronDelta i' j')) *
          (kronDelta k l * (U k k' * U l l' * kronDelta k' l'))) =
          (∑ i' : ι, ∑ j' : ι, kronDelta i j * (U i i' * U j j' * kronDelta i' j')) *
          (∑ k' : ι, ∑ l' : ι, kronDelta k l * (U k k' * U l l' * kronDelta k' l')) := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
      rw [Finset.sum_congr rfl (fun i' _ => Finset.sum_congr rfl (fun j' _ =>
            Finset.sum_congr rfl (fun k' _ => Finset.sum_congr rfl (fun l' _ => h1 i' j' k' l')))), h2]
      congr 1
      · rw [Finset.sum_congr rfl (fun a _ => by rw [← Finset.mul_sum, sum_mul_kronDelta (fun j' => U i a * U j j') a]),
            ← Finset.mul_sum]
      · rw [Finset.sum_congr rfl (fun b _ => by rw [← Finset.mul_sum, sum_mul_kronDelta (fun l' => U k b * U l l') b]),
            ← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
          Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => hinner i j k l))))]
    have hsplit :
        (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
          (kronDelta i j * ∑ a : ι, U i a * U j a) *
          (kronDelta k l * ∑ b : ι, U k b * U l b)) =
        (∑ i : ι, ∑ j : ι, kronDelta i j * ∑ a : ι, U i a * U j a) *
        (∑ k : ι, ∑ l : ι, kronDelta k l * ∑ b : ι, U k b * U l b) := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsplit]
    have hdiag : (∑ i : ι, ∑ j : ι, kronDelta i j * ∑ a : ι, U i a * U j a) = Matrix.trace (U * U) := by
      have hrow : ∀ i : ι, (∑ j : ι, kronDelta i j * ∑ a : ι, U i a * U j a) = ∑ a : ι, U i a * U i a :=
        fun i => sum_kronDelta_mul (fun j => ∑ a : ι, U i a * U j a) i
      rw [Finset.sum_congr rfl (fun i _ => hrow i)]
      exact hT2
    rw [hdiag, sq]
  have hW22 : tensorBilin U W₂ W₂ = (Matrix.trace (U * U)) ^ 2 := by
    have := tensorBilin_perm23 U W₁ W₁
    rw [hW1_23] at this
    rw [this, hW11]
  have hW33 : tensorBilin U W₃ W₃ = (Matrix.trace (U * U)) ^ 2 := by
    have := tensorBilin_perm24 U W₁ W₁
    rw [hW1_24] at this
    rw [this, hW11]
  have hW12 : tensorBilin U W₁ W₂ = Matrix.trace (U * U * U * U) := by
    change (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
        ∑ i' : ι, ∑ j' : ι, ∑ k' : ι, ∑ l' : ι,
          (kronDelta i j * kronDelta k l) * U i i' * U j j' * U k k' * U l l' *
            (kronDelta i' k' * kronDelta j' l')) = Matrix.trace (U * U * U * U)
    have hinner : ∀ i j k l : ι,
        (∑ i' : ι, ∑ j' : ι, ∑ k' : ι, ∑ l' : ι,
          (kronDelta i j * kronDelta k l) * U i i' * U j j' * U k k' * U l l' *
            (kronDelta i' k' * kronDelta j' l')) =
        kronDelta i j * kronDelta k l *
          ((∑ a : ι, U i a * U k a) * (∑ b : ι, U j b * U l b)) := by
      intro i j k l
      have h1 : ∀ i' j' k' l' : ι,
          (kronDelta i j * kronDelta k l) * U i i' * U j j' * U k k' * U l l' *
            (kronDelta i' k' * kronDelta j' l') =
          (kronDelta i j * kronDelta k l) *
          ((U i i' * U k k' * kronDelta i' k') * (U j j' * U l l' * kronDelta j' l')) := by intros; ring
      rw [Finset.sum_congr rfl (fun i' _ => Finset.sum_congr rfl (fun j' _ =>
            Finset.sum_congr rfl (fun k' _ => Finset.sum_congr rfl (fun l' _ => h1 i' j' k' l'))))]
      simp only [← Finset.mul_sum]
      congr 1
      have hcol : ∀ i₁ i₂ : ι,
          (∑ i₃ : ι, U i i₁ * U k i₃ * kronDelta i₁ i₃ * ∑ l' : ι, U j i₂ * U l l' * kronDelta i₂ l') =
          (U i i₁ * U k i₁) * (U j i₂ * U l i₂) := by
        intro i₁ i₂
        have hl' : (∑ l' : ι, U j i₂ * U l l' * kronDelta i₂ l') = U j i₂ * U l i₂ :=
          sum_mul_kronDelta (fun l' => U j i₂ * U l l') i₂
        rw [hl', ← Finset.sum_mul, sum_mul_kronDelta (fun i₃ => U i i₁ * U k i₃) i₁]
      rw [Finset.sum_congr rfl (fun i₁ _ => Finset.sum_congr rfl (fun i₂ _ => hcol i₁ i₂))]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
          Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => hinner i j k l))))]
    have hkill : ∀ i k : ι,
        (∑ j : ι, ∑ l : ι, kronDelta i j * kronDelta k l *
          ((∑ a : ι, U i a * U k a) * (∑ b : ι, U j b * U l b))) =
        (∑ a : ι, U i a * U k a) * (∑ b : ι, U i b * U k b) := by
      intro i k
      have h1 : ∀ j l : ι,
          kronDelta i j * kronDelta k l * ((∑ a : ι, U i a * U k a) * (∑ b : ι, U j b * U l b)) =
          kronDelta i j * (kronDelta k l * ((∑ a : ι, U i a * U k a) * (∑ b : ι, U j b * U l b))) := by
        intros; ring
      have hrow : ∀ j : ι,
          (∑ l : ι, kronDelta i j * kronDelta k l *
            ((∑ a : ι, U i a * U k a) * (∑ b : ι, U j b * U l b))) =
          kronDelta i j * ((∑ a : ι, U i a * U k a) * (∑ b : ι, U j b * U k b)) := by
        intro j
        rw [Finset.sum_congr rfl (fun l _ => h1 j l), ← Finset.mul_sum]
        congr 1
        exact sum_kronDelta_mul (fun l => (∑ a : ι, U i a * U k a) * (∑ b : ι, U j b * U l b)) k
      rw [Finset.sum_congr rfl (fun j _ => hrow j)]
      exact sum_kronDelta_mul (fun j => (∑ a : ι, U i a * U k a) * (∑ b : ι, U j b * U k b)) i
    have houter :
        (∑ i : ι, ∑ j : ι, ∑ k : ι, ∑ l : ι,
          kronDelta i j * kronDelta k l *
            ((∑ a : ι, U i a * U k a) * (∑ b : ι, U j b * U l b))) =
        ∑ i : ι, ∑ k : ι, (∑ a : ι, U i a * U k a) * (∑ b : ι, U i b * U k b) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun k _ => hkill i k)
    rw [houter, ← hT4]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
  have hW13 : tensorBilin U W₁ W₃ = Matrix.trace (U * U * U * U) := by
    have heq1 : (fun i j k l => W₁ i j l k) = W₁ := by
      funext i j k l; simp only [W₁, kronDelta]; by_cases h : k = l <;> simp [h, Ne.symm]
    have heq2 : (fun i j k l => W₂ i j l k) = W₃ := by
      funext i j k l; rfl
    have := tensorBilin_perm34 U W₁ W₂
    rw [heq1, heq2] at this
    rw [this, hW12]
  have hW23 : tensorBilin U W₂ W₃ = Matrix.trace (U * U * U * U) := by
    have heq3 : (fun i j k l => W₃ i k j l) = W₃ := by
      funext i j k l; simp only [W₃, kronDelta]; by_cases h1 : i = l <;> by_cases h2 : j = k <;> simp [h1, h2, Ne.symm]
    have := tensorBilin_perm23 U W₁ W₃
    rw [hW1_23, heq3] at this
    rw [this, hW13]
  have hWW : tensorBilin U W W = 3 * (Matrix.trace (U * U)) ^ 2 + 6 * Matrix.trace (U * U * U * U) := by
    rw [hW_eq, tensorBilin_add_left, tensorBilin_add_left,
        tensorBilin_add_right, tensorBilin_add_right,
        tensorBilin_add_right, tensorBilin_add_right,
        tensorBilin_add_right, tensorBilin_add_right,
        tensorBilin_symm U hSymm W₂ W₁,
        tensorBilin_symm U hSymm W₃ W₁,
        tensorBilin_symm U hSymm W₃ W₂,
        hW11, hW22, hW33, hW12, hW13, hW23]
    ring
  rw [hexpand, hPP, hPW, hWW, ← toSiteBasis_trace_sq ψ hOrtho U, ← toSiteBasis_trace_pow4 ψ hOrtho U]
  unfold covSiteExpansion
  ring

theorem sec_4_3_cov_mixing_cancellation (N cN l m b : ℝ) (hN : N ≠ 0) (hl : l ≠ 0) :
    (3 : ℝ) / 4 * (N * b / l) ^ 2
      - 6 * cN / (4 * N) * (N * m / l) ^ 2 * (N * b)
      + 3 * cN ^ 2 / 4 * (N * m ^ 2 / l) ^ 2 =
    (3 : ℝ) / 4 * (N / l) ^ 2 * (b - cN * m ^ 2) ^ 2 := by
  field_simp [hN, hl]
  ring

/-! ### Section 5.2: Hellinger Affinity Lower Bounds -/

theorem sec_5_2_hellinger_affinity_1d (u : ℝ) (hu : |u| ≤ (1 : ℝ) / 2) :
    Real.exp (-(u ^ 2)) ≤ (1 + u) ^ ((1 : ℝ) / 4) / (1 + u / 2) ^ ((1 : ℝ) / 2) := by
  have hlo : -((1 : ℝ) / 2) ≤ u := (abs_le.mp hu).1
  have hhi : u ≤ (1 : ℝ) / 2 := (abs_le.mp hu).2
  have h1u : 0 < 1 + u := by linarith
  have h1u2 : 0 < 1 + u / 2 := by linarith
  have hpoly : (1 + u / 2) ^ 2 ≤ (1 + u) * (1 + 4 * u ^ 2) := by
    have h15 : 0 ≤ 15 / 4 + 4 * u := by linarith
    have hdiff : (1 + u) * (1 + 4 * u ^ 2) - (1 + u / 2) ^ 2 = u ^ 2 * (15 / 4 + 4 * u) := by ring
    nlinarith [sq_nonneg u]
  have hexp_ge : 1 + 4 * u ^ 2 ≤ Real.exp (4 * u ^ 2) := by
    linarith [Real.add_one_le_exp (4 * u ^ 2)]
  have hpow4 : (Real.exp (-(u ^ 2)) * (1 + u / 2) ^ ((1 : ℝ) / 2)) ^ (4 : ℕ) ≤
      ((1 + u) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have hl : ((1 + u / 2) ^ ((1 : ℝ) / 2)) ^ (4 : ℕ) = (1 + u / 2) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h1u2)]
      norm_num
    have hr : ((1 + u) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = 1 + u := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h1u)]
      norm_num
    rw [hl, hr]
    have hmul : Real.exp (-(4 * u ^ 2)) * (1 + u / 2) ^ 2 ≤
        Real.exp (-(4 * u ^ 2)) * ((1 + u) * Real.exp (4 * u ^ 2)) := by
      gcongr
      exact le_trans hpoly (mul_le_mul_of_nonneg_left hexp_ge (le_of_lt h1u))
    have hcancel : Real.exp (-(4 * u ^ 2)) * ((1 + u) * Real.exp (4 * u ^ 2)) = 1 + u := by
      calc Real.exp (-(4 * u ^ 2)) * ((1 + u) * Real.exp (4 * u ^ 2))
          = (1 + u) * (Real.exp (-(4 * u ^ 2)) * Real.exp (4 * u ^ 2)) := by ring
        _ = (1 + u) * Real.exp (-(4 * u ^ 2) + 4 * u ^ 2) := by rw [← Real.exp_add]
        _ = 1 + u := by simp
    have h4 : (4 : ℕ) * -(u ^ 2) = -(4 * u ^ 2) := by push_cast; ring
    rw [h4]
    linarith
  have hnn2 : 0 ≤ (1 + u) ^ ((1 : ℝ) / 4) := by positivity
  have hle_mul : Real.exp (-(u ^ 2)) * (1 + u / 2) ^ ((1 : ℝ) / 2) ≤ (1 + u) ^ ((1 : ℝ) / 4) := by
    by_contra hlt
    push Not at hlt
    have hstrict := pow_lt_pow_left₀ hlt hnn2 (by norm_num : 4 ≠ 0)
    linarith
  exact (le_div_iff₀ (Real.rpow_pos_of_pos h1u2 _)).mpr hle_mul

theorem sec_5_2_hellinger_affinity_prod {ι : Type*} [Fintype ι]
    (u : ι → ℝ) (hu : ∀ i : ι, |u i| ≤ (1 : ℝ) / 2) :
    Real.exp (-(∑ i : ι, (u i) ^ 2)) ≤
      ∏ i : ι, ((1 + u i) ^ ((1 : ℝ) / 4) / (1 + u i / 2) ^ ((1 : ℝ) / 2)) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  classical
  have hgen : ∀ s : Finset ι,
      (∏ i ∈ s, Real.exp (-(u i ^ 2))) ≤
        ∏ i ∈ s, ((1 + u i) ^ ((1 : ℝ) / 4) / (1 + u i / 2) ^ ((1 : ℝ) / 2)) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_le := sec_5_2_hellinger_affinity_1d (u a) (hu a)
      have ha_nn : 0 ≤ Real.exp (-(u a ^ 2)) := le_of_lt (Real.exp_pos _)
      have hs_nn : 0 ≤ ∏ i ∈ s, Real.exp (-(u i ^ 2)) :=
        Finset.prod_nonneg (fun i _ => le_of_lt (Real.exp_pos _))
      exact mul_le_mul ha_le ih hs_nn (le_trans ha_nn ha_le)
  exact hgen Finset.univ

/-! ### Section 5.3: Upper-Half-Plane Free-Convolution Uniqueness -/

theorem sec_5_3_free_convolution_uhp_unique {ι : Type*} [Fintype ι] [Nonempty ι]
    (D : ι → ℝ) (u₀ T : ℝ) (hT : 0 < T) (m₁ m₂ : ℂ)
    (hm₁ : 0 < m₁.im) (hm₂ : 0 < m₂.im)
    (heq₁ : m₁ = ((Fintype.card ι : ℂ))⁻¹ *
      ∑ i : ι, (((D i - u₀ : ℝ) : ℂ) - (T : ℂ) * m₁)⁻¹)
    (heq₂ : m₂ = ((Fintype.card ι : ℂ))⁻¹ *
      ∑ i : ι, (((D i - u₀ : ℝ) : ℂ) - (T : ℂ) * m₂)⁻¹) :
    m₁ = m₂ := by
  by_contra hne
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr (Fintype.card_pos (α := ι))
  let a : ι → ℂ := fun i => (((D i - u₀ : ℝ) : ℂ) - (T : ℂ) * m₁)⁻¹
  let b : ι → ℂ := fun i => (((D i - u₀ : ℝ) : ℂ) - (T : ℂ) * m₂)⁻¹
  have hden₁ : ∀ i : ι, (((D i - u₀ : ℝ) : ℂ) - (T : ℂ) * m₁) ≠ 0 := fun i h => by
    have him := congr_arg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, zero_sub, Complex.zero_im] at him
    nlinarith
  have hden₂ : ∀ i : ι, (((D i - u₀ : ℝ) : ℂ) - (T : ℂ) * m₂) ≠ 0 := fun i h => by
    have him := congr_arg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, zero_sub, Complex.zero_im] at him
    nlinarith
  have him_inv : ∀ (x : ℝ) (m : ℂ), ((((x : ℂ) - (T : ℂ) * m)⁻¹).im) =
      T * m.im * ‖((x : ℂ) - (T : ℂ) * m)⁻¹‖ ^ 2 := by
    intro x m
    rw [Complex.inv_im, norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, zero_sub, neg_neg]
    ring
  have hnorm_a : (T / n) * (∑ i : ι, ‖a i‖ ^ 2) = 1 := by
    have him := congr_arg Complex.im heq₁
    have hcast : (((Fintype.card ι : ℂ))⁻¹) = ((n⁻¹ : ℝ) : ℂ) := by simp [n]
    rw [hcast, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.im_sum] at him
    simp_rw [him_inv] at him
    have hfac : ∑ i : ι, T * m₁.im * ‖a i‖ ^ 2 = T * m₁.im * ∑ i : ι, ‖a i‖ ^ 2 := by
      rw [← Finset.mul_sum]
    rw [hfac] at him
    have hmul : m₁.im * ((T / n) * ∑ i : ι, ‖a i‖ ^ 2) = m₁.im * 1 := by
      calc m₁.im * ((T / n) * ∑ i : ι, ‖a i‖ ^ 2)
          = n⁻¹ * (T * m₁.im * ∑ i : ι, ‖a i‖ ^ 2) := by ring
        _ = m₁.im := him.symm
        _ = m₁.im * 1 := by ring
    exact mul_left_cancel₀ (ne_of_gt hm₁) hmul
  have hnorm_b : (T / n) * (∑ i : ι, ‖b i‖ ^ 2) = 1 := by
    have him := congr_arg Complex.im heq₂
    have hcast : (((Fintype.card ι : ℂ))⁻¹) = ((n⁻¹ : ℝ) : ℂ) := by simp [n]
    rw [hcast, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.im_sum] at him
    simp_rw [him_inv] at him
    have hfac : ∑ i : ι, T * m₂.im * ‖b i‖ ^ 2 = T * m₂.im * ∑ i : ι, ‖b i‖ ^ 2 := by
      rw [← Finset.mul_sum]
    rw [hfac] at him
    have hmul : m₂.im * ((T / n) * ∑ i : ι, ‖b i‖ ^ 2) = m₂.im * 1 := by
      calc m₂.im * ((T / n) * ∑ i : ι, ‖b i‖ ^ 2)
          = n⁻¹ * (T * m₂.im * ∑ i : ι, ‖b i‖ ^ 2) := by ring
        _ = m₂.im := him.symm
        _ = m₂.im * 1 := by ring
    exact mul_left_cancel₀ (ne_of_gt hm₂) hmul
  have hsub_term : ∀ i : ι, a i - b i = (T : ℂ) * (m₁ - m₂) * (a i * b i) := by
    intro i
    dsimp [a, b]
    have h1 := hden₁ i
    have h2 := hden₂ i
    field_simp [h1, h2]
    ring
  have hprod_one : ((T : ℂ) / (n : ℂ)) * (∑ i : ι, a i * b i) = 1 := by
    have hdiff : m₁ - m₂ = ((Fintype.card ι : ℂ))⁻¹ * ∑ i : ι, (a i - b i) := by
      rw [Finset.sum_sub_distrib, mul_sub]
      rw [← heq₁, ← heq₂]
    simp_rw [hsub_term, ← Finset.mul_sum] at hdiff
    have hne0 : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr hne
    have hfact : (m₁ - m₂) * (((T : ℂ) / (n : ℂ)) * ∑ i : ι, a i * b i) = (m₁ - m₂) * 1 := by
      calc (m₁ - m₂) * (((T : ℂ) / (n : ℂ)) * ∑ i : ι, a i * b i)
          = ((Fintype.card ι : ℂ))⁻¹ * ((T : ℂ) * (m₁ - m₂) * ∑ i : ι, a i * b i) := by
              simp only [n, Complex.ofReal_natCast, div_eq_mul_inv]; ring
        _ = m₁ - m₂ := hdiff.symm
        _ = (m₁ - m₂) * 1 := by ring
    exact mul_left_cancel₀ hne0 hfact
  have hre_sum : (T / n) * (∑ i : ι, (a i * b i).re) = 1 := by
    have hre := congr_arg Complex.re hprod_one
    have hcast : ((T : ℂ) / (n : ℂ)) = ((T / n : ℝ) : ℂ) := by simp
    rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum, Complex.one_re] at hre
    exact hre
  have hsq_zero : ∑ i : ι, ‖a i - starRingEnd ℂ (b i)‖ ^ 2 = 0 := by
    have hexpand : ∀ i : ι,
        ‖a i - starRingEnd ℂ (b i)‖ ^ 2 = ‖a i‖ ^ 2 + ‖b i‖ ^ 2 - 2 * (a i * b i).re := by
      intro i
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]
      ring
    simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have ha' : ∑ i : ι, ‖a i‖ ^ 2 = n / T := by
      field_simp [ne_of_gt hT, ne_of_gt hn_pos] at hnorm_a ⊢
      linarith
    have hb' : ∑ i : ι, ‖b i‖ ^ 2 = n / T := by
      field_simp [ne_of_gt hT, ne_of_gt hn_pos] at hnorm_b ⊢
      linarith
    have hab' : ∑ i : ι, (a i * b i).re = n / T := by
      field_simp [ne_of_gt hT, ne_of_gt hn_pos] at hre_sum ⊢
      linarith
    rw [ha', hb', hab']
    ring
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hi₀_zero : ‖a i₀ - starRingEnd ℂ (b i₀)‖ ^ 2 = 0 := by
    have hle := Finset.single_le_sum (f := fun i => ‖a i - starRingEnd ℂ (b i)‖ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)
    linarith [sq_nonneg ‖a i₀ - starRingEnd ℂ (b i₀)‖]
  have heq_ab : a i₀ = starRingEnd ℂ (b i₀) :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hi₀_zero))
  have ha_im_pos : 0 < (a i₀).im := by
    rw [show (a i₀).im = T * m₁.im * ‖a i₀‖ ^ 2 from him_inv (D i₀ - u₀) m₁]
    have ha_ne : a i₀ ≠ 0 := inv_ne_zero (hden₁ i₀)
    have hna : 0 < ‖a i₀‖ := norm_pos_iff.mpr ha_ne
    positivity
  have hb_im_pos : 0 < (b i₀).im := by
    rw [show (b i₀).im = T * m₂.im * ‖b i₀‖ ^ 2 from him_inv (D i₀ - u₀) m₂]
    have hb_ne : b i₀ ≠ 0 := inv_ne_zero (hden₂ i₀)
    have hnb : 0 < ‖b i₀‖ := norm_pos_iff.mpr hb_ne
    positivity
  have him_eq := congr_arg Complex.im heq_ab
  simp only [Complex.conj_im] at him_eq
  linarith

end Anderson3DGOE.Proofs
