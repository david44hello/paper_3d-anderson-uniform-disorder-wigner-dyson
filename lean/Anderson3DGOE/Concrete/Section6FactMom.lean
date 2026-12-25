-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Defs.ConcreteModel
public import Anderson3DGOE.Concrete.Lemma61
public import Anderson3DGOE.Concrete.StageInterfaces
public import Anderson3DGOE.Concrete.Section6Replacement
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

@[expose] public section

namespace Anderson3DGOE.Concrete

open scoped BigOperators ENNReal
open MeasureTheory

/-! ### Concrete Section 6: Proof of Theorem 1.1(b) (Local Factorial Moments on `C_c(ℝ^k)`)

Zero Prokhorov, zero Radon-measure topology, zero own steps assumed:
1. Finite-difference Laplace inversion (`laplace_to_product_moment`) + uniform falling-factorial
   bounds (`concrete_lem_6_1_factorial_counts` & `S1.factorial_bound`) gives convergence of
   `𝔼[∏_j 𝒳_N(h_j)] → 𝔼[∏_j 𝒮_1(h_j)]` for all `h_j ∈ C_c^+(ℝ)`.
2. Induction on `k` via the exact distinct-tuple recurrence (`orderedDistinctSum_succ_recurrence`)
   yields convergence of `𝔼[∑^{≠} ∏_r g_r(x_{i_r})]` for all `g_r ∈ C_c^+(ℝ)`.
3. Stone–Weierstrass on `[-R-1, R+1]^k` (`approx_compactContK_by_tensor_products`) + uniform
   `k`-th falling-factorial bounds gives convergence for every `O ∈ C_c(ℝ^k)` (`k ≥ 1`)!
-/

/-! #### 1. Elementary Moment & Finite-Difference Laplace Lemmas -/

private lemma finset_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma finset_prod_le_one {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  calc ∏ i ∈ s, f i ≤ ∏ _i ∈ s, (1 : ℝ) := finset_prod_le_prod hf0 hf1
    _ = 1 := by simp

/-- For all `n, p : ℕ`, `n^p ≤ (2p)^p + 2^p * (n)_p`. -/
theorem pow_le_fallingFactorial (n p : ℕ) :
    (n : ℝ) ^ p ≤ ((2 * p : ℝ)) ^ p + (2 : ℝ) ^ p * (fallingFactorial n p : ℝ) := by
  by_cases hnp : n ≤ 2 * p
  · have h1 : (n : ℝ) ^ p ≤ ((2 * p : ℝ)) ^ p := by
      gcongr
      exact_mod_cast hnp
    have h2 : 0 ≤ (2 : ℝ) ^ p * (fallingFactorial n p : ℝ) := by positivity
    linarith
  · push Not at hnp
    have hdesc : ∀ q : ℕ, (fallingFactorial n q : ℝ) = ∏ j ∈ Finset.range q, ((n - j : ℕ) : ℝ) := by
      intro q
      unfold fallingFactorial
      induction q with
      | zero => simp
      | succ r ih =>
        rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih, mul_comm]
    have hpow : (n : ℝ) ^ p ≤ (2 : ℝ) ^ p * (fallingFactorial n p : ℝ) := by
      rw [hdesc p, show (n : ℝ) ^ p = ∏ _j ∈ Finset.range p, (n : ℝ) by simp,
          show (2 : ℝ) ^ p = ∏ _j ∈ Finset.range p, (2 : ℝ) by simp,
          ← Finset.prod_mul_distrib]
      refine finset_prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun j hj => ?_
      have hjp : j < p := Finset.mem_range.mp hj
      have hnat : n ≤ 2 * (n - j) := by omega
      exact_mod_cast hnat
    have h1 : 0 ≤ ((2 * p : ℝ)) ^ p := by positivity
    linarith

/-- For `t ≥ 0`, `1 - t ≤ exp(-t) ≤ 1 - t + t^2 / 2`. -/
private lemma exp_neg_quad_bounds {t : ℝ} (ht : 0 ≤ t) :
    1 - t ≤ Real.exp (-t) ∧ Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  constructor
  · linarith [Real.add_one_le_exp (-t)]
  · let g : ℝ → ℝ := fun u => 1 - u + u ^ 2 / 2 - Real.exp (-u)
    have hderiv : ∀ u : ℝ, HasDerivAt g (-1 + u + Real.exp (-u)) u := fun u => by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
        have h1' : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (0 - 1) u :=
          (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
        rwa [zero_sub] at h1'
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := by
        have hp := (hasDerivAt_pow 2 u).div_const 2
        convert hp using 1; ring
      have h3 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-(Real.exp (-u))) u := by
        simpa using (hasDerivAt_id u).neg.exp
      convert (h1.add h2).sub h3 using 1; ring
    have hmono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hderiv u).continuousAt.continuousWithinAt)
        (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt) fun u _ => ?_
      rw [(hderiv u).deriv]
      linarith [Real.add_one_le_exp (-u)]
    have hg0 : g 0 = 0 := by simp [g]
    have hgt := hmono (by norm_num : (0 : ℝ) ∈ Set.Ici 0) ht ht
    rw [hg0] at hgt
    dsimp only [g] at hgt
    linarith

/-- Exact inclusion-exclusion expansion of `∏_j ((1 - exp(-δ X_j)) / δ)` into `2^m` Laplace terms. -/
theorem prod_one_sub_exp_div (m : ℕ) (δ : ℝ) (X : Fin m → ℝ) :
    (∏ j : Fin m, ((1 - Real.exp (-(δ * X j))) / δ)) =
      δ⁻¹ ^ m * ∑ A : Finset (Fin m), (-1 : ℝ) ^ A.card * Real.exp (-(δ * ∑ j ∈ A, X j)) := by
  have h1 : (∏ j : Fin m, ((1 - Real.exp (-(δ * X j))) / δ)) =
      δ⁻¹ ^ m * ∏ j : Fin m, ((-Real.exp (-(δ * X j))) + 1) := by
    simp_rw [div_eq_inv_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1
    refine Finset.prod_congr rfl fun j _ => by ring
  rw [h1]
  congr 1
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp only [Finset.prod_const_one, mul_one, Finset.prod_neg, ← Real.exp_sum,
    Finset.sum_neg_distrib, ← Finset.mul_sum]

/-- Uniform error bound between `∏ X_j` and its `δ`-finite-difference Laplace approximation. -/
theorem abs_prod_sub_prod_exp_div_le (m : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (X : Fin m → ℝ) (hX : ∀ j, 0 ≤ X j) :
    |(∏ j : Fin m, X j) - ∏ j : Fin m, ((1 - Real.exp (-(δ * X j))) / δ)| ≤
      (δ / 2) * (1 + ∑ j : Fin m, X j) ^ (m + 1) := by
  by_cases hm0 : m = 0
  · subst hm0; simp; positivity
  let b : Fin m → ℝ := fun j => (1 - Real.exp (-(δ * X j))) / δ
  have hb_bounds : ∀ j : Fin m, 0 ≤ b j ∧ b j ≤ X j ∧ X j - b j ≤ (δ / 2) * (X j) ^ 2 := by
    intro j
    have ht : 0 ≤ δ * X j := mul_nonneg hδ.le (hX j)
    have hq := exp_neg_quad_bounds ht
    have hle1 : Real.exp (-(δ * X j)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    refine ⟨div_nonneg (by linarith) hδ.le, ?_, ?_⟩
    · rw [div_le_iff₀ hδ]; linarith [hq.1]
    · dsimp only [b]
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hδ]
      nlinarith [hq.2]
  set S : ℝ := 1 + ∑ j : Fin m, X j
  have hS_ge1 : 1 ≤ S := by
    have : 0 ≤ ∑ j : Fin m, X j := Finset.sum_nonneg fun j _ => hX j
    linarith
  have hX_le_S : ∀ j : Fin m, X j ≤ S := fun j => by
    have := Finset.single_le_sum (f := X) (fun i _ => hX i) (Finset.mem_univ j)
    linarith
  have hind : ∀ s : Finset (Fin m),
      0 ≤ (∏ j ∈ s, X j) - (∏ j ∈ s, b j) ∧
      (∏ j ∈ s, X j) - (∏ j ∈ s, b j) ≤ (∑ j ∈ s, (X j - b j)) * S ^ (s.card - 1) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha,
          Finset.card_insert_of_notMem ha, Nat.add_sub_cancel]
      have hXa : 0 ≤ X a := hX a
      have hba : 0 ≤ b a := (hb_bounds a).1
      have hba_le : b a ≤ X a := (hb_bounds a).2.1
      have hPs_nn : 0 ≤ ∏ j ∈ s, b j := Finset.prod_nonneg fun j _ => (hb_bounds j).1
      have hP_le : ∏ j ∈ s, b j ≤ ∏ j ∈ s, X j := by linarith [ih.1]
      have hPs_S : ∏ j ∈ s, X j ≤ S ^ s.card := by
        calc ∏ j ∈ s, X j ≤ ∏ _j ∈ s, S := finset_prod_le_prod (fun j _ => hX j) (fun j _ => hX_le_S j)
          _ = S ^ s.card := by simp
      refine ⟨by nlinarith, ?_⟩
      have hident : X a * ∏ j ∈ s, X j - b a * ∏ j ∈ s, b j =
          (X a - b a) * (∏ j ∈ s, X j) + b a * ((∏ j ∈ s, X j) - ∏ j ∈ s, b j) := by ring
      rw [hident]
      have h1 : (X a - b a) * (∏ j ∈ s, X j) ≤ (X a - b a) * S ^ s.card :=
        mul_le_mul_of_nonneg_left hPs_S (by linarith)
      have h2 : b a * ((∏ j ∈ s, X j) - ∏ j ∈ s, b j) ≤ (∑ j ∈ s, (X j - b j)) * S ^ s.card := by
        by_cases hs : s.card = 0
        · rw [Finset.card_eq_zero.mp hs]; simp
        · have hsucc : s.card - 1 + 1 = s.card := Nat.sub_add_cancel (Nat.pos_of_ne_zero hs)
          have hba_S : b a ≤ S := le_trans hba_le (hX_le_S a)
          calc b a * ((∏ j ∈ s, X j) - ∏ j ∈ s, b j)
              ≤ S * ((∑ j ∈ s, (X j - b j)) * S ^ (s.card - 1)) :=
                mul_le_mul hba_S ih.2 ih.1 (by linarith)
            _ = (∑ j ∈ s, (X j - b j)) * (S ^ (s.card - 1) * S) := by ring
            _ = (∑ j ∈ s, (X j - b j)) * S ^ s.card := by rw [← pow_succ, hsucc]
      linarith
  have huniv := hind Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at huniv
  rw [abs_of_nonneg huniv.1]
  have hsum_sq : (∑ j : Fin m, (X j) ^ 2) ≤ S ^ 2 := by
    have hle : (∑ j : Fin m, (X j) ^ 2) ≤ (∑ j : Fin m, X j) ^ 2 := by
      have h1 : ∀ j : Fin m, (X j) ^ 2 ≤ X j * ∑ i : Fin m, X i := by
        intro j
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := X) (fun i _ => hX i) (Finset.mem_univ j)) (hX j)
      calc ∑ j : Fin m, (X j) ^ 2 ≤ ∑ j : Fin m, X j * ∑ i : Fin m, X i := Finset.sum_le_sum fun j _ => h1 j
        _ = (∑ j : Fin m, X j) ^ 2 := by rw [← Finset.sum_mul, sq]
    have hnn : 0 ≤ ∑ j : Fin m, X j := Finset.sum_nonneg fun j _ => hX j
    nlinarith
  have hdiff_sum : (∑ j : Fin m, (X j - b j)) ≤ (δ / 2) * S ^ 2 := by
    calc ∑ j : Fin m, (X j - b j) ≤ ∑ j : Fin m, (δ / 2) * (X j) ^ 2 :=
          Finset.sum_le_sum fun j _ => (hb_bounds j).2.2
      _ = (δ / 2) * ∑ j : Fin m, (X j) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (δ / 2) * S ^ 2 := mul_le_mul_of_nonneg_left hsum_sq (by positivity)
  have hpow_le : S ^ 2 * S ^ (m - 1) ≤ S ^ (m + 1) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hS_ge1 (by omega)
  calc (∏ j : Fin m, X j) - ∏ j : Fin m, b j
      ≤ (∑ j : Fin m, (X j - b j)) * S ^ (m - 1) := huniv.2
    _ ≤ ((δ / 2) * S ^ 2) * S ^ (m - 1) := mul_le_mul_of_nonneg_right hdiff_sum (by positivity)
    _ = (δ / 2) * (S ^ 2 * S ^ (m - 1)) := by ring
    _ ≤ (δ / 2) * S ^ (m + 1) := mul_le_mul_of_nonneg_left hpow_le (by positivity)

/-! #### 2. Combinatorial Distinct-Tuple Recurrence (No Stirling Numbers Needed!) -/

/-- Exact recurrence expressing the `(k+1)`-tuple ordered distinct sum as a product with a
1-point sum minus `k` merged `k`-tuple ordered distinct sums. Holds on ANY finite index type `ι`! -/
theorem orderedDistinctSum_succ_recurrence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (pts : ι → ℝ) (k : ℕ) (g : Fin (k + 1) → ℝ → ℝ) :
    (∑ tup : Fin (k + 1) ↪ ι, ∏ r : Fin (k + 1), g r (pts (tup r))) =
    (∑ tup' : Fin k ↪ ι, ∏ r : Fin k, g r.castSucc (pts (tup' r))) *
      (∑ i : ι, g (Fin.last k) (pts i)) -
    ∑ s : Fin k, ∑ tup' : Fin k ↪ ι,
      ∏ r : Fin k,
        (if r = s then g s.castSucc (pts (tup' s)) * g (Fin.last k) (pts (tup' s))
         else g r.castSucc (pts (tup' r))) := by
  classical
  -- Expand the product sum `(∑ tup') * (∑ i)` into `∑ tup', ∑ i` and split `i` into `i ∈ range tup'` vs `i ∉ range tup'`!
  have hprod :
      (∑ tup' : Fin k ↪ ι, ∏ r : Fin k, g r.castSucc (pts (tup' r))) *
        (∑ i : ι, g (Fin.last k) (pts i)) =
      ∑ tup' : Fin k ↪ ι,
        ((∑ i ∈ Finset.univ.filter (fun i : ι => ∀ s : Fin k, tup' s ≠ i),
            (∏ r : Fin k, g r.castSucc (pts (tup' r))) * g (Fin.last k) (pts i)) +
         (∑ i ∈ Finset.univ.filter (fun i : ι => ∃ s : Fin k, tup' s = i),
            (∏ r : Fin k, g r.castSucc (pts (tup' r))) * g (Fin.last k) (pts i))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun tup' _ => ?_
    rw [Finset.mul_sum]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ι))
      (p := fun i : ι => ∀ s : Fin k, tup' s ≠ i)
      (f := fun i : ι => (∏ r : Fin k, g r.castSucc (pts (tup' r))) * g (Fin.last k) (pts i))).symm
    rw [hsplit]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp
  -- Part 1: the `∀ s, tup' s ≠ i` sum equals `∑ tup : Fin (k + 1) ↪ ι, ...`!
  have hpart1 :
      (∑ tup' : Fin k ↪ ι,
        ∑ i ∈ Finset.univ.filter (fun i : ι => ∀ s : Fin k, tup' s ≠ i),
          (∏ r : Fin k, g r.castSucc (pts (tup' r))) * g (Fin.last k) (pts i)) =
      ∑ tup : Fin (k + 1) ↪ ι, ∏ r : Fin (k + 1), g r (pts (tup r)) := by
    let e : (Fin (k + 1) ↪ ι) ≃ Σ tup' : Fin k ↪ ι, {i : ι // ∀ s : Fin k, tup' s ≠ i} :=
      { toFun := fun tup =>
          ⟨⟨fun r => tup r.castSucc, fun a b hab => Fin.castSucc_inj.mp (tup.injective hab)⟩,
           ⟨tup (Fin.last k), fun s hs => Fin.castSucc_ne_last s (tup.injective hs)⟩⟩
        invFun := fun ⟨tup', ⟨i, hi⟩⟩ =>
          ⟨Fin.snoc (α := fun _ => ι) (fun r => tup' r) i, by
            intro a b hab
            revert hab
            refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hab
            · rfl
            · rw [Fin.snoc_last (α := fun _ => ι), Fin.snoc_castSucc (α := fun _ => ι)] at hab
              exact absurd hab.symm (hi b')
            · rw [Fin.snoc_last (α := fun _ => ι), Fin.snoc_castSucc (α := fun _ => ι)] at hab
              exact absurd hab (hi a')
            · rw [Fin.snoc_castSucc (α := fun _ => ι), Fin.snoc_castSucc (α := fun _ => ι)] at hab
              exact congrArg Fin.castSucc (tup'.injective hab)⟩
        left_inv := fun tup => by
          apply Function.Embedding.ext
          intro r
          refine Fin.lastCases ?_ (fun r' => ?_) r
          · exact Fin.snoc_last (α := fun _ => ι) _ _
          · exact Fin.snoc_castSucc (α := fun _ => ι) _ _ r'
        right_inv := fun ⟨tup', ⟨i, hi⟩⟩ => by
          have hfst : (⟨fun r => Fin.snoc (α := fun _ => ι) (fun r => tup' r) i r.castSucc,
              fun a b hab => Fin.castSucc_inj.mp (by
                dsimp only at hab
                have h1 := Fin.snoc_castSucc (α := fun _ => ι) i (fun r => tup' r) a
                have h2 := Fin.snoc_castSucc (α := fun _ => ι) i (fun r => tup' r) b
                rw [h1, h2] at hab
                exact congrArg Fin.castSucc (tup'.injective hab))⟩ : Fin k ↪ ι) = tup' :=
            Function.Embedding.ext fun r => Fin.snoc_castSucc (α := fun _ => ι) i (fun r => tup' r) r
          refine Sigma.ext hfst ?_
          exact (Subtype.heq_iff_coe_eq fun x => forall_congr' fun s => by
            change Fin.snoc (α := fun _ => ι) (fun r => tup' r) i s.castSucc ≠ x ↔ tup' s ≠ x
            rw [Fin.snoc_castSucc (α := fun _ => ι)]).mpr
            (Fin.snoc_last (α := fun _ => ι) i (fun r => tup' r)) }
    rw [← Equiv.sum_comp e.symm]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun tup' _ => ?_
    have hcoe : (∑ i : {i : ι // ∀ s : Fin k, tup' s ≠ i},
        ∏ r : Fin (k + 1), g r (pts (e.symm ⟨tup', i⟩ r))) =
      ∑ i ∈ Finset.univ.filter (fun i : ι => ∀ s : Fin k, tup' s ≠ i),
        (∏ r : Fin k, g r.castSucc (pts (tup' r))) * g (Fin.last k) (pts i) := by
      have hterm : ∀ i : {i : ι // ∀ s : Fin k, tup' s ≠ i},
          (∏ r : Fin (k + 1), g r (pts (e.symm ⟨tup', i⟩ r))) =
          (∏ r : Fin k, g r.castSucc (pts (tup' r))) * g (Fin.last k) (pts i.1) := fun ⟨i, hi⟩ => by
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun r _ => ?_
          congr 2; exact Fin.snoc_castSucc (α := fun _ => ι) _ _ r
        · congr 2; exact Fin.snoc_last (α := fun _ => ι) _ _
      simp_rw [hterm]
      exact (Finset.sum_subtype (Finset.univ.filter fun i : ι => ∀ s : Fin k, tup' s ≠ i)
        (fun _ => by simp)
        (fun i => (∏ r : Fin k, g r.castSucc (pts (tup' r))) * g (Fin.last k) (pts i))).symm
    exact hcoe.symm
  -- Part 2: the `∃ s, tup' s = i` sum equals the merged sum over `s : Fin k`!
  have hpart2 :
      (∑ tup' : Fin k ↪ ι,
        ∑ i ∈ Finset.univ.filter (fun i : ι => ∃ s : Fin k, tup' s = i),
          (∏ r : Fin k, g r.castSucc (pts (tup' r))) * g (Fin.last k) (pts i)) =
      ∑ s : Fin k, ∑ tup' : Fin k ↪ ι,
        ∏ r : Fin k,
          (if r = s then g s.castSucc (pts (tup' s)) * g (Fin.last k) (pts (tup' s))
           else g r.castSucc (pts (tup' r))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun tup' _ => ?_
    have himg : (Finset.univ.filter fun i : ι => ∃ s : Fin k, tup' s = i) =
        Finset.univ.image (fun s : Fin k => tup' s) := by
      ext i; simp
    rw [himg, Finset.sum_image (fun a _ b _ hab => tup'.injective hab)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
    conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
    simp only [↓reduceIte]
    have herase : (∏ r ∈ Finset.univ.erase s,
        if r = s then g s.castSucc (pts (tup' s)) * g (Fin.last k) (pts (tup' s))
        else g r.castSucc (pts (tup' r))) =
        ∏ r ∈ Finset.univ.erase s, g r.castSucc (pts (tup' r)) := by
      refine Finset.prod_congr rfl fun r hr => ?_
      have hne : r ≠ s := (Finset.mem_erase.mp hr).1
      simp [hne]
    rw [herase]
    ring
  rw [hprod, Finset.sum_add_distrib, hpart1, hpart2]
  ring

/-! #### 3. Stone–Weierstrass Tensor-Product Approximation on `ℝ^k` -/

/-- Piecewise-linear tent cutoff `χ ∈ C_c^+(ℝ)` with `0 ≤ χ ≤ 1`, `χ = 1` on `[-R, R]`,
and `χ = 0` outside `[-R - 1, R + 1]`. -/
noncomputable def tentCutoff (R : ℝ) (x : ℝ) : ℝ :=
  max 0 (min 1 (R + 1 - |x|))

theorem tentCutoff_props (R : ℝ) (hR : 0 < R) :
    IsNonnegCompactCont (tentCutoff R) ∧
    (∀ x, 0 ≤ tentCutoff R x ∧ tentCutoff R x ≤ 1) ∧
    (∀ x ∈ Set.Icc (-R) R, tentCutoff R x = 1) ∧
    (∀ x, x ∉ Set.Icc (-(R + 1)) (R + 1) → tentCutoff R x = 0) := by
  have hcont : Continuous (tentCutoff R) := by
    unfold tentCutoff
    exact continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))
  have hbounds : ∀ x, 0 ≤ tentCutoff R x ∧ tentCutoff R x ≤ 1 := fun x => by
    unfold tentCutoff
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hone : ∀ x ∈ Set.Icc (-R) R, tentCutoff R x = 1 := fun x hx => by
    unfold tentCutoff
    have habs : |x| ≤ R := abs_le.mpr hx
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  have hzero : ∀ x, x ∉ Set.Icc (-(R + 1)) (R + 1) → tentCutoff R x = 0 := fun x hx => by
    unfold tentCutoff
    have habs : R + 1 < |x| := by
      by_contra hle
      push Not at hle
      exact hx (abs_le.mp hle)
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have hcs : HasCompactSupport (tentCutoff R) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(R + 1)) (b := R + 1)) fun x hx => ?_
    by_contra hnot
    exact hx (hzero x hnot)
  exact ⟨⟨hcont, hcs, fun x => (hbounds x).1⟩, hbounds, hone, hzero⟩

/-- Stone–Weierstrass approximation of any `O ∈ C_c(ℝ^k)` (`k ≥ 1`) by a finite signed sum of
tensor products `∏ r, g_a r (x r)` with EVERY `g_a r ∈ C_c^+(ℝ)` supported in `[-R-1, R+1]`. -/
theorem approx_compactContK_by_tensor_products (k : ℕ) (O : (Fin k → ℝ) → ℝ)
    (hO : IsCompactContK k O) (R : ℝ) (hR : 0 < R)
    (hsupp : ∀ x : Fin k → ℝ, (∃ r : Fin k, x r ∉ Set.Icc (-R) R) → O x = 0)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (g : Fin n → Fin k → ℝ → ℝ),
      (∀ a r, IsNonnegCompactCont (g a r)) ∧
      (∀ a r u, u ∉ Set.Icc (-(R + 1)) (R + 1) → g a r u = 0) ∧
      ∀ x : Fin k → ℝ,
        |O x - ∑ a : Fin n, c a * ∏ r : Fin k, g a r (x r)| ≤
          δ * ∏ r : Fin k, (if x r ∈ Set.Icc (-(R + 1)) (R + 1) then (1 : ℝ) else 0) := by
  -- Define the subalgebra `A ⊆ C(Fin k → ℝ, ℝ)` generated by all single-coordinate functions
  -- `x ↦ x r` (actually `Algebra.adjoin ℝ {f_r | r : Fin k}`)!
  let coordMap (r : Fin k) : C(Fin k → ℝ, ℝ) := ⟨fun x => x r, continuous_apply r⟩
  let A : Subalgebra ℝ C(Fin k → ℝ, ℝ) := Algebra.adjoin ℝ (Set.range coordMap)
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hne : ∃ r : Fin k, x r ≠ y r := Function.ne_iff.mp hxy
    rcases hne with ⟨r, hr⟩
    refine ⟨coordMap r, ⟨coordMap r, Algebra.subset_adjoin ⟨r, rfl⟩, rfl⟩, hr⟩
  let K : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k => Set.Icc (-(R + 1)) (R + 1)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨P, hP_mem, hP_near⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      hsep ⟨O, hO.1⟩ hK (by linarith : 0 < δ / 2)
  -- Every element `P ∈ Algebra.adjoin ℝ (Set.range coordMap)` is a finite linear combination of
  -- tensor products `∏ r : Fin k, h a r (x r)` with `h a r : ℝ → ℝ` continuous!
  have htensor : ∀ Q ∈ A, ∃ (m : ℕ) (d : Fin m → ℝ) (h : Fin m → Fin k → ℝ → ℝ),
      (∀ a r, Continuous (h a r)) ∧
      ∀ x : Fin k → ℝ, Q x = ∑ a : Fin m, d a * ∏ r : Fin k, h a r (x r) := by
    intro Q hQ
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hQ
    · rintro _ ⟨r₀, rfl⟩
      refine ⟨1, fun _ => 1, fun _ r u => if r = r₀ then u else 1,
        fun _ r => by
          by_cases h : r = r₀
          · simp only [h, ↓reduceIte]; exact continuous_id
          · simp only [h, ↓reduceIte]; exact continuous_const,
        fun x => ?_⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul,
        coordMap, ContinuousMap.coe_mk]
      rw [Finset.prod_eq_single r₀]
      · simp
      · intro r _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ r₀) h
    · intro c
      refine ⟨1, fun _ => c, fun _ _ _ => 1, fun _ _ => continuous_const, fun x => ?_⟩
      simp [Algebra.algebraMap_eq_smul_one]
    · rintro Q₁ Q₂ _ _ ⟨m₁, d₁, h₁, hc₁, heq₁⟩ ⟨m₂, d₂, h₂, hc₂, heq₂⟩
      refine ⟨m₁ + m₂, Fin.append d₁ d₂, Fin.append h₁ h₂,
        fun a r => Fin.addCases (fun i => by simpa using hc₁ i r) (fun j => by simpa using hc₂ j r) a,
        fun x => ?_⟩
      simp only [ContinuousMap.add_apply, heq₁ x, heq₂ x, Fin.sum_univ_add,
        Fin.append_left, Fin.append_right]
    · rintro Q₁ Q₂ _ _ ⟨m₁, d₁, h₁, hc₁, heq₁⟩ ⟨m₂, d₂, h₂, hc₂, heq₂⟩
      let e : Fin (m₁ * m₂) ≃ Fin m₁ × Fin m₂ := finProdFinEquiv.symm
      refine ⟨m₁ * m₂, fun a => d₁ (e a).1 * d₂ (e a).2,
        fun a r u => h₁ (e a).1 r u * h₂ (e a).2 r u,
        fun a r => (hc₁ (e a).1 r).mul (hc₂ (e a).2 r), fun x => ?_⟩
      simp only [ContinuousMap.mul_apply, heq₁ x, heq₂ x, Finset.sum_mul, Finset.mul_sum]
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      simp only [Equiv.apply_symm_apply, Finset.prod_mul_distrib]
      ring
  rcases htensor P hP_mem with ⟨m, d, h, hcont, hPeq⟩
  -- Multiply each `h a r` by `tentCutoff R` and split into positive and negative parts!
  have hχ := tentCutoff_props R hR
  let hp : Fin m → Fin k → Bool → ℝ → ℝ := fun a r sgn u =>
    if sgn then max 0 (h a r u * tentCutoff R u) else max 0 (-(h a r u * tentCutoff R u))
  have hhp_cc : ∀ a r sgn, IsNonnegCompactCont (hp a r sgn) := fun a r sgn => by
    refine ⟨?_, ?_, fun u => by dsimp only [hp]; split_ifs <;> exact le_max_left _ _⟩
    · dsimp only [hp]; split_ifs
      · exact continuous_const.max ((hcont a r).mul hχ.1.1)
      · exact continuous_const.max (((hcont a r).mul hχ.1.1).neg)
    · refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(R + 1)) (b := R + 1)) fun u hu => ?_
      by_contra hnot
      have h0 : tentCutoff R u = 0 := hχ.2.2.2 u hnot
      exact hu (by dsimp only [hp]; split_ifs <;> simp [h0])
  have hhp_supp : ∀ a r sgn u, u ∉ Set.Icc (-(R + 1)) (R + 1) → hp a r sgn u = 0 := fun a r sgn u hu => by
    have h0 : tentCutoff R u = 0 := hχ.2.2.2 u hu
    dsimp only [hp]; split_ifs <;> simp [h0]
  have hsplit_prod : ∀ (a : Fin m) (x : Fin k → ℝ),
      (∏ r : Fin k, (h a r (x r) * tentCutoff R (x r))) =
      ∑ sgn : Fin k → Bool,
        (∏ r : Fin k, if sgn r then (1 : ℝ) else (-1 : ℝ)) *
          ∏ r : Fin k, hp a r (sgn r) (x r) := by
    intro a x
    have hpt : ∀ r : Fin k, h a r (x r) * tentCutoff R (x r) =
        ∑ sgn : Bool, (if sgn then (1 : ℝ) else (-1 : ℝ)) * hp a r sgn (x r) := fun r => by
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul, hp]
      by_cases hnonneg : 0 ≤ h a r (x r) * tentCutoff R (x r)
      · rw [max_eq_right hnonneg, max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    simp_rw [hpt, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun sgn _ => ?_
    rw [Finset.prod_mul_distrib]
  -- Reindex `(Fin m) × (Fin k → Bool)` by `Fin N_tot`!
  let idxEquiv := (Fintype.equivFin (Fin m × (Fin k → Bool))).symm
  refine ⟨Fintype.card (Fin m × (Fin k → Bool)),
    fun idx => d (idxEquiv idx).1 * ∏ r : Fin k, (if (idxEquiv idx).2 r then (1 : ℝ) else (-1 : ℝ)),
    fun idx r u => hp (idxEquiv idx).1 r ((idxEquiv idx).2 r) u,
    fun idx r => hhp_cc _ r _,
    fun idx r u hu => hhp_supp _ r _ u hu,
    fun x => ?_⟩
  have hQ_eq : (∑ idx, (d (idxEquiv idx).1 * ∏ r : Fin k, (if (idxEquiv idx).2 r then (1 : ℝ) else (-1 : ℝ))) *
      ∏ r : Fin k, hp (idxEquiv idx).1 r ((idxEquiv idx).2 r) (x r)) =
      P x * ∏ r : Fin k, tentCutoff R (x r) := by
    rw [Equiv.sum_comp idxEquiv (fun p : Fin m × (Fin k → Bool) =>
      (d p.1 * ∏ r : Fin k, (if p.2 r then (1 : ℝ) else (-1 : ℝ))) * ∏ r : Fin k, hp p.1 r (p.2 r) (x r)),
      Fintype.sum_prod_type, hPeq x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_rhs => rw [mul_assoc, ← Finset.prod_mul_distrib, hsplit_prod a x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun sgn _ => by ring
  rw [hQ_eq]
  by_cases hxK : x ∈ K
  · have hind1 : (∏ r : Fin k, if x r ∈ Set.Icc (-(R + 1)) (R + 1) then (1 : ℝ) else 0) = 1 := by
      refine Finset.prod_eq_one fun r _ => ?_
      have hr : x r ∈ Set.Icc (-(R + 1)) (R + 1) := hxK r (Set.mem_univ r)
      exact if_pos hr
    rw [hind1, mul_one]
    have hP_x : |P x - O x| < δ / 2 := by
      simpa [Real.norm_eq_abs] using hP_near x hxK
    by_cases hxR : ∀ r : Fin k, x r ∈ Set.Icc (-R) R
    · have hχ1 : (∏ r : Fin k, tentCutoff R (x r)) = 1 :=
        Finset.prod_eq_one fun r _ => hχ.2.2.1 (x r) (hxR r)
      rw [hχ1, mul_one, abs_sub_comm]
      linarith
    · push Not at hxR
      have hOx : O x = 0 := hsupp x hxR
      rw [hOx, zero_sub, abs_neg, abs_mul]
      have hχ_le1 : |∏ r : Fin k, tentCutoff R (x r)| ≤ 1 := by
        rw [abs_of_nonneg (Finset.prod_nonneg fun r _ => (hχ.2.1 (x r)).1)]
        exact finset_prod_le_one (fun r _ => (hχ.2.1 (x r)).1) (fun r _ => (hχ.2.1 (x r)).2)
      rw [hOx, sub_zero] at hP_x
      have hmul := mul_le_mul (le_of_lt hP_x) hχ_le1 (abs_nonneg _) (by positivity)
      linarith
  · -- `x ∉ K`: some `x r₀ ∉ [-R-1, R+1]`, so both `O x = 0` and `∏ tentCutoff = 0`!
    have hex : ∃ r₀ : Fin k, x r₀ ∉ Set.Icc (-(R + 1)) (R + 1) := by
      by_contra hall
      push Not at hall
      exact hxK fun r _ => hall r
    rcases hex with ⟨r₀, hr₀⟩
    have hOx : O x = 0 := hsupp x ⟨r₀, fun h => hr₀ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    have hχ0 : (∏ r : Fin k, tentCutoff R (x r)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r₀) (hχ.2.2.2 (x r₀) hr₀)
    have hind0 : (∏ r : Fin k, if x r ∈ Set.Icc (-(R + 1)) (R + 1) then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r₀) (if_neg hr₀)
    rw [hOx, hχ0, hind0]
    simp

/-! #### 4. Concrete `S1` Linear Statistic & Ordered Sum Helpers -/

theorem ConcreteSine1.linearStat_eq_finset_sum (S1 : ConcreteSine1)
    (f : ℝ → ℝ) (R : ℝ) (hR : 0 < R) (hsupp : ∀ u, u ∉ Set.Icc (-R) R → f u = 0) (ω : S1.Ω) :
    S1.linearStat f ω =
      ∑ x ∈ (S1.pts_finite ω (BoundedInterval.mkIcc (-R) R (by linarith))).toFinset, f x := by
  classical
  unfold ConcreteSine1.linearStat
  set fin := (S1.pts_finite ω (BoundedInterval.mkIcc (-R) R (by linarith))).toFinset
  let s : Finset {x : ℝ // x ∈ S1.pts ω} :=
    fin.attach.map ⟨fun x => ⟨x.1, ((S1.pts_finite ω _).mem_toFinset.mp x.2).1⟩,
      fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab)⟩
  rw [tsum_eq_sum (s := s)]
  · rw [Finset.sum_map]
    exact Finset.sum_attach fin f
  · intro ⟨x, hx⟩ hnot
    apply hsupp x
    intro hxI
    apply hnot
    have hmem : x ∈ fin := (S1.pts_finite ω _).mem_toFinset.mpr ⟨hx, by
      simp [BoundedInterval.mkIcc, BoundedInterval.toSet, hxI.1, hxI.2]⟩
    exact Finset.mem_map.mpr ⟨⟨x, hmem⟩, Finset.mem_attach _ _, rfl⟩

theorem ConcreteSine1.measurable_linearStat (S1 : ConcreteSine1)
    (f : ℝ → ℝ) (hf : IsNonnegCompactCont f) :
    Measurable (S1.linearStat f) := by
  classical
  -- Dyadic step-function approximation from below (identical to `Lemma61.measurable_sum_unfolded_cont`)!
  have hbdd : Bornology.IsBounded (tsupport f) := hf.2.1.isBounded
  rcases hbdd.subset_closedBall (0 : ℝ) with ⟨R₀, hR₀⟩
  set R : ℝ := max R₀ 1
  have hR : 0 < R := by positivity
  have hsupp : ∀ u, u ∉ Set.Icc (-R) R → f u = 0 := fun u hu => by
    by_contra hne
    have hball := hR₀ (subset_tsupport f (Function.mem_support.mpr hne))
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
    exact hu (abs_le.mp (le_trans hball (le_max_left _ _)))
  let cell (n : ℕ) (k : ℤ) : BoundedInterval :=
    { a := (k : ℝ) / (2 ^ n : ℝ)
      b := ((k + 1 : ℤ) : ℝ) / (2 ^ n : ℝ)
      hab := by
        have hpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
        gcongr; exact_mod_cast (by omega : k ≤ k + 1)
      leftClosed := true
      rightClosed := false }
  let cellVal (n : ℕ) (k : ℤ) : ℝ := sInf (f '' Set.Icc ((cell n k).a) ((cell n k).b))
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
  have hstep_tendsto : ∀ u : ℝ, Filter.Tendsto (fun n : ℕ => stepFn n u) Filter.atTop (nhds (f u)) := by
    intro u
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hf.1.continuousAt (x := u)) (ε / 2) (by linarith)
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (|u| + 1)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / δ)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have hn1 : |u| + 1 < (n : ℝ) := lt_of_lt_of_le hN₁ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
    have hn2 : 1 / δ < (n : ℝ) := lt_of_lt_of_le hN₂ (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
    have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have h2n_ge : (n : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := n))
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
    have hcellVal_le : cellVal n k₀ ≤ f u := by
      apply csInf_le ⟨0, by rintro _ ⟨v, _, rfl⟩; exact hf.2.2 v⟩
      refine ⟨u, ?_, rfl⟩
      simp only [cell, BoundedInterval.toSet, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hu_in
      exact ⟨hu_in.1, le_of_lt hu_in.2⟩
    have hstep_eq : stepFn n u = cellVal n k₀ := by
      dsimp only [stepFn]
      rw [Finset.sum_eq_single k₀]
      · simp [hu_in]
      · intro k _ hne
        have hnot : u ∉ (cell n k).toSet := Set.disjoint_left.mp (hcell_disj n k₀ k hne.symm) hu_in
        simp [hnot]
      · intro h; exact absurd hk₀_mem h
    rw [Real.dist_eq, hstep_eq, abs_of_nonpos (sub_nonpos.mpr hcellVal_le)]
    have hlb : f u - ε / 2 ≤ cellVal n k₀ := by
      apply le_csInf
      · exact ⟨f (cell n k₀).a, (cell n k₀).a, ⟨le_rfl, (cell n k₀).hab⟩, rfl⟩
      · rintro _ ⟨v, hv, rfl⟩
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
  -- Restrict each cell to `[-R, R]` so it equals `∑_{x ∈ fin} stepFn n x`!
  let cellR (n : ℕ) (k : ℤ) : BoundedInterval :=
    { a := max (-R) (min R ((cell n k).a))
      b := max (-R) (min R ((cell n k).b))
      hab := max_le_max_left (-R) (min_le_min_left R (cell n k).hab)
      leftClosed := true
      rightClosed := if (cell n k).b ≤ R then false else true }
  -- Even simpler: for any `n ≥ ⌈R⌉ + 1`, `stepFn n` vanishes outside `[-R-1, R+1]` whenever `cell n k` is disjoint from `[-R, R]`,
  -- because `cellVal n k = 0` whenever `cell n k` is outside `[-R, R]`!
  let F : ℕ → S1.Ω → ℝ := fun n ω =>
    ∑ k ∈ Finset.Ico (-(n : ℤ) * (2 ^ n : ℤ)) ((n : ℤ) * (2 ^ n : ℤ)),
      cellVal n k * ((S1.pts_finite ω (cell n k)).toFinset.card : ℝ)
  have hF_meas : ∀ n : ℕ, Measurable (F n) := fun n =>
    Finset.measurable_sum _ fun k _ => (S1.measurable_count (cell n k)).const_mul _
  refine measurable_of_tendsto_metrizable hF_meas (tendsto_pi_nhds.mpr fun ω => ?_)
  -- For `n > R + 1`, every point contributing nonzero `cellVal n k` lies in `[-R-1, R+1]`.
  set R1 : ℝ := R + 1
  have hR1 : 0 < R1 := by linarith
  have hsupp1 : ∀ u, u ∉ Set.Icc (-R1) R1 → f u = 0 := fun u hu =>
    hsupp u (fun h => hu ⟨by linarith [h.1], by linarith [h.2]⟩)
  rw [S1.linearStat_eq_finset_sum f R1 hR1 hsupp1 ω]
  set fin := (S1.pts_finite ω (BoundedInterval.mkIcc (-R1) R1 (by linarith))).toFinset
  have hFeq : ∀ n : ℕ, 1 ≤ n → F n ω = ∑ x ∈ fin, stepFn n x := by
    intro n hn
    dsimp only [F, stepFn]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hval0 : cellVal n k = 0
    · simp [hval0]
    · -- Since `cellVal n k ≠ 0`, `f` is nonzero everywhere on `Icc a b`, so `Icc a b ⊆ [-R, R] ⊆ [-R1, R1]`!
      have hsub : (cell n k).toSet ⊆ Set.Icc (-R1) R1 := by
        intro u hu
        have hcv_pos : 0 < cellVal n k := lt_of_le_of_ne
          (Real.sInf_nonneg (by rintro _ ⟨v, _, rfl⟩; exact hf.2.2 v)) (Ne.symm hval0)
        have hfu_pos : 0 < f u := by
          have hle : cellVal n k ≤ f u := by
            apply csInf_le ⟨0, by rintro _ ⟨v, _, rfl⟩; exact hf.2.2 v⟩
            refine ⟨u, ?_, rfl⟩
            simp only [cell, BoundedInterval.toSet, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hu
            exact ⟨hu.1, le_of_lt hu.2⟩
          linarith
        have hmemR : u ∈ Set.Icc (-R) R := by
          by_contra hnot; exact (ne_of_gt hfu_pos) (hsupp u hnot)
        exact ⟨by linarith [hmemR.1], by linarith [hmemR.2]⟩
      have hset_eq : (S1.pts_finite ω (cell n k)).toFinset = fin.filter (fun x => x ∈ (cell n k).toSet) := by
        ext x
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff, fin,
          BoundedInterval.mkIcc, BoundedInterval.toSet, ↓reduceIte, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hx1, hx2⟩
          have hI := hsub hx2
          exact ⟨⟨hx1, hI.1, hI.2⟩, hx2⟩
        · rintro ⟨⟨hx1, _⟩, hx2⟩
          exact ⟨hx1, hx2⟩
      rw [hset_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have htend : Filter.Tendsto (fun n : ℕ => ∑ x ∈ fin, stepFn n x) Filter.atTop (nhds (∑ x ∈ fin, f x)) :=
    tendsto_finsetSum _ fun x _ => hstep_tendsto x
  refine htend.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (hFeq n hn).symm

/-- `S1.orderedSum k O ω` equals the finite sum over `(S1.pts_finite ω [-R, R]).toFinset`
whenever `O` vanishes outside `[-R, R]^k`. -/
theorem ConcreteSine1.orderedSum_eq_orderedSumIn (S1 : ConcreteSine1)
    (k : ℕ) (O : (Fin k → ℝ) → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hsupp : ∀ x : Fin k → ℝ, (∃ r : Fin k, x r ∉ Set.Icc (-R) R) → O x = 0) (ω : S1.Ω) :
    S1.orderedSum k O ω = S1.orderedSumIn R hR k O ω := by
  classical
  unfold ConcreteSine1.orderedSum ConcreteSine1.orderedSumIn
  set fin := (S1.pts_finite ω (BoundedInterval.mkIcc (-R) R (by linarith))).toFinset
  let lift : {x : ℝ // x ∈ fin} ↪ {x : ℝ // x ∈ S1.pts ω} :=
    ⟨fun x => ⟨x.1, ((S1.pts_finite ω _).mem_toFinset.mp x.2).1⟩,
     fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab)⟩
  let s : Finset (Fin k ↪ {x : ℝ // x ∈ S1.pts ω}) :=
    Finset.univ.map ⟨fun tup : Fin k ↪ {x : ℝ // x ∈ fin} => tup.trans lift,
      fun t₁ t₂ h => by
        ext r
        have := congrArg (fun f : Fin k ↪ {x : ℝ // x ∈ S1.pts ω} => (f r).1) h
        exact this⟩
  rw [tsum_eq_sum (s := s)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun tup _ => rfl
  · intro tup hnot
    apply hsupp (fun r => (tup r).1)
    by_contra hall
    push Not at hall
    apply hnot
    have hmem : ∀ r : Fin k, (tup r).1 ∈ fin := fun r =>
      (S1.pts_finite ω _).mem_toFinset.mpr ⟨(tup r).2, by
        simp [BoundedInterval.mkIcc, BoundedInterval.toSet, (hall r).1, (hall r).2]⟩
    let tup' : Fin k ↪ {x : ℝ // x ∈ fin} :=
      ⟨fun r => ⟨(tup r).1, hmem r⟩,
       fun a b hab => tup.injective (Subtype.ext (by simpa using congrArg Subtype.val hab))⟩
    refine Finset.mem_map.mpr ⟨tup', Finset.mem_univ _, ?_⟩
    ext r; rfl

/-! #### 5. Concrete Finite-Difference Laplace Inversion (`laplace_to_product_moment`) -/

/-- Concrete uniform moment bound for `𝔼[(1 + ∑_j X_j)^p]` under `uniformProductLaw L lam`
(from concrete Lemma 6.1) and under `S1` (from `S1.factorial_bound`). -/
theorem laplace_to_product_moment
    (P31 : Prop31Concrete) (S1 : ConcreteSine1)
    (lam E : ℝ) (hlam0 : 0 < lam) (hlam : lam < P31.lam₀) (hE : E ∈ I3 P31.e₂)
    (hvague : VagueConvViaLaplace (concreteUnifLaplace lam E (P31.rho lam E)) S1.laplace)
    (m : ℕ) (h : Fin m → ℝ → ℝ) (hh : ∀ j : Fin m, IsNonnegCompactCont (h j)) :
    TendstoAtTopReal
      (fun L => if h0 : L = 0 then 0 else
        haveI : NeZero L := ⟨h0⟩
        ∫ V, (∏ j : Fin m, ∑ i : Torus3 L, h j (unfoldedEigenvalues L E (P31.rho lam E) V i))
          ∂(uniformProductLaw L lam))
      (∫ ω, (∏ j : Fin m, S1.linearStat (h j) ω) ∂S1.prob) := by
  classical
  rcases P31.rho_bounds lam hlam0 hlam with ⟨c_lo, _, hc_lo, _, hrb⟩
  have hrho_pos : 0 < P31.rho lam E := lt_of_lt_of_le hc_lo (hrb E hE).1
  set rhoE : ℝ := P31.rho lam E
  -- Find common support `[-R, R]` and common uniform bound `M ≥ 0` for all `h j`:
  have hex_RM : ∀ j : Fin m, ∃ R M : ℝ, 0 < R ∧ 0 ≤ M ∧
      (∀ u, u ∉ Set.Icc (-R) R → h j u = 0) ∧ (∀ u, h j u ≤ M) := fun j => by
    have hbdd : Bornology.IsBounded (tsupport (h j)) := (hh j).2.1.isBounded
    rcases hbdd.subset_closedBall (0 : ℝ) with ⟨R₀, hR₀⟩
    set Rj := max R₀ 1
    have hRj : 0 < Rj := by positivity
    have hsupp : ∀ u, u ∉ Set.Icc (-Rj) Rj → h j u = 0 := fun u hu => by
      by_contra hne
      have hball := hR₀ (subset_tsupport (h j) (Function.mem_support.mpr hne))
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
      exact hu (abs_le.mp (le_trans hball (le_max_left _ _)))
    obtain ⟨u₀, _, hu₀⟩ := (isCompact_Icc (a := -Rj) (b := Rj)).exists_isMaxOn
      ⟨0, by linarith [hRj], by linarith [hRj]⟩ (hh j).1.continuousOn
    refine ⟨Rj, h j u₀, hRj, (hh j).2.2 u₀, hsupp, fun u => ?_⟩
    by_cases hu : u ∈ Set.Icc (-Rj) Rj
    · exact hu₀ hu
    · rw [hsupp u hu]; exact (hh j).2.2 u₀
  choose Rj Mj hRj_pos hMj_nn hRj_supp hMj_bound using hex_RM
  set R : ℝ := 1 + ∑ j : Fin m, Rj j
  set M : ℝ := 1 + ∑ j : Fin m, Mj j
  have hR_pos : 0 < R := by
    have : 0 ≤ ∑ j : Fin m, Rj j := Finset.sum_nonneg fun j _ => (hRj_pos j).le
    linarith
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ j : Fin m, Mj j := Finset.sum_nonneg fun j _ => hMj_nn j
    linarith
  have hsupp_all : ∀ j u, u ∉ Set.Icc (-R) R → h j u = 0 := fun j u hu => by
    apply hRj_supp j u
    intro hmem
    have hle : Rj j ≤ R := by
      have := Finset.single_le_sum (f := Rj) (fun i _ => (hRj_pos i).le) (Finset.mem_univ j)
      linarith
    exact hu ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hbound_all : ∀ j u, h j u ≤ M := fun j u => by
    have hle : Mj j ≤ M := by
      have := Finset.single_le_sum (f := Mj) (fun i _ => hMj_nn i) (Finset.mem_univ j)
      linarith
    exact le_trans (hMj_bound j u) hle
  set J_box : BoundedInterval := BoundedInterval.mkIcc (-R) R (by linarith)
  have hJbox_len : J_box.length = 2 * R := by simp [J_box, BoundedInterval.mkIcc, BoundedInterval.length]; ring
  -- Uniform `(m + 1)`-st moment bound constant `B_mom` for BOTH `uniformProductLaw L lam` (large `L`) and `S1`:
  set A_c : ℝ := 1 + (m : ℝ) * M
  have hAc_pos : 0 < A_c := by positivity
  set C_u : ℝ := 4 / (lam * rhoE)
  set C_max : ℝ := max C_u S1.C_S1
  have hCmax_pos : 0 < C_max := lt_of_lt_of_le (by positivity : 0 < C_u) (le_max_left _ _)
  set B_mom : ℝ :=
    (2 * A_c) ^ (m + 1) * (1 + ((2 * (m + 1) : ℝ)) ^ (m + 1) + (2 : ℝ) ^ (m + 1) * (C_max * J_box.length) ^ (m + 1))
  have hBmom_pos : 0 < B_mom := by
    have hJlen_nn : 0 ≤ J_box.length := sub_nonneg.mpr J_box.hab
    positivity
  -- Helper: `(1 + m * M * n)^(m+1) ≤ (2 * A_c)^(m+1) * (1 + n^(m+1))`!
  have hpoly_bound : ∀ n : ℕ, (1 + (m : ℝ) * M * (n : ℝ)) ^ (m + 1) ≤
      (2 * A_c) ^ (m + 1) * (1 + ((2 * (m + 1) : ℝ)) ^ (m + 1) + (2 : ℝ) ^ (m + 1) * (fallingFactorial n (m + 1) : ℝ)) := by
    intro n
    have h1 : 1 + (m : ℝ) * M * (n : ℝ) ≤ A_c * (1 + (n : ℝ)) := by
      simp only [A_c]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : (1 + (n : ℝ)) ^ (m + 1) ≤ (2 : ℝ) ^ (m + 1) * (1 + (n : ℝ) ^ (m + 1)) := by
      have hmax : 1 + (n : ℝ) ≤ 2 * max 1 (n : ℝ) := by
        have h1' : (1 : ℝ) ≤ max 1 (n : ℝ) := le_max_left _ _
        have h2' : (n : ℝ) ≤ max 1 (n : ℝ) := le_max_right _ _
        linarith
      calc (1 + (n : ℝ)) ^ (m + 1) ≤ (2 * max 1 (n : ℝ)) ^ (m + 1) := by gcongr
        _ = (2 : ℝ) ^ (m + 1) * (max 1 (n : ℝ)) ^ (m + 1) := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ (m + 1) * (1 + (n : ℝ) ^ (m + 1)) := by
            gcongr
            rcases le_total (1 : ℝ) (n : ℝ) with h1n | hn1
            · rw [max_eq_right h1n]; linarith
            · rw [max_eq_left hn1, one_pow]; linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) (m + 1)]
    have h3 := pow_le_fallingFactorial n (m + 1)
    calc (1 + (m : ℝ) * M * (n : ℝ)) ^ (m + 1)
        ≤ (A_c * (1 + (n : ℝ))) ^ (m + 1) := by gcongr
      _ = A_c ^ (m + 1) * (1 + (n : ℝ)) ^ (m + 1) := mul_pow _ _ _
      _ ≤ A_c ^ (m + 1) * ((2 : ℝ) ^ (m + 1) * (1 + (n : ℝ) ^ (m + 1))) := by gcongr
      _ = (2 * A_c) ^ (m + 1) * (1 + (n : ℝ) ^ (m + 1)) := by rw [mul_pow]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          push_cast at h3 ⊢
          linarith [h3]
  -- Pointwise domination of `1 + ∑_j X_j` by `1 + m * M * count(J_box)` for both `uniformProductLaw` and `S1`!
  have hS1_dom : ∀ ω : S1.Ω, 1 + (∑ j : Fin m, S1.linearStat (h j) ω) ≤
      1 + (m : ℝ) * M * (S1.count ω J_box : ℝ) := by
    intro ω
    have hsum : (∑ j : Fin m, S1.linearStat (h j) ω) ≤ (m : ℝ) * M * (S1.count ω J_box : ℝ) := by
      have hterm : ∀ j : Fin m, S1.linearStat (h j) ω ≤ M * (S1.count ω J_box : ℝ) := fun j => by
        rw [S1.linearStat_eq_finset_sum (h j) R hR_pos (hsupp_all j) ω]
        calc ∑ x ∈ (S1.pts_finite ω J_box).toFinset, h j x
            ≤ ∑ _x ∈ (S1.pts_finite ω J_box).toFinset, M := Finset.sum_le_sum fun x _ => hbound_all j x
          _ = M * (S1.count ω J_box : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
      calc ∑ j : Fin m, S1.linearStat (h j) ω
          ≤ ∑ _j : Fin m, M * (S1.count ω J_box : ℝ) := Finset.sum_le_sum fun j _ => hterm j
        _ = (m : ℝ) * M * (S1.count ω J_box : ℝ) := by simp [mul_assoc]
    linarith
  have hS1_lin_nn : ∀ j ω, 0 ≤ S1.linearStat (h j) ω := fun j ω => by
    rw [S1.linearStat_eq_finset_sum (h j) R hR_pos (hsupp_all j) ω]
    exact Finset.sum_nonneg fun x _ => (hh j).2.2 x
  -- Integrability of `∏ j, S1.linearStat (h j) ω` and `(1 + ∑)^ (m+1)` under `S1.prob`:
  have hS1_fact_int : Integrable (fun ω => (fallingFactorial (S1.count ω J_box) (m + 1) : ℝ)) S1.prob :=
    (S1.factorial_bound J_box (m + 1) (by omega)).1
  have hS1_fact_le : (∫ ω, (fallingFactorial (S1.count ω J_box) (m + 1) : ℝ) ∂S1.prob) ≤
      (S1.C_S1 * J_box.length) ^ (m + 1) :=
    (S1.factorial_bound J_box (m + 1) (by omega)).2
  have hS1_maj_int : Integrable (fun ω =>
      (2 * A_c) ^ (m + 1) * (1 + ((2 * (m + 1) : ℝ)) ^ (m + 1) +
        (2 : ℝ) ^ (m + 1) * (fallingFactorial (S1.count ω J_box) (m + 1) : ℝ))) S1.prob :=
    ((integrable_const _).add (hS1_fact_int.const_mul _)).const_mul _
  have hS1_maj_le : (∫ ω, (2 * A_c) ^ (m + 1) * (1 + ((2 * (m + 1) : ℝ)) ^ (m + 1) +
        (2 : ℝ) ^ (m + 1) * (fallingFactorial (S1.count ω J_box) (m + 1) : ℝ)) ∂S1.prob) ≤ B_mom := by
    rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_add (integrable_const _) (hS1_fact_int.const_mul _),
        MeasureTheory.integral_const, MeasureTheory.measureReal_def, MeasureTheory.measure_univ,
        ENNReal.toReal_one, one_smul, MeasureTheory.integral_const_mul]
    have hC_le : S1.C_S1 ≤ C_max := le_max_right _ _
    have hJlen_nn : 0 ≤ J_box.length := sub_nonneg.mpr J_box.hab
    have hpow_le : (S1.C_S1 * J_box.length) ^ (m + 1) ≤ (C_max * J_box.length) ^ (m + 1) :=
      pow_le_pow_left₀ (mul_nonneg S1.hC_S1_pos.le hJlen_nn) (mul_le_mul_of_nonneg_right hC_le hJlen_nn) _
    have hbound1 : (∫ ω, (fallingFactorial (S1.count ω J_box) (m + 1) : ℝ) ∂S1.prob) ≤
        (C_max * J_box.length) ^ (m + 1) := le_trans hS1_fact_le hpow_le
    dsimp only [B_mom]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hmul : (2 : ℝ) ^ (m + 1) * (∫ ω, (fallingFactorial (S1.count ω J_box) (m + 1) : ℝ) ∂S1.prob) ≤
        (2 : ℝ) ^ (m + 1) * (C_max * J_box.length) ^ (m + 1) :=
      mul_le_mul_of_nonneg_left hbound1 (by positivity)
    linarith
  have hS1_prod_meas : Measurable (fun ω => ∏ j : Fin m, S1.linearStat (h j) ω) :=
    Finset.measurable_prod _ fun j _ => S1.measurable_linearStat (h j) (hh j)
  have hS1_prod_int : Integrable (fun ω => ∏ j : Fin m, S1.linearStat (h j) ω) S1.prob := by
    refine hS1_maj_int.mono' hS1_prod_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ => hS1_lin_nn j ω)]
    have hS : ∀ j : Fin m, S1.linearStat (h j) ω ≤ 1 + ∑ i : Fin m, S1.linearStat (h i) ω := fun j => by
      have := Finset.single_le_sum (f := fun i => S1.linearStat (h i) ω)
        (fun i _ => hS1_lin_nn i ω) (Finset.mem_univ j)
      linarith
    have hge1 : 1 ≤ 1 + ∑ i : Fin m, S1.linearStat (h i) ω := by
      have := Finset.sum_nonneg (s := Finset.univ) fun i _ => hS1_lin_nn i ω
      linarith
    have h1 : (∏ j : Fin m, S1.linearStat (h j) ω) ≤ (1 + ∑ i : Fin m, S1.linearStat (h i) ω) ^ m := by
      calc _ ≤ ∏ _j : Fin m, (1 + ∑ i : Fin m, S1.linearStat (h i) ω) :=
            finset_prod_le_prod (fun j _ => hS1_lin_nn j ω) (fun j _ => hS j)
        _ = _ := by simp
    have h2 : (1 + ∑ i : Fin m, S1.linearStat (h i) ω) ^ m ≤
        (1 + ∑ i : Fin m, S1.linearStat (h i) ω) ^ (m + 1) :=
      pow_le_pow_right₀ hge1 (Nat.le_succ m)
    have h3 : (1 + ∑ i : Fin m, S1.linearStat (h i) ω) ^ (m + 1) ≤
        (1 + (m : ℝ) * M * (S1.count ω J_box : ℝ)) ^ (m + 1) :=
      pow_le_pow_left₀ (by linarith) (hS1_dom ω) (m + 1)
    exact le_trans (le_trans h1 h2) (le_trans h3 (hpoly_bound _))
  -- Now prove convergence for any `ε > 0`!
  intro ε hε
  set δ : ℝ := min 1 (ε / (3 * B_mom))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_err : (δ / 2) * B_mom < ε / 3 := by
    have h1 : δ ≤ ε / (3 * B_mom) := min_le_right _ _
    have h2 : δ * B_mom ≤ ε / 3 := by
      calc δ * B_mom ≤ (ε / (3 * B_mom)) * B_mom := mul_le_mul_of_nonneg_right h1 hBmom_pos.le
        _ = ε / 3 := by field_simp [ne_of_gt hBmom_pos]
    linarith
  -- Error between `𝔼_S1[∏ X_j]` and `𝔼_S1[∏ ((1 - exp(-δ X_j))/δ)]` is `≤ (δ/2) * B_mom`:
  have hS1_diff :
      |(∫ ω, (∏ j : Fin m, S1.linearStat (h j) ω) ∂S1.prob) -
       δ⁻¹ ^ m * ∑ A : Finset (Fin m), (-1 : ℝ) ^ A.card *
         S1.laplace (fun u => δ * ∑ j ∈ A, h j u)| ≤ (δ / 2) * B_mom := by
    have hexp_eq : δ⁻¹ ^ m * ∑ A : Finset (Fin m), (-1 : ℝ) ^ A.card *
          S1.laplace (fun u => δ * ∑ j ∈ A, h j u) =
        ∫ ω, (∏ j : Fin m, ((1 - Real.exp (-(δ * S1.linearStat (h j) ω))) / δ)) ∂S1.prob := by
      have hterm_eq : ∀ A : Finset (Fin m),
          S1.laplace (fun u => δ * ∑ j ∈ A, h j u) =
          ∫ ω, Real.exp (-(δ * ∑ j ∈ A, S1.linearStat (h j) ω)) ∂S1.prob := by
        intro A
        unfold ConcreteSine1.laplace
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        dsimp only
        congr 2
        have hsuppA : ∀ u, u ∉ Set.Icc (-R) R → δ * ∑ j ∈ A, h j u = 0 := fun u hu => by
          rw [Finset.sum_eq_zero fun j _ => hsupp_all j u hu, mul_zero]
        rw [S1.linearStat_eq_finset_sum _ R hR_pos hsuppA ω]
        simp_rw [S1.linearStat_eq_finset_sum _ R hR_pos (hsupp_all _) ω]
        rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [hterm_eq, prod_one_sub_exp_div m δ]
      rw [MeasureTheory.integral_const_mul]
      congr 1
      rw [MeasureTheory.integral_finset_sum]
      · refine Finset.sum_congr rfl fun A _ => (MeasureTheory.integral_const_mul _ _).symm
      · intro A _
        have hmeasA : Measurable (fun ω => Real.exp (-(δ * ∑ j ∈ A, S1.linearStat (h j) ω))) :=
          Real.continuous_exp.measurable.comp
            (((Finset.measurable_sum A fun j _ => S1.measurable_linearStat (h j) (hh j)).const_mul δ).neg)
        refine Integrable.of_bound (hmeasA.const_mul _).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hδ_pos.le
          (Finset.sum_nonneg fun j _ => hS1_lin_nn j ω)))
    rw [hexp_eq]
    have hInt_fd : Integrable (fun ω => ∏ j : Fin m, ((1 - Real.exp (-(δ * S1.linearStat (h j) ω))) / δ)) S1.prob := by
      have hmeas_fd : Measurable (fun ω => ∏ j : Fin m, ((1 - Real.exp (-(δ * S1.linearStat (h j) ω))) / δ)) :=
        Finset.measurable_prod _ fun j _ =>
          (measurable_const.sub (Real.continuous_exp.measurable.comp
            (((S1.measurable_linearStat (h j) (hh j)).const_mul δ).neg))).div_const δ
      refine Integrable.of_bound hmeas_fd.aestronglyMeasurable (δ⁻¹ ^ m) (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, Finset.abs_prod]
      calc ∏ j : Fin m, |(1 - Real.exp (-(δ * S1.linearStat (h j) ω))) / δ|
          ≤ ∏ _j : Fin m, δ⁻¹ := by
            refine finset_prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => ?_
            have hle1 : Real.exp (-(δ * S1.linearStat (h j) ω)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hδ_pos.le (hS1_lin_nn j ω)))
            have hpos : 0 < Real.exp (-(δ * S1.linearStat (h j) ω)) := Real.exp_pos _
            rw [abs_of_nonneg (div_nonneg (by linarith) hδ_pos.le), div_eq_mul_inv]
            nlinarith [inv_pos.mpr hδ_pos]
        _ = δ⁻¹ ^ m := by simp
    rw [← MeasureTheory.integral_sub hS1_prod_int hInt_fd]
    calc |∫ ω, ((∏ j : Fin m, S1.linearStat (h j) ω) -
            ∏ j : Fin m, ((1 - Real.exp (-(δ * S1.linearStat (h j) ω))) / δ)) ∂S1.prob|
        ≤ ∫ ω, |(∏ j : Fin m, S1.linearStat (h j) ω) -
            ∏ j : Fin m, ((1 - Real.exp (-(δ * S1.linearStat (h j) ω))) / δ)| ∂S1.prob := by
          simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
            (fun ω => (∏ j : Fin m, S1.linearStat (h j) ω) -
              ∏ j : Fin m, ((1 - Real.exp (-(δ * S1.linearStat (h j) ω))) / δ))
      _ ≤ ∫ ω, (δ / 2) * ((2 * A_c) ^ (m + 1) * (1 + ((2 * (m + 1) : ℝ)) ^ (m + 1) +
            (2 : ℝ) ^ (m + 1) * (fallingFactorial (S1.count ω J_box) (m + 1) : ℝ))) ∂S1.prob := by
          refine MeasureTheory.integral_mono (hS1_prod_int.sub hInt_fd).abs (hS1_maj_int.const_mul _) fun ω => ?_
          have h1 := abs_prod_sub_prod_exp_div_le m δ hδ_pos (fun j => S1.linearStat (h j) ω) (fun j => hS1_lin_nn j ω)
          have h2 : (1 + ∑ j : Fin m, S1.linearStat (h j) ω) ^ (m + 1) ≤
              (1 + (m : ℝ) * M * (S1.count ω J_box : ℝ)) ^ (m + 1) :=
            pow_le_pow_left₀ (add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => hS1_lin_nn j ω)) (hS1_dom ω) (m + 1)
          exact le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 (hpoly_bound _)) (by positivity))
      _ = (δ / 2) * ∫ ω, ((2 * A_c) ^ (m + 1) * (1 + ((2 * (m + 1) : ℝ)) ^ (m + 1) +
            (2 : ℝ) ^ (m + 1) * (fallingFactorial (S1.count ω J_box) (m + 1) : ℝ))) ∂S1.prob :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ (δ / 2) * B_mom := mul_le_mul_of_nonneg_left hS1_maj_le (by positivity)
  -- For each `A : Finset (Fin m)`, `f_A(u) = δ * ∑ j ∈ A, h j u` is in `C_c^+(ℝ)`, so `hvague` applies!
  have hfA_cc : ∀ A : Finset (Fin m), IsNonnegCompactCont (fun u : ℝ => δ * ∑ j ∈ A, h j u) := by
    intro A
    refine ⟨continuous_const.mul (continuous_finsetSum A fun j _ => (hh j).1), ?_,
      fun u => mul_nonneg hδ_pos.le (Finset.sum_nonneg fun j _ => (hh j).2.2 u)⟩
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun u hu => ?_
    by_contra hnot
    exact hu (by dsimp only; rw [Finset.sum_eq_zero fun j _ => hsupp_all j u hnot, mul_zero])
  set err_lap : ℝ := ε / (3 * (2 ^ m : ℝ) * δ⁻¹ ^ m + 1)
  have herr_pos : 0 < err_lap := by positivity
  have hex_LA : ∀ A : Finset (Fin m), ∃ L_A : ℕ, ∀ L : ℕ, L_A ≤ L →
      |concreteUnifLaplace lam E rhoE L (fun u => δ * ∑ j ∈ A, h j u) -
        S1.laplace (fun u => δ * ∑ j ∈ A, h j u)| < err_lap := fun A =>
    hvague _ (hfA_cc A) err_lap herr_pos
  choose L_A hL_A using hex_LA
  -- Also ensure `HasValidComparisonScale L lam` holds for large `L`:
  have hScale710 : TendstoAtTopReal (fun L => ((torusSites L : ℝ)) ^ (-(7 : ℝ) / 10)) 0 := by
    have h0 := Proofs.sec_1_1_replacement_scale_tendsto_zero (-(13 : ℝ) / 120) (by norm_num)
    have hexp : 6 * (-(13 : ℝ) / 120) - (1 : ℝ) / 20 = -(7 : ℝ) / 10 := by norm_num
    intro δ' hδ'
    rcases h0 δ' hδ' with ⟨L₀, hL₀⟩
    exact ⟨L₀, fun L hL => by rw [← hexp]; exact hL₀ L hL⟩
  have hScale210 : TendstoAtTopReal (fun L => ((torusSites L : ℝ)) ^ (-(2 : ℝ) / 10)) 0 := by
    have h0 := Proofs.sec_1_1_replacement_scale_tendsto_zero (-(1 : ℝ) / 40) (by norm_num)
    have hexp : 6 * (-(1 : ℝ) / 40) - (1 : ℝ) / 20 = -(2 : ℝ) / 10 := by norm_num
    intro δ' hδ'
    rcases h0 δ' hδ' with ⟨L₀, hL₀⟩
    exact ⟨L₀, fun L hL => by rw [← hexp]; exact hL₀ L hL⟩
  rcases hScale710 (lam ^ 2 / 3) (by positivity) with ⟨L₄a, hL₄a⟩
  rcases hScale210 (1 / 2) (by norm_num) with ⟨L₄b, hL₄b⟩
  set L_sup : ℕ := Finset.univ.sup L_A
  refine ⟨max 1 (max L_sup (max L₄a L₄b)), fun L hL => ?_⟩
  have hL_ge1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hL_ne : L ≠ 0 := by omega
  have : NeZero L := ⟨hL_ne⟩
  have hL_sup : L_sup ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_4a : L₄a ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  have hL_4b : L₄b ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  have hNpos : (0 : ℝ) < (torusSites L : ℝ) := by
    have : 0 < torusSites L := by simp only [torusSites]; positivity
    exact_mod_cast this
  have hscale : HasValidComparisonScale L lam := by
    refine ⟨hL_ge1, ?_, ?_⟩
    · have h4a := hL₄a L hL_4a
      rw [sub_zero, abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at h4a
      exact le_of_lt h4a
    · have h4b := hL₄b L hL_4b
      rw [sub_zero, abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at h4b
      have hmul : ((torusSites L : ℝ)) ^ (-(9 : ℝ) / 10) =
          ((torusSites L : ℝ)) ^ (-(7 : ℝ) / 10) * ((torusSites L : ℝ)) ^ (-(2 : ℝ) / 10) := by
        rw [← Real.rpow_add hNpos]; congr 1; norm_num
      rw [hmul]
      nlinarith [Real.rpow_nonneg hNpos.le (-(7 : ℝ) / 10)]
  set J_cut := residualIndexSeq lam L
  have hJ_cut : IsResidualScale (torusSites L) lam J_cut := isResidualScale_residualIndexSeq hlam0 L hscale
  set μ := uniformProductLaw L lam
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformProductLaw L lam hlam0
  have hunif_eq : μ = comparisonProductLaw L (.mixed ∅) lam J_cut := by
    unfold μ uniformProductLaw comparisonProductLaw; congr 1
  -- Error between `𝔼_μ[∏ X_j]` and `𝔼_μ[∏ ((1 - exp(-δ X_j))/δ)]` is `≤ (δ/2) * B_mom`:
  let XL : Fin m → (Torus3 L → ℝ) → ℝ := fun j V =>
    ∑ i : Torus3 L, h j (unfoldedEigenvalues L E rhoE V i)
  have hXL_nn : ∀ j V, 0 ≤ XL j V := fun j V => Finset.sum_nonneg fun i _ => (hh j).2.2 _
  have hXL_meas : ∀ j, Measurable (XL j) := fun j =>
    measurable_sum_unfolded_cont L E rhoE hrho_pos (h j) (hh j).1 (hh j).2.2
  have hXL_dom : ∀ V, 1 + ∑ j : Fin m, XL j V ≤
      1 + (m : ℝ) * M * (unfoldedMinorCount L Finset.univ E rhoE J_box V : ℝ) := by
    intro V
    have hterm : ∀ j : Fin m, XL j V ≤ M * (unfoldedMinorCount L Finset.univ E rhoE J_box V : ℝ) := fun j => by
      dsimp only [XL]
      have hle_sum : (∑ i : Torus3 L, h j (unfoldedEigenvalues L E rhoE V i)) ≤
          ∑ i : Torus3 L, if unfoldedEigenvalues L E rhoE V i ∈ J_box.toSet then M else 0 := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : unfoldedEigenvalues L E rhoE V i ∈ J_box.toSet
        · simp [hi, hbound_all j]
        · have hnotIcc : unfoldedEigenvalues L E rhoE V i ∉ Set.Icc (-R) R := by
            intro hm; exact hi (by simpa [J_box, BoundedInterval.mkIcc, BoundedInterval.toSet] using hm)
          simp [hi, hsupp_all j _ hnotIcc]
      calc _ ≤ ∑ i : Torus3 L, if unfoldedEigenvalues L E rhoE V i ∈ J_box.toSet then M else 0 := hle_sum
        _ = M * ((Finset.univ.filter fun i : Torus3 L => unfoldedEigenvalues L E rhoE V i ∈ J_box.toSet).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ = M * (unfoldedMinorCount L Finset.univ E rhoE J_box V : ℝ) := by
            congr 1; exact_mod_cast card_unfoldedEigenvalues_eq_unfoldedMinorCount L V E rhoE J_box
    have hsum : (∑ j : Fin m, XL j V) ≤ (m : ℝ) * M * (unfoldedMinorCount L Finset.univ E rhoE J_box V : ℝ) := by
      calc _ ≤ ∑ _j : Fin m, M * (unfoldedMinorCount L Finset.univ E rhoE J_box V : ℝ) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = _ := by simp [mul_assoc]
    linarith
  have hUnif_fact_int : Integrable (fun V => (fallingFactorial (unfoldedMinorCount L Finset.univ E rhoE J_box V) (m + 1) : ℝ)) μ := by
    rw [hunif_eq]
    exact integrable_fallingFactorial_unfoldedMinorCount L (.mixed ∅) Finset.univ lam E rhoE J_cut hlam0 hrho_pos J_box (m + 1)
  have hUnif_fact_le : (∫ V, (fallingFactorial (unfoldedMinorCount L Finset.univ E rhoE J_box V) (m + 1) : ℝ) ∂μ) ≤
      (C_u * J_box.length) ^ (m + 1) := by
    rw [hunif_eq]
    exact (concrete_lem_6_1_factorial_counts L (.mixed ∅) lam E rhoE J_cut hlam0 hscale hJ_cut trivial
      hrho_pos J_box (m + 1) Finset.univ).2
  have hUnif_maj_int : Integrable (fun V =>
      (2 * A_c) ^ (m + 1) * (1 + ((2 * (m + 1) : ℝ)) ^ (m + 1) +
        (2 : ℝ) ^ (m + 1) * (fallingFactorial (unfoldedMinorCount L Finset.univ E rhoE J_box V) (m + 1) : ℝ))) μ :=
    ((integrable_const _).add (hUnif_fact_int.const_mul _)).const_mul _
  have hUnif_maj_le : (∫ V, (2 * A_c) ^ (m + 1) * (1 + ((2 * (m + 1) : ℝ)) ^ (m + 1) +
        (2 : ℝ) ^ (m + 1) * (fallingFactorial (unfoldedMinorCount L Finset.univ E rhoE J_box V) (m + 1) : ℝ)) ∂μ) ≤ B_mom := by
    rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_add (integrable_const _) (hUnif_fact_int.const_mul _),
        MeasureTheory.integral_const, MeasureTheory.measureReal_def, MeasureTheory.measure_univ,
        ENNReal.toReal_one, one_smul, MeasureTheory.integral_const_mul]
    have hC_le : C_u ≤ C_max := le_max_left _ _
    have hJlen_nn : 0 ≤ J_box.length := sub_nonneg.mpr J_box.hab
    have hpow_le : (C_u * J_box.length) ^ (m + 1) ≤ (C_max * J_box.length) ^ (m + 1) := by gcongr
    have hbound1 := le_trans hUnif_fact_le hpow_le
    dsimp only [B_mom]
    gcongr
  have hUnif_prod_int : Integrable (fun V => ∏ j : Fin m, XL j V) μ := by
    refine Integrable.of_bound (Finset.measurable_prod _ fun j _ => hXL_meas j).aestronglyMeasurable
      ((M * (torusSites L : ℝ)) ^ m) (Filter.Eventually.of_forall fun V => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ => hXL_nn j V)]
    calc ∏ j : Fin m, XL j V ≤ ∏ _j : Fin m, (M * (torusSites L : ℝ)) := by
          refine finset_prod_le_prod (fun j _ => hXL_nn j V) fun j _ => ?_
          calc XL j V ≤ ∑ _i : Torus3 L, M := Finset.sum_le_sum fun i _ => hbound_all j _
            _ = M * (torusSites L : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, Proofs.sec_1_torus3_card L, nsmul_eq_mul, mul_comm]
      _ = _ := by simp
  have hUnif_diff :
      |(∫ V, (∏ j : Fin m, XL j V) ∂μ) -
       δ⁻¹ ^ m * ∑ A : Finset (Fin m), (-1 : ℝ) ^ A.card *
         concreteLaplace L μ E rhoE (fun u => δ * ∑ j ∈ A, h j u)| ≤ (δ / 2) * B_mom := by
    have hexp_eq : δ⁻¹ ^ m * ∑ A : Finset (Fin m), (-1 : ℝ) ^ A.card *
          concreteLaplace L μ E rhoE (fun u => δ * ∑ j ∈ A, h j u) =
        ∫ V, (∏ j : Fin m, ((1 - Real.exp (-(δ * XL j V))) / δ)) ∂μ := by
      have hterm_eq : ∀ A : Finset (Fin m),
          concreteLaplace L μ E rhoE (fun u => δ * ∑ j ∈ A, h j u) =
          ∫ V, Real.exp (-(δ * ∑ j ∈ A, XL j V)) ∂μ := by
        intro A
        unfold concreteLaplace
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
        congr 2
        dsimp only [XL]
        rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [hterm_eq, prod_one_sub_exp_div m δ]
      rw [MeasureTheory.integral_const_mul]
      congr 1
      rw [MeasureTheory.integral_finset_sum]
      · refine Finset.sum_congr rfl fun A _ => (MeasureTheory.integral_const_mul _ _).symm
      · intro A _
        have hmeasA : Measurable (fun V => Real.exp (-(δ * ∑ j ∈ A, XL j V))) :=
          Real.continuous_exp.measurable.comp
            (((Finset.measurable_sum A fun j _ => hXL_meas j).const_mul δ).neg)
        refine Integrable.of_bound (hmeasA.const_mul _).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun V => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hδ_pos.le
          (Finset.sum_nonneg fun j _ => hXL_nn j V)))
    rw [hexp_eq]
    have hInt_fd : Integrable (fun V => ∏ j : Fin m, ((1 - Real.exp (-(δ * XL j V))) / δ)) μ := by
      have hmeas_fd : Measurable (fun V => ∏ j : Fin m, ((1 - Real.exp (-(δ * XL j V))) / δ)) :=
        Finset.measurable_prod _ fun j _ =>
          (measurable_const.sub (Real.continuous_exp.measurable.comp
            (((hXL_meas j).const_mul δ).neg))).div_const δ
      refine Integrable.of_bound hmeas_fd.aestronglyMeasurable (δ⁻¹ ^ m) (Filter.Eventually.of_forall fun V => ?_)
      rw [Real.norm_eq_abs, Finset.abs_prod]
      calc ∏ j : Fin m, |(1 - Real.exp (-(δ * XL j V))) / δ|
          ≤ ∏ _j : Fin m, δ⁻¹ := by
            refine finset_prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => ?_
            have hle1 : Real.exp (-(δ * XL j V)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hδ_pos.le (hXL_nn j V)))
            have hpos : 0 < Real.exp (-(δ * XL j V)) := Real.exp_pos _
            rw [abs_of_nonneg (div_nonneg (by linarith) hδ_pos.le), div_eq_mul_inv]
            nlinarith [inv_pos.mpr hδ_pos]
        _ = δ⁻¹ ^ m := by simp
    rw [← MeasureTheory.integral_sub hUnif_prod_int hInt_fd]
    calc |∫ V, ((∏ j : Fin m, XL j V) - ∏ j : Fin m, ((1 - Real.exp (-(δ * XL j V))) / δ)) ∂μ|
        ≤ ∫ V, |(∏ j : Fin m, XL j V) - ∏ j : Fin m, ((1 - Real.exp (-(δ * XL j V))) / δ)| ∂μ := by
          simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
            (fun V => (∏ j : Fin m, XL j V) - ∏ j : Fin m, ((1 - Real.exp (-(δ * XL j V))) / δ))
      _ ≤ ∫ V, (δ / 2) * ((2 * A_c) ^ (m + 1) * (1 + ((2 * (m + 1) : ℝ)) ^ (m + 1) +
            (2 : ℝ) ^ (m + 1) * (fallingFactorial (unfoldedMinorCount L Finset.univ E rhoE J_box V) (m + 1) : ℝ))) ∂μ := by
          refine MeasureTheory.integral_mono (hUnif_prod_int.sub hInt_fd).abs (hUnif_maj_int.const_mul _) fun V => ?_
          have h1 := abs_prod_sub_prod_exp_div_le m δ hδ_pos (fun j => XL j V) (fun j => hXL_nn j V)
          have h2 : (1 + ∑ j : Fin m, XL j V) ^ (m + 1) ≤
              (1 + (m : ℝ) * M * (unfoldedMinorCount L Finset.univ E rhoE J_box V : ℝ)) ^ (m + 1) :=
            pow_le_pow_left₀ (add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => hXL_nn j V)) (hXL_dom V) (m + 1)
          exact le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 (hpoly_bound _)) (by positivity))
      _ = (δ / 2) * ∫ V, ((2 * A_c) ^ (m + 1) * (1 + ((2 * (m + 1) : ℝ)) ^ (m + 1) +
            (2 : ℝ) ^ (m + 1) * (fallingFactorial (unfoldedMinorCount L Finset.univ E rhoE J_box V) (m + 1) : ℝ))) ∂μ :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ (δ / 2) * B_mom := mul_le_mul_of_nonneg_left hUnif_maj_le (by positivity)
  -- Compare the `2^m` Laplace terms!
  have hlap_diff :
      |δ⁻¹ ^ m * ∑ A : Finset (Fin m), (-1 : ℝ) ^ A.card *
          concreteLaplace L μ E rhoE (fun u => δ * ∑ j ∈ A, h j u) -
       δ⁻¹ ^ m * ∑ A : Finset (Fin m), (-1 : ℝ) ^ A.card *
          S1.laplace (fun u => δ * ∑ j ∈ A, h j u)| < ε / 3 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity)]
    have hsum_le : |∑ A : Finset (Fin m), ((-1 : ℝ) ^ A.card *
          concreteLaplace L μ E rhoE (fun u => δ * ∑ j ∈ A, h j u) -
        (-1 : ℝ) ^ A.card * S1.laplace (fun u => δ * ∑ j ∈ A, h j u))| ≤
        (2 ^ m : ℝ) * err_lap := by
      calc _ ≤ ∑ A : Finset (Fin m), |(-1 : ℝ) ^ A.card *
              concreteLaplace L μ E rhoE (fun u => δ * ∑ j ∈ A, h j u) -
            (-1 : ℝ) ^ A.card * S1.laplace (fun u => δ * ∑ j ∈ A, h j u)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _A : Finset (Fin m), err_lap := by
            refine Finset.sum_le_sum fun A _ => ?_
            rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            have hA := hL_A A L (le_trans (Finset.le_sup (f := L_A) (Finset.mem_univ A)) hL_sup)
            simp only [concreteUnifLaplace, hL_ne, ↓reduceDIte] at hA
            exact le_of_lt hA
        _ = (2 ^ m : ℝ) * err_lap := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
            norm_cast
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ δ⁻¹ ^ m)
    have hlt : δ⁻¹ ^ m * ((2 ^ m : ℝ) * err_lap) < ε / 3 := by
      simp only [err_lap]
      have hden : 0 < 3 * (2 ^ m : ℝ) * δ⁻¹ ^ m + 1 := by positivity
      rw [show δ⁻¹ ^ m * ((2 ^ m : ℝ) * (ε / (3 * (2 ^ m : ℝ) * δ⁻¹ ^ m + 1))) =
          (ε * ((2 ^ m : ℝ) * δ⁻¹ ^ m)) / (3 * (2 ^ m : ℝ) * δ⁻¹ ^ m + 1) by ring]
      rw [div_lt_iff₀ hden]
      nlinarith
    exact lt_of_le_of_lt hmul hlt
  dsimp only
  simp only [hL_ne, ↓reduceDIte]
  set a1 := ∫ V, (∏ j : Fin m, XL j V) ∂μ
  set a2 := δ⁻¹ ^ m * ∑ A : Finset (Fin m), (-1 : ℝ) ^ A.card *
    concreteLaplace L μ E rhoE (fun u => δ * ∑ j ∈ A, h j u)
  set a3 := δ⁻¹ ^ m * ∑ A : Finset (Fin m), (-1 : ℝ) ^ A.card *
    S1.laplace (fun u => δ * ∑ j ∈ A, h j u)
  set a4 := ∫ ω, (∏ j : Fin m, S1.linearStat (h j) ω) ∂S1.prob
  have htri : |a1 - a4| ≤ |a1 - a2| + |a2 - a3| + |a3 - a4| := by
    have h1 : |a1 - a4| ≤ |a1 - a2| + |a2 - a4| := by
      simpa [sub_add_sub_cancel] using abs_add_le (a1 - a2) (a2 - a4)
    have h2 : |a2 - a4| ≤ |a2 - a3| + |a3 - a4| := by
      simpa [sub_add_sub_cancel] using abs_add_le (a2 - a3) (a3 - a4)
    linarith
  rw [abs_sub_comm a3 a4] at htri
  linarith

/-! #### 6. Convergence on Tensor Products and Full Concrete Theorem 1.1(b) -/

/-- Strengthened induction on `k`: convergence of expected product of an ordered distinct `k`-tuple
sum (on tensor product `∏_r g_r`) with an arbitrary `m`-fold product of linear statistics `∏_j 𝒳(h_j)`. -/
theorem orderedDistinct_mul_linear_conv
    (P31 : Prop31Concrete) (S1 : ConcreteSine1)
    (lam E : ℝ) (hlam0 : 0 < lam) (hlam : lam < P31.lam₀) (hE : E ∈ I3 P31.e₂)
    (hvague : VagueConvViaLaplace (concreteUnifLaplace lam E (P31.rho lam E)) S1.laplace)
    (k : ℕ) :
    ∀ (m : ℕ) (g : Fin k → ℝ → ℝ) (h : Fin m → ℝ → ℝ),
      (∀ r : Fin k, IsNonnegCompactCont (g r)) →
      (∀ j : Fin m, IsNonnegCompactCont (h j)) →
      TendstoAtTopReal
        (fun L => if h0 : L = 0 then 0 else
          haveI : NeZero L := ⟨h0⟩
          ∫ V, (orderedDistinctSum L E (P31.rho lam E) k (fun x => ∏ r : Fin k, g r (x r)) V) *
            (∏ j : Fin m, ∑ i : Torus3 L, h j (unfoldedEigenvalues L E (P31.rho lam E) V i))
            ∂(uniformProductLaw L lam))
        (∫ ω, (S1.orderedSum k (fun x => ∏ r : Fin k, g r (x r)) ω) *
          (∏ j : Fin m, S1.linearStat (h j) ω) ∂S1.prob) := by
  classical
  set rhoE := P31.rho lam E
  rcases P31.rho_bounds lam hlam0 hlam with ⟨c_lo, _, hc_lo, _, hrb⟩
  have hrho_pos : 0 < rhoE := lt_of_lt_of_le hc_lo (hrb E hE).1
  induction k with
  | zero =>
    intro m g h _ hh
    have h1 : ∀ (L : ℕ) [NeZero L] (V : Torus3 L → ℝ),
        orderedDistinctSum L E rhoE 0 (fun x => ∏ r : Fin 0, g r (x r)) V = 1 := fun L _ V => by
      unfold orderedDistinctSum
      haveI : Unique (Fin 0 ↪ Torus3 L) :=
        { default := ⟨Fin.elim0, fun a => Fin.elim0 a⟩
          uniq := fun e => Function.Embedding.ext fun r => Fin.elim0 r }
      simp
    have h2 : ∀ ω : S1.Ω, S1.orderedSum 0 (fun x => ∏ r : Fin 0, g r (x r)) ω = 1 := fun ω => by
      unfold ConcreteSine1.orderedSum
      haveI : Unique (Fin 0 ↪ {x : ℝ // x ∈ S1.pts ω}) :=
        { default := ⟨Fin.elim0, fun a => Fin.elim0 a⟩
          uniq := fun e => Function.Embedding.ext fun r => Fin.elim0 r }
      rw [tsum_fintype]; simp
    have hlap := laplace_to_product_moment P31 S1 lam E hlam0 hlam hE hvague m h hh
    simpa only [h1, h2, one_mul, rhoE] using hlap
  | succ k ih =>
    intro m g h hg hh
    -- Find a common support `[-R, R]` for all `g r` and `h j`!
    have hcc_mul : ∀ f₁ f₂ : ℝ → ℝ, IsNonnegCompactCont f₁ → IsNonnegCompactCont f₂ →
        IsNonnegCompactCont (fun u => f₁ u * f₂ u) := fun f₁ f₂ h₁ h₂ =>
      ⟨h₁.1.mul h₂.1, h₁.2.1.mul_right, fun u => mul_nonneg (h₁.2.2 u) (h₂.2.2 u)⟩
    -- Apply `ih` to Term 1 (`g ∘ castSucc`, `Fin.snoc h (g last)`) and each of the `k` merged terms in Term 2!
    let g_init : Fin k → ℝ → ℝ := fun r => g r.castSucc
    let h_ext : Fin (m + 1) → ℝ → ℝ := Fin.snoc h (g (Fin.last k))
    have hh_ext : ∀ j : Fin (m + 1), IsNonnegCompactCont (h_ext j) := fun j =>
      Fin.lastCases (by simpa [h_ext] using hg (Fin.last k))
        (fun j' => by simpa [h_ext] using hh j') j
    have hterm1 := ih (m + 1) g_init h_ext (fun r => hg r.castSucc) hh_ext
    let g_merge : Fin k → Fin k → ℝ → ℝ := fun s r u =>
      if r = s then g s.castSucc u * g (Fin.last k) u else g r.castSucc u
    have hg_merge : ∀ s r : Fin k, IsNonnegCompactCont (g_merge s r) := fun s r => by
      dsimp only [g_merge]
      by_cases hrs : r = s
      · simp only [hrs, ↓reduceIte]; exact hcc_mul _ _ (hg s.castSucc) (hg (Fin.last k))
      · simp only [hrs, ↓reduceIte]; exact hg r.castSucc
    have hterm2 : ∀ s : Fin k,
        TendstoAtTopReal
          (fun L => if h0 : L = 0 then 0 else
            haveI : NeZero L := ⟨h0⟩
            ∫ V, (orderedDistinctSum L E rhoE k (fun x => ∏ r : Fin k, g_merge s r (x r)) V) *
              (∏ j : Fin m, ∑ i : Torus3 L, h j (unfoldedEigenvalues L E rhoE V i))
              ∂(uniformProductLaw L lam))
          (∫ ω, (S1.orderedSum k (fun x => ∏ r : Fin k, g_merge s r (x r)) ω) *
            (∏ j : Fin m, S1.linearStat (h j) ω) ∂S1.prob) :=
      fun s => ih m (g_merge s) h (hg_merge s) hh
    -- Find common compact support `[-R, R]` and uniform bound `M` to justify `integral_sub` and `integral_finset_sum`!
    have hex_RM : ∀ f : ℝ → ℝ, IsNonnegCompactCont f →
        ∃ R M : ℝ, 0 < R ∧ 0 ≤ M ∧ (∀ u, u ∉ Set.Icc (-R) R → f u = 0) ∧ (∀ u, f u ≤ M) := fun f hf => by
      rcases hf.2.1.isBounded.subset_closedBall (0 : ℝ) with ⟨R₀, hR₀⟩
      set Rf := max R₀ 1
      have hsupp : ∀ u, u ∉ Set.Icc (-Rf) Rf → f u = 0 := fun u hu => by
        by_contra hne
        have hball := hR₀ (subset_tsupport f (Function.mem_support.mpr hne))
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
        exact hu (abs_le.mp (le_trans hball (le_max_left _ _)))
      obtain ⟨u₀, _, hu₀⟩ := (isCompact_Icc (a := -Rf) (b := Rf)).exists_isMaxOn
        ⟨0, by linarith [show (0 : ℝ) < Rf by positivity], by linarith [show (0 : ℝ) < Rf by positivity]⟩
        hf.1.continuousOn
      refine ⟨Rf, f u₀, by positivity, hf.2.2 u₀, hsupp, fun u => ?_⟩
      by_cases hu : u ∈ Set.Icc (-Rf) Rf
      · exact hu₀ hu
      · rw [hsupp u hu]; exact hf.2.2 u₀
    choose Rg Mg hRg_pos hMg_nn hRg_supp hMg_b using fun r => hex_RM (g r) (hg r)
    choose Rh Mh hRh_pos hMh_nn hRh_supp hMh_b using fun j => hex_RM (h j) (hh j)
    set R : ℝ := 1 + (∑ r : Fin (k + 1), Rg r) + (∑ j : Fin m, Rh j)
    set M : ℝ := 1 + (∑ r : Fin (k + 1), Mg r) + (∑ j : Fin m, Mh j)
    have hR_pos : 0 < R := by
      have h1 : 0 ≤ ∑ r : Fin (k + 1), Rg r := Finset.sum_nonneg fun r _ => (hRg_pos r).le
      have h2 : 0 ≤ ∑ j : Fin m, Rh j := Finset.sum_nonneg fun j _ => (hRh_pos j).le
      linarith
    have hM_pos : 0 < M := by
      have h1 : 0 ≤ ∑ r : Fin (k + 1), Mg r := Finset.sum_nonneg fun r _ => hMg_nn r
      have h2 : 0 ≤ ∑ j : Fin m, Mh j := Finset.sum_nonneg fun j _ => hMh_nn j
      linarith
    have hsupp_g : ∀ r u, u ∉ Set.Icc (-R) R → g r u = 0 := fun r u hu => by
      apply hRg_supp r u; intro hm
      have hle : Rg r ≤ R := by
        have h1 := Finset.single_le_sum (f := Rg) (fun i _ => (hRg_pos i).le) (Finset.mem_univ r)
        have h2 : 0 ≤ ∑ j : Fin m, Rh j := Finset.sum_nonneg fun j _ => (hRh_pos j).le
        linarith
      exact hu ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hsupp_h : ∀ j u, u ∉ Set.Icc (-R) R → h j u = 0 := fun j u hu => by
      apply hRh_supp j u; intro hm
      have hle : Rh j ≤ R := by
        have h1 := Finset.single_le_sum (f := Rh) (fun i _ => (hRh_pos i).le) (Finset.mem_univ j)
        have h2 : 0 ≤ ∑ r : Fin (k + 1), Rg r := Finset.sum_nonneg fun r _ => (hRg_pos r).le
        linarith
      exact hu ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hb_g : ∀ r u, g r u ≤ M := fun r u => by
      have hle : Mg r ≤ M := by
        have h1 := Finset.single_le_sum (f := Mg) (fun i _ => hMg_nn i) (Finset.mem_univ r)
        have h2 : 0 ≤ ∑ j : Fin m, Mh j := Finset.sum_nonneg fun j _ => hMh_nn j
        linarith
      exact le_trans (hMg_b r u) hle
    have hb_h : ∀ j u, h j u ≤ M := fun j u => by
      have hle : Mh j ≤ M := by
        have h1 := Finset.single_le_sum (f := Mh) (fun i _ => hMh_nn i) (Finset.mem_univ j)
        have h2 : 0 ≤ ∑ r : Fin (k + 1), Mg r := Finset.sum_nonneg fun r _ => hMg_nn r
        linarith
      exact le_trans (hMh_b j u) hle
    set J_box : BoundedInterval := BoundedInterval.mkIcc (-R) R (by linarith)
    -- Pointwise recurrence identity for both `uniformProductLaw` and `S1`!
    have hpt_unif : ∀ (L : ℕ) [NeZero L] (V : Torus3 L → ℝ),
        (orderedDistinctSum L E rhoE (k + 1) (fun x => ∏ r : Fin (k + 1), g r (x r)) V) *
          (∏ j : Fin m, ∑ i : Torus3 L, h j (unfoldedEigenvalues L E rhoE V i)) =
        (orderedDistinctSum L E rhoE k (fun x => ∏ r : Fin k, g_init r (x r)) V) *
          (∏ j : Fin (m + 1), ∑ i : Torus3 L, h_ext j (unfoldedEigenvalues L E rhoE V i)) -
        ∑ s : Fin k, (orderedDistinctSum L E rhoE k (fun x => ∏ r : Fin k, g_merge s r (x r)) V) *
          (∏ j : Fin m, ∑ i : Torus3 L, h j (unfoldedEigenvalues L E rhoE V i)) := by
      intro L _ V
      unfold orderedDistinctSum
      rw [orderedDistinctSum_succ_recurrence (unfoldedEigenvalues L E rhoE V) k g]
      rw [sub_mul, Fin.prod_univ_castSucc]
      simp only [h_ext, Fin.snoc_castSucc, Fin.snoc_last, g_init, g_merge]
      congr 1
      · ring
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun tup' _ => ?_
        refine Finset.prod_congr rfl fun r _ => ?_
        by_cases hrs : r = s
        · subst hrs; simp
        · simp [hrs]
    have hpt_S1 : ∀ ω : S1.Ω,
        (S1.orderedSum (k + 1) (fun x => ∏ r : Fin (k + 1), g r (x r)) ω) *
          (∏ j : Fin m, S1.linearStat (h j) ω) =
        (S1.orderedSum k (fun x => ∏ r : Fin k, g_init r (x r)) ω) *
          (∏ j : Fin (m + 1), S1.linearStat (h_ext j) ω) -
        ∑ s : Fin k, (S1.orderedSum k (fun x => ∏ r : Fin k, g_merge s r (x r)) ω) *
          (∏ j : Fin m, S1.linearStat (h j) ω) := by
      intro ω
      have hsupp_prod : ∀ {p : ℕ} (f : Fin p → ℝ → ℝ),
          (∀ r u, u ∉ Set.Icc (-R) R → f r u = 0) →
          ∀ x : Fin p → ℝ, (∃ r : Fin p, x r ∉ Set.Icc (-R) R) → (∏ r : Fin p, f r (x r)) = 0 := by
        intro p f hf x ⟨r₀, hr₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ r₀) (hf r₀ (x r₀) hr₀)
      rw [S1.orderedSum_eq_orderedSumIn (k + 1) _ R hR_pos.le (hsupp_prod g hsupp_g) ω,
          S1.orderedSum_eq_orderedSumIn k _ R hR_pos.le (hsupp_prod g_init fun r u hu => hsupp_g r.castSucc u hu) ω]
      have hmerge_supp : ∀ s r u, u ∉ Set.Icc (-R) R → g_merge s r u = 0 := fun s r u hu => by
        dsimp only [g_merge]
        split_ifs
        · rw [hsupp_g s.castSucc u hu, zero_mul]
        · exact hsupp_g r.castSucc u hu
      have hmerge_eq : ∀ s : Fin k,
          S1.orderedSum k (fun x => ∏ r : Fin k, g_merge s r (x r)) ω =
          S1.orderedSumIn R hR_pos.le k (fun x => ∏ r : Fin k, g_merge s r (x r)) ω :=
        fun s => S1.orderedSum_eq_orderedSumIn k _ R hR_pos.le (hsupp_prod (g_merge s) (hmerge_supp s)) ω
      simp_rw [hmerge_eq]
      unfold ConcreteSine1.orderedSumIn
      set fin := (S1.pts_finite ω (BoundedInterval.mkIcc (-R) R (by linarith))).toFinset
      rw [orderedDistinctSum_succ_recurrence (fun x : {x : ℝ // x ∈ fin} => x.1) k g]
      rw [sub_mul, Fin.prod_univ_castSucc]
      simp only [h_ext, Fin.snoc_castSucc, Fin.snoc_last, g_init, g_merge]
      have hlast_eq : (∑ i : {x : ℝ // x ∈ fin}, g (Fin.last k) i.1) = S1.linearStat (g (Fin.last k)) ω := by
        rw [S1.linearStat_eq_finset_sum _ R hR_pos (hsupp_g (Fin.last k)) ω]
        exact Finset.sum_coe_sort fin (g (Fin.last k))
      rw [hlast_eq]
      congr 1
      · ring
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun tup' _ => ?_
        refine Finset.prod_congr rfl fun r _ => ?_
        by_cases hrs : r = s
        · subst hrs; simp
        · simp [hrs]
    -- Helper: integrability of `orderedDistinctSum * ∏ linearStat` under `uniformProductLaw` and `S1`!
    -- Under `uniformProductLaw L lam`: bounded (by `N^k * M^k * (N*M)^m`) and measurable (by induction on `k`!).
    -- Under `S1.prob`: dominated by `M^(k+m+1) * (count J_box)^(k+m+1)`, which is integrable by `S1.factorial_bound`!
    -- Wait: let's prove measurability of `orderedDistinctSum` for any tensor product `∏ f_r` by the exact same
    -- recurrence (since `orderedDistinctSum` is a polynomial in `∑ f(x_i)`!)!
    have hmeas_unif : ∀ (L : ℕ) [NeZero L] {p : ℕ} (f : Fin p → ℝ → ℝ),
        (∀ r, IsNonnegCompactCont (f r)) →
        Measurable (fun V : Torus3 L → ℝ => orderedDistinctSum L E rhoE p (fun x => ∏ r, f r (x r)) V) := by
      intro L _ p
      induction p with
      | zero =>
        intro f _
        have h1 : (fun V : Torus3 L → ℝ => orderedDistinctSum L E rhoE 0 (fun x => ∏ r, f r (x r)) V) =
            fun _ => 1 := by
          funext V; unfold orderedDistinctSum
          haveI : Unique (Fin 0 ↪ Torus3 L) :=
            { default := ⟨Fin.elim0, fun a => Fin.elim0 a⟩
              uniq := fun e => Function.Embedding.ext fun r => Fin.elim0 r }
          simp
        rw [h1]; exact measurable_const
      | succ p ihp =>
        intro f hf
        have hrew : (fun V : Torus3 L → ℝ => orderedDistinctSum L E rhoE (p + 1) (fun x => ∏ r, f r (x r)) V) =
            fun V => (orderedDistinctSum L E rhoE p (fun x => ∏ r, f r.castSucc (x r)) V) *
              (∑ i : Torus3 L, f (Fin.last p) (unfoldedEigenvalues L E rhoE V i)) -
              ∑ s : Fin p, orderedDistinctSum L E rhoE p
                (fun x => ∏ r, (if r = s then f s.castSucc (x r) * f (Fin.last p) (x r) else f r.castSucc (x r))) V := by
          funext V
          unfold orderedDistinctSum
          rw [orderedDistinctSum_succ_recurrence (unfoldedEigenvalues L E rhoE V) p f]
          congr 1
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun tup' _ =>
            Finset.prod_congr rfl fun r _ => by by_cases hrs : r = s <;> simp [hrs]
        rw [hrew]
        refine ((ihp (fun r => f r.castSucc) (fun r => hf r.castSucc)).mul
          (measurable_sum_unfolded_cont L E rhoE hrho_pos (f (Fin.last p)) (hf (Fin.last p)).1 (hf (Fin.last p)).2.2)).sub ?_
        refine Finset.measurable_sum _ fun s _ =>
          ihp (fun r u => if r = s then f s.castSucc u * f (Fin.last p) u else f r.castSucc u) fun r => by
            by_cases hrs : r = s
            · simp only [hrs, ↓reduceIte]; exact hcc_mul _ _ (hf s.castSucc) (hf (Fin.last p))
            · simp only [hrs, ↓reduceIte]; exact hf r.castSucc
    have hmeas_S1 : ∀ {p : ℕ} (f : Fin p → ℝ → ℝ),
        (∀ r, IsNonnegCompactCont (f r)) →
        Measurable (fun ω : S1.Ω => S1.orderedSum p (fun x => ∏ r, f r (x r)) ω) := by
      intro p
      induction p with
      | zero =>
        intro f _
        have h1 : (fun ω : S1.Ω => S1.orderedSum 0 (fun x => ∏ r, f r (x r)) ω) = fun _ => 1 := by
          funext ω; unfold ConcreteSine1.orderedSum
          haveI : Unique (Fin 0 ↪ {x : ℝ // x ∈ S1.pts ω}) :=
            { default := ⟨Fin.elim0, fun a => Fin.elim0 a⟩
              uniq := fun e => by ext r; exact Fin.elim0 r }
          rw [tsum_fintype]; simp
        rw [h1]; exact measurable_const
      | succ p ihp =>
        intro f hf
        choose Rf _ hRf_pos _ hRf_supp _ using fun r => hex_RM (f r) (hf r)
        set R' : ℝ := 1 + ∑ r : Fin (p + 1), Rf r
        have hR'_pos : 0 < R' := by
          have : 0 ≤ ∑ r : Fin (p + 1), Rf r := Finset.sum_nonneg fun r _ => (hRf_pos r).le
          linarith
        have hsf : ∀ r u, u ∉ Set.Icc (-R') R' → f r u = 0 := fun r u hu => by
          apply hRf_supp r u; intro hm
          have hle : Rf r ≤ R' := by
            have := Finset.single_le_sum (f := Rf) (fun i _ => (hRf_pos i).le) (Finset.mem_univ r)
            linarith
          exact hu ⟨by linarith [hm.1], by linarith [hm.2]⟩
        have hrew : (fun ω : S1.Ω => S1.orderedSum (p + 1) (fun x => ∏ r, f r (x r)) ω) =
            fun ω => (S1.orderedSum p (fun x => ∏ r, f r.castSucc (x r)) ω) * S1.linearStat (f (Fin.last p)) ω -
              ∑ s : Fin p, S1.orderedSum p
                (fun x => ∏ r, (if r = s then f s.castSucc (x r) * f (Fin.last p) (x r) else f r.castSucc (x r))) ω := by
          funext ω
          have hsupp_prod : ∀ {q : ℕ} (u : Fin q → ℝ → ℝ),
              (∀ r t, t ∉ Set.Icc (-R') R' → u r t = 0) →
              ∀ x : Fin q → ℝ, (∃ r : Fin q, x r ∉ Set.Icc (-R') R') → (∏ r : Fin q, u r (x r)) = 0 :=
            fun u hu x ⟨r₀, hr₀⟩ => Finset.prod_eq_zero (Finset.mem_univ r₀) (hu r₀ (x r₀) hr₀)
          rw [S1.orderedSum_eq_orderedSumIn (p + 1) _ R' hR'_pos.le (hsupp_prod f hsf) ω,
              S1.orderedSum_eq_orderedSumIn p _ R' hR'_pos.le (hsupp_prod (fun r => f r.castSucc) fun r => hsf r.castSucc) ω]
          have hm_eq : ∀ s : Fin p,
              S1.orderedSum p (fun x => ∏ r, (if r = s then f s.castSucc (x r) * f (Fin.last p) (x r) else f r.castSucc (x r))) ω =
              S1.orderedSumIn R' hR'_pos.le p (fun x => ∏ r, (if r = s then f s.castSucc (x r) * f (Fin.last p) (x r) else f r.castSucc (x r))) ω :=
            fun s => S1.orderedSum_eq_orderedSumIn p _ R' hR'_pos.le
              (hsupp_prod (fun r t => if r = s then f s.castSucc t * f (Fin.last p) t else f r.castSucc t)
                fun r t ht => by split_ifs; rw [hsf s.castSucc t ht, zero_mul]; exact hsf r.castSucc t ht) ω
          simp_rw [hm_eq]
          unfold ConcreteSine1.orderedSumIn
          set fin := (S1.pts_finite ω (BoundedInterval.mkIcc (-R') R' (by linarith))).toFinset
          rw [orderedDistinctSum_succ_recurrence (fun x : {x : ℝ // x ∈ fin} => x.1) p f]
          have hlast_eq : (∑ i : {x : ℝ // x ∈ fin}, f (Fin.last p) i.1) = S1.linearStat (f (Fin.last p)) ω := by
            rw [S1.linearStat_eq_finset_sum _ R' hR'_pos (hsf (Fin.last p)) ω]
            exact Finset.sum_coe_sort fin (f (Fin.last p))
          rw [hlast_eq]
          congr 1
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun tup' _ =>
            Finset.prod_congr rfl fun r _ => by by_cases hrs : r = s <;> simp [hrs]
        rw [hrew]
        refine ((ihp (fun r => f r.castSucc) (fun r => hf r.castSucc)).mul
          (S1.measurable_linearStat (f (Fin.last p)) (hf (Fin.last p)))).sub ?_
        refine Finset.measurable_sum _ fun s _ =>
          ihp (fun r u => if r = s then f s.castSucc u * f (Fin.last p) u else f r.castSucc u) fun r => by
            by_cases hrs : r = s
            · simp only [hrs, ↓reduceIte]; exact hcc_mul _ _ (hf s.castSucc) (hf (Fin.last p))
            · simp only [hrs, ↓reduceIte]; exact hf r.castSucc
    -- Integrability helper for `S1` using `S1.factorial_bound J_box (k + m + 1)`!
    have hS1_int_term : ∀ {p q : ℕ} (f : Fin p → ℝ → ℝ) (u : Fin q → ℝ → ℝ) (B : ℝ),
        p + q ≤ k + m + 1 → 0 ≤ B →
        (∀ r, IsNonnegCompactCont (f r)) → (∀ j, IsNonnegCompactCont (u j)) →
        (∀ r t, t ∉ Set.Icc (-R) R → f r t = 0) → (∀ j t, t ∉ Set.Icc (-R) R → u j t = 0) →
        (∀ r t, f r t ≤ B) → (∀ j t, u j t ≤ B) →
        Integrable (fun ω => (S1.orderedSum p (fun x => ∏ r, f r (x r)) ω) *
          (∏ j : Fin q, S1.linearStat (u j) ω)) S1.prob := by
      intro p q f u B hpq hB hf hu hsf hsu hbf hbu
      have hfact_int := (S1.factorial_bound J_box (k + m + 1) (by omega)).1
      have hmaj_int : Integrable (fun ω =>
          (B + 1) ^ (k + m + 1) * (1 + ((2 * (k + m + 1) : ℝ)) ^ (k + m + 1) +
            (2 : ℝ) ^ (k + m + 1) * (fallingFactorial (S1.count ω J_box) (k + m + 1) : ℝ))) S1.prob :=
        ((integrable_const _).add (hfact_int.const_mul _)).const_mul _
      refine hmaj_int.mono' ((hmeas_S1 f hf).mul
        (Finset.measurable_prod _ fun j _ => S1.measurable_linearStat (u j) (hu j))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      have hsupp_f : ∀ x : Fin p → ℝ, (∃ r, x r ∉ Set.Icc (-R) R) → (∏ r, f r (x r)) = 0 :=
        fun x ⟨r₀, hr₀⟩ => Finset.prod_eq_zero (Finset.mem_univ r₀) (hsf r₀ (x r₀) hr₀)
      rw [S1.orderedSum_eq_orderedSumIn p _ R hR_pos.le hsupp_f ω]
      have hnn1 : 0 ≤ S1.orderedSumIn R hR_pos.le p (fun x => ∏ r, f r (x r)) ω :=
        Finset.sum_nonneg fun tup _ => Finset.prod_nonneg fun r _ => (hf r).2.2 _
      have hnn2 : 0 ≤ ∏ j : Fin q, S1.linearStat (u j) ω :=
        Finset.prod_nonneg fun j _ => by
          rw [S1.linearStat_eq_finset_sum _ R hR_pos (hsu j) ω]
          exact Finset.sum_nonneg fun x _ => (hu j).2.2 x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn1 hnn2)]
      set n := S1.count ω J_box
      have hb1 : S1.orderedSumIn R hR_pos.le p (fun x => ∏ r, f r (x r)) ω ≤ (B + 1) ^ p * (n : ℝ) ^ p := by
        unfold ConcreteSine1.orderedSumIn
        set fin := (S1.pts_finite ω J_box).toFinset
        calc ∑ tup : Fin p ↪ {x : ℝ // x ∈ fin}, ∏ r : Fin p, f r (tup r).1
            ≤ ∑ _tup : Fin p ↪ {x : ℝ // x ∈ fin}, (B + 1) ^ p := by
              refine Finset.sum_le_sum fun tup _ => ?_
              calc ∏ r : Fin p, f r (tup r).1 ≤ ∏ _r : Fin p, (B + 1) :=
                    finset_prod_le_prod (fun r _ => (hf r).2.2 _) (fun r _ => by linarith [hbf r (tup r).1])
                _ = (B + 1) ^ p := by simp
          _ = (Fintype.card (Fin p ↪ {x : ℝ // x ∈ fin}) : ℝ) * (B + 1) ^ p := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ (n : ℝ) ^ p * (B + 1) ^ p := by
              gcongr
              have hcard : Fintype.card (Fin p ↪ {x : ℝ // x ∈ fin}) ≤ n ^ p := by
                rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
                exact fallingFactorial_le_pow n p
              exact_mod_cast hcard
          _ = (B + 1) ^ p * (n : ℝ) ^ p := by ring
      have hb2 : (∏ j : Fin q, S1.linearStat (u j) ω) ≤ (B + 1) ^ q * (n : ℝ) ^ q := by
        calc ∏ j : Fin q, S1.linearStat (u j) ω
            ≤ ∏ _j : Fin q, ((B + 1) * (n : ℝ)) := by
              refine finset_prod_le_prod (fun j _ => by
                rw [S1.linearStat_eq_finset_sum _ R hR_pos (hsu j) ω]
                exact Finset.sum_nonneg fun x _ => (hu j).2.2 x) fun j _ => ?_
              rw [S1.linearStat_eq_finset_sum _ R hR_pos (hsu j) ω]
              calc ∑ x ∈ (S1.pts_finite ω J_box).toFinset, u j x
                  ≤ ∑ _x ∈ (S1.pts_finite ω J_box).toFinset, (B + 1) :=
                    Finset.sum_le_sum fun x _ => by linarith [hbu j x]
                _ = (B + 1) * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
          _ = (B + 1) ^ q * (n : ℝ) ^ q := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
      have hprod_le : (B + 1) ^ p * (n : ℝ) ^ p * ((B + 1) ^ q * (n : ℝ) ^ q) ≤
          (B + 1) ^ (k + m + 1) * (1 + (n : ℝ) ^ (k + m + 1)) := by
        have h1 : (B + 1) ^ (p + q) ≤ (B + 1) ^ (k + m + 1) := pow_le_pow_right₀ (by linarith) hpq
        have h2 : (n : ℝ) ^ (p + q) ≤ 1 + (n : ℝ) ^ (k + m + 1) := by
          rcases le_total (1 : ℝ) (n : ℝ) with hn1 | h1n
          · have := pow_le_pow_right₀ hn1 hpq; linarith
          · have := pow_le_one₀ (n := p + q) (Nat.cast_nonneg (α := ℝ) n) h1n
            linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) (k + m + 1)]
        calc (B + 1) ^ p * (n : ℝ) ^ p * ((B + 1) ^ q * (n : ℝ) ^ q)
            = (B + 1) ^ (p + q) * (n : ℝ) ^ (p + q) := by rw [pow_add, pow_add]; ring
          _ ≤ (B + 1) ^ (k + m + 1) * (1 + (n : ℝ) ^ (k + m + 1)) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
      have hpow_ff := pow_le_fallingFactorial n (k + m + 1)
      calc _ ≤ (B + 1) ^ p * (n : ℝ) ^ p * ((B + 1) ^ q * (n : ℝ) ^ q) :=
            mul_le_mul hb1 hb2 hnn2 (by positivity)
        _ ≤ (B + 1) ^ (k + m + 1) * (1 + (n : ℝ) ^ (k + m + 1)) := hprod_le
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            push_cast at hpow_ff ⊢
            linarith [hpow_ff]
    -- Rewrite the `S1` integral via `hpt_S1`!
    have hS1_eq :
        (∫ ω, (S1.orderedSum (k + 1) (fun x => ∏ r : Fin (k + 1), g r (x r)) ω) *
          (∏ j : Fin m, S1.linearStat (h j) ω) ∂S1.prob) =
        (∫ ω, (S1.orderedSum k (fun x => ∏ r : Fin k, g_init r (x r)) ω) *
          (∏ j : Fin (m + 1), S1.linearStat (h_ext j) ω) ∂S1.prob) -
        ∑ s : Fin k, ∫ ω, (S1.orderedSum k (fun x => ∏ r : Fin k, g_merge s r (x r)) ω) *
          (∏ j : Fin m, S1.linearStat (h j) ω) ∂S1.prob := by
      simp_rw [hpt_S1]
      have hI1 : Integrable (fun ω => (S1.orderedSum k (fun x => ∏ r : Fin k, g_init r (x r)) ω) *
          (∏ j : Fin (m + 1), S1.linearStat (h_ext j) ω)) S1.prob :=
        hS1_int_term g_init h_ext M (by omega) hM_pos.le (fun r => hg r.castSucc) hh_ext
          (fun r => hsupp_g r.castSucc)
          (fun j => Fin.lastCases (by simpa [h_ext] using hsupp_g (Fin.last k))
            (fun j' => by simpa [h_ext] using hsupp_h j') j)
          (fun r => hb_g r.castSucc)
          (fun j => Fin.lastCases (by simpa [h_ext] using hb_g (Fin.last k))
            (fun j' => by simpa [h_ext] using hb_h j') j)
      have hI2 : ∀ s : Fin k, Integrable (fun ω => (S1.orderedSum k (fun x => ∏ r : Fin k, g_merge s r (x r)) ω) *
          (∏ j : Fin m, S1.linearStat (h j) ω)) S1.prob := fun s =>
        hS1_int_term (g_merge s) h (M ^ 2 + M) (by omega) (by positivity) (hg_merge s) hh
          (fun r u hu => by dsimp only [g_merge]; split_ifs; rw [hsupp_g s.castSucc u hu, zero_mul]; exact hsupp_g r.castSucc u hu)
          hsupp_h
          (fun r u => by
            dsimp only [g_merge]; split_ifs
            · have := mul_le_mul (hb_g s.castSucc u) (hb_g (Fin.last k) u) ((hg (Fin.last k)).2.2 u) hM_pos.le
              nlinarith
            · linarith [hb_g r.castSucc u, sq_nonneg M])
          (fun j u => by linarith [hb_h j u, sq_nonneg M])
      rw [MeasureTheory.integral_sub hI1 (integrable_finset_sum _ fun s _ => hI2 s),
          MeasureTheory.integral_finset_sum _ fun s _ => hI2 s]
    -- Now prove convergence for any `ε > 0`!
    intro ε hε
    have hε2 : 0 < ε / 2 := by linarith
    rcases hterm1 (ε / 2) hε2 with ⟨L₁, hL₁⟩
    have hex_Ls : ∀ s : Fin k, ∃ Ls : ℕ, ∀ L : ℕ, Ls ≤ L →
        |(if h0 : L = 0 then 0 else
            haveI : NeZero L := ⟨h0⟩
            ∫ V, (orderedDistinctSum L E rhoE k (fun x => ∏ r : Fin k, g_merge s r (x r)) V) *
              (∏ j : Fin m, ∑ i : Torus3 L, h j (unfoldedEigenvalues L E rhoE V i))
              ∂(uniformProductLaw L lam)) -
          (∫ ω, (S1.orderedSum k (fun x => ∏ r : Fin k, g_merge s r (x r)) ω) *
            (∏ j : Fin m, S1.linearStat (h j) ω) ∂S1.prob)| < ε / (2 * ((k : ℝ) + 1)) :=
      fun s => hterm2 s (ε / (2 * ((k : ℝ) + 1))) (by positivity)
    choose Ls hLs using hex_Ls
    refine ⟨max 1 (max L₁ (Finset.univ.sup Ls)), fun L hL => ?_⟩
    have hL_ne : L ≠ 0 := by have := le_trans (le_max_left _ _) hL; omega
    have : NeZero L := ⟨hL_ne⟩
    have : IsProbabilityMeasure (uniformProductLaw L lam) := isProbabilityMeasure_uniformProductLaw L lam hlam0
    have hLL1 : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
    have hLLs : ∀ s : Fin k, Ls s ≤ L := fun s =>
      le_trans (Finset.le_sup (f := Ls) (Finset.mem_univ s))
        (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hL)
    -- Rewrite the `uniformProductLaw` integral via `hpt_unif`!
    have hUnif_int : ∀ {p q : ℕ} (f : Fin p → ℝ → ℝ) (u : Fin q → ℝ → ℝ) (B : ℝ),
        0 ≤ B → (∀ r, IsNonnegCompactCont (f r)) → (∀ j, IsNonnegCompactCont (u j)) →
        (∀ r t, f r t ≤ B) → (∀ j t, u j t ≤ B) →
        Integrable (fun V => (orderedDistinctSum L E rhoE p (fun x => ∏ r, f r (x r)) V) *
          (∏ j : Fin q, ∑ i : Torus3 L, u j (unfoldedEigenvalues L E rhoE V i))) (uniformProductLaw L lam) := by
      intro p q f u B hB hf hu hbf hbu
      refine Integrable.of_bound ((hmeas_unif L f hf).mul
        (Finset.measurable_prod _ fun j _ =>
          measurable_sum_unfolded_cont L E rhoE hrho_pos (u j) (hu j).1 (hu j).2.2)).aestronglyMeasurable
        (((Fintype.card (Fin p ↪ Torus3 L) : ℝ) * B ^ p) * ((torusSites L : ℝ) * B) ^ q)
        (Filter.Eventually.of_forall fun V => ?_)
      have hnn1 : 0 ≤ orderedDistinctSum L E rhoE p (fun x => ∏ r, f r (x r)) V :=
        Finset.sum_nonneg fun tup _ => Finset.prod_nonneg fun r _ => (hf r).2.2 _
      have hnn2 : 0 ≤ ∏ j : Fin q, ∑ i : Torus3 L, u j (unfoldedEigenvalues L E rhoE V i) :=
        Finset.prod_nonneg fun j _ => Finset.sum_nonneg fun i _ => (hu j).2.2 _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn1 hnn2)]
      refine mul_le_mul ?_ ?_ hnn2 (by positivity)
      · calc orderedDistinctSum L E rhoE p (fun x => ∏ r, f r (x r)) V
            ≤ ∑ _tup : Fin p ↪ Torus3 L, B ^ p := Finset.sum_le_sum fun tup _ => by
              calc ∏ r, f r _ ≤ ∏ _r : Fin p, B := finset_prod_le_prod (fun r _ => (hf r).2.2 _) (fun r _ => hbf r _)
                _ = B ^ p := by simp
          _ = (Fintype.card (Fin p ↪ Torus3 L) : ℝ) * B ^ p := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      · calc ∏ j : Fin q, ∑ i : Torus3 L, u j (unfoldedEigenvalues L E rhoE V i)
            ≤ ∏ _j : Fin q, ((torusSites L : ℝ) * B) := finset_prod_le_prod
              (fun j _ => Finset.sum_nonneg fun i _ => (hu j).2.2 _) fun j _ => by
                calc ∑ i : Torus3 L, u j _ ≤ ∑ _i : Torus3 L, B := Finset.sum_le_sum fun i _ => hbu j _
                  _ = (torusSites L : ℝ) * B := by
                      rw [Finset.sum_const, Finset.card_univ, Proofs.sec_1_torus3_card L, nsmul_eq_mul]
          _ = ((torusSites L : ℝ) * B) ^ q := by simp
    have hU_eq :
        (∫ V, (orderedDistinctSum L E rhoE (k + 1) (fun x => ∏ r : Fin (k + 1), g r (x r)) V) *
          (∏ j : Fin m, ∑ i : Torus3 L, h j (unfoldedEigenvalues L E rhoE V i)) ∂(uniformProductLaw L lam)) =
        (∫ V, (orderedDistinctSum L E rhoE k (fun x => ∏ r : Fin k, g_init r (x r)) V) *
          (∏ j : Fin (m + 1), ∑ i : Torus3 L, h_ext j (unfoldedEigenvalues L E rhoE V i)) ∂(uniformProductLaw L lam)) -
        ∑ s : Fin k, ∫ V, (orderedDistinctSum L E rhoE k (fun x => ∏ r : Fin k, g_merge s r (x r)) V) *
          (∏ j : Fin m, ∑ i : Torus3 L, h j (unfoldedEigenvalues L E rhoE V i)) ∂(uniformProductLaw L lam) := by
      simp_rw [hpt_unif L]
      have hU1 := hUnif_int g_init h_ext M hM_pos.le (fun r => hg r.castSucc) hh_ext
        (fun r => hb_g r.castSucc)
        (fun j => Fin.lastCases (by simpa [h_ext] using hb_g (Fin.last k))
          (fun j' => by simpa [h_ext] using hb_h j') j)
      have hU2 : ∀ s : Fin k, Integrable (fun V =>
          (orderedDistinctSum L E rhoE k (fun x => ∏ r : Fin k, g_merge s r (x r)) V) *
          (∏ j : Fin m, ∑ i : Torus3 L, h j (unfoldedEigenvalues L E rhoE V i))) (uniformProductLaw L lam) := fun s =>
        hUnif_int (g_merge s) h (M ^ 2 + M) (by positivity) (hg_merge s) hh
          (fun r u => by
            dsimp only [g_merge]; split_ifs
            · have := mul_le_mul (hb_g s.castSucc u) (hb_g (Fin.last k) u) ((hg (Fin.last k)).2.2 u) hM_pos.le
              nlinarith
            · linarith [hb_g r.castSucc u, sq_nonneg M])
          (fun j u => by linarith [hb_h j u, sq_nonneg M])
      rw [MeasureTheory.integral_sub hU1 (integrable_finset_sum _ fun s _ => hU2 s),
          MeasureTheory.integral_finset_sum _ fun s _ => hU2 s]
    dsimp only
    simp only [hL_ne, ↓reduceDIte]
    rw [hU_eq, hS1_eq]
    have h1 := hL₁ L hLL1
    simp only [hL_ne, ↓reduceDIte] at h1
    have hsum_err :
        |(∑ s : Fin k, ∫ V, (orderedDistinctSum L E rhoE k (fun x => ∏ r : Fin k, g_merge s r (x r)) V) *
            (∏ j : Fin m, ∑ i : Torus3 L, h j (unfoldedEigenvalues L E rhoE V i)) ∂(uniformProductLaw L lam)) -
         (∑ s : Fin k, ∫ ω, (S1.orderedSum k (fun x => ∏ r : Fin k, g_merge s r (x r)) ω) *
            (∏ j : Fin m, S1.linearStat (h j) ω) ∂S1.prob)| < ε / 2 := by
      rw [← Finset.sum_sub_distrib]
      calc _ ≤ ∑ s : Fin k, |(∫ V, (orderedDistinctSum L E rhoE k (fun x => ∏ r : Fin k, g_merge s r (x r)) V) *
                (∏ j : Fin m, ∑ i : Torus3 L, h j (unfoldedEigenvalues L E rhoE V i)) ∂(uniformProductLaw L lam)) -
              (∫ ω, (S1.orderedSum k (fun x => ∏ r : Fin k, g_merge s r (x r)) ω) *
                (∏ j : Fin m, S1.linearStat (h j) ω) ∂S1.prob)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s : Fin k, (ε / (2 * ((k : ℝ) + 1))) := by
            refine Finset.sum_le_sum fun s _ => ?_
            have hs := hLs s L (hLLs s)
            simp only [hL_ne, ↓reduceDIte] at hs
            exact le_of_lt hs
        _ = (k : ℝ) * (ε / (2 * ((k : ℝ) + 1))) := by simp
        _ < ε / 2 := by
            have hden : 0 < 2 * ((k : ℝ) + 1) := by positivity
            rw [show (k : ℝ) * (ε / (2 * ((k : ℝ) + 1))) = (ε * (k : ℝ)) / (2 * ((k : ℝ) + 1)) by ring]
            rw [div_lt_iff₀ hden]
            nlinarith
    have htri : |(∫ V, (orderedDistinctSum L E rhoE k (fun x => ∏ r : Fin k, g_init r (x r)) V) *
            (∏ j : Fin (m + 1), ∑ i : Torus3 L, h_ext j (unfoldedEigenvalues L E rhoE V i)) ∂(uniformProductLaw L lam) -
          ∑ s : Fin k, ∫ V, (orderedDistinctSum L E rhoE k (fun x => ∏ r : Fin k, g_merge s r (x r)) V) *
            (∏ j : Fin m, ∑ i : Torus3 L, h j (unfoldedEigenvalues L E rhoE V i)) ∂(uniformProductLaw L lam)) -
        (∫ ω, (S1.orderedSum k (fun x => ∏ r : Fin k, g_init r (x r)) ω) *
            (∏ j : Fin (m + 1), S1.linearStat (h_ext j) ω) ∂S1.prob -
          ∑ s : Fin k, ∫ ω, (S1.orderedSum k (fun x => ∏ r : Fin k, g_merge s r (x r)) ω) *
            (∏ j : Fin m, S1.linearStat (h j) ω) ∂S1.prob)| ≤
        |(∫ V, (orderedDistinctSum L E rhoE k (fun x => ∏ r : Fin k, g_init r (x r)) V) *
            (∏ j : Fin (m + 1), ∑ i : Torus3 L, h_ext j (unfoldedEigenvalues L E rhoE V i)) ∂(uniformProductLaw L lam)) -
         (∫ ω, (S1.orderedSum k (fun x => ∏ r : Fin k, g_init r (x r)) ω) *
            (∏ j : Fin (m + 1), S1.linearStat (h_ext j) ω) ∂S1.prob)| +
        |(∑ s : Fin k, ∫ V, (orderedDistinctSum L E rhoE k (fun x => ∏ r : Fin k, g_merge s r (x r)) V) *
            (∏ j : Fin m, ∑ i : Torus3 L, h j (unfoldedEigenvalues L E rhoE V i)) ∂(uniformProductLaw L lam)) -
         (∑ s : Fin k, ∫ ω, (S1.orderedSum k (fun x => ∏ r : Fin k, g_merge s r (x r)) ω) *
            (∏ j : Fin m, S1.linearStat (h j) ω) ∂S1.prob)| := by
      have hrew : ∀ a b c d : ℝ, (a - b) - (c - d) = (a - c) - (b - d) := fun _ _ _ _ => by ring
      rw [hrew]
      exact abs_sub _ _
    linarith

/-- **CONCRETE THEOREM 1.1(b) (`thm:main` part 2)** — ZERO Section 6 steps assumed!
For every `0 < lam < lam₀`, every `E ∈ I_3(e_2)`, every `k ≥ 1`, and every `O ∈ C_c(ℝ^k)`:
the concrete ordered distinct-index `k`-th local factorial moments
`𝔼[∑^{≠}_{i_1,...,i_k} O(x_{i_1}, ..., x_{i_k})]` under `uniformProductLaw L lam` converge to
`S1.factMom k O` as `L → ∞`! -/
theorem concrete_theorem_1_1_b
    (P31 : Prop31Concrete) (S1 : ConcreteSine1)
    (ext : ExternalRMTInputs S1) (aux : Sec5AuxCouplingConcrete P31 S1) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ (lam E : ℝ) (k : ℕ) (O : (Fin k → ℝ) → ℝ),
        0 < lam → lam < lam₀ → E ∈ I3 P31.e₂ → 1 ≤ k → IsCompactContK k O →
        TendstoAtTopReal (concreteUnifFactMom lam E (P31.rho lam E) k O) (S1.factMom k O) := by
  classical
  rcases concrete_theorem_1_1_a P31 S1 ext aux with ⟨lam₁, hlam₁_pos, h1a⟩
  refine ⟨min lam₁ P31.lam₀, lt_min hlam₁_pos P31.hlam₀, ?_⟩
  intro lam E k O hlam0 hlam hE hk hO
  have hlam_lt1 : lam < lam₁ := lt_of_lt_of_le hlam (min_le_left _ _)
  have hlam_lt0 : lam < P31.lam₀ := lt_of_lt_of_le hlam (min_le_right _ _)
  have hvague := (h1a lam hlam0 hlam_lt1).2.2 E hE
  rcases P31.rho_bounds lam hlam0 hlam_lt0 with ⟨c_lo, _, hc_lo, _, hrb⟩
  have hrho_pos : 0 < P31.rho lam E := lt_of_lt_of_le hc_lo (hrb E hE).1
  set rhoE : ℝ := P31.rho lam E
  -- Find `R > 0` such that `tsupport O ⊆ [-R, R]^k`:
  rcases hO.2.isBounded.subset_closedBall (0 : Fin k → ℝ) with ⟨R₀, hR₀⟩
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := by positivity
  have hsuppO : ∀ x : Fin k → ℝ, (∃ r : Fin k, x r ∉ Set.Icc (-R) R) → O x = 0 := fun x ⟨r₀, hr₀⟩ => by
    by_contra hne
    have hball := hR₀ (subset_tsupport O (Function.mem_support.mpr hne))
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hcoord : |x r₀| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm x r₀
    exact hr₀ (abs_le.mp (le_trans (le_trans hcoord hball) (le_max_left _ _)))
  set J_box : BoundedInterval := BoundedInterval.mkIcc (-(R + 1)) (R + 1) (by linarith)
  set C_u : ℝ := 4 / (lam * rhoE)
  set C_max : ℝ := max C_u S1.C_S1
  have hCmax_pos : 0 < C_max := lt_of_lt_of_le (by positivity : 0 < C_u) (le_max_left _ _)
  have hJlen_pos : 0 < J_box.length := by simp [J_box, BoundedInterval.mkIcc, BoundedInterval.length]; linarith
  -- Now prove convergence for any `ε > 0`!
  intro ε hε
  set B_k : ℝ := (C_max * J_box.length) ^ k
  have hBk_pos : 0 < B_k := by positivity
  set δ : ℝ := ε / (3 * B_k)
  have hδ_pos : 0 < δ := by positivity
  -- Approximate `O` by a finite signed sum `Q(x) = ∑ a : Fin n, c a * ∏ r, g a r (x r)`!
  rcases approx_compactContK_by_tensor_products k O hO R hR_pos hsuppO δ hδ_pos with
    ⟨n, c, g, hg_cc, hg_supp, hQ_approx⟩
  let Q : (Fin k → ℝ) → ℝ := fun x => ∑ a : Fin n, c a * ∏ r : Fin k, g a r (x r)
  have hQ_supp : ∀ x : Fin k → ℝ, (∃ r : Fin k, x r ∉ Set.Icc (-(R + 1)) (R + 1)) → Q x = 0 :=
    fun x ⟨r₀, hr₀⟩ => Finset.sum_eq_zero fun a _ => by
      rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (hg_supp a r₀ (x r₀) hr₀), mul_zero]
  have hO_supp1 : ∀ x : Fin k → ℝ, (∃ r : Fin k, x r ∉ Set.Icc (-(R + 1)) (R + 1)) → O x = 0 :=
    fun x ⟨r₀, hr₀⟩ => hsuppO x ⟨r₀, fun h => hr₀ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  -- For each `a : Fin n`, apply `orderedDistinct_mul_linear_conv` with `m = 0`!
  have hconv_a : ∀ a : Fin n,
      TendstoAtTopReal
        (fun L => if h0 : L = 0 then 0 else
          haveI : NeZero L := ⟨h0⟩
          concreteExpectedFactMom L (uniformProductLaw L lam) E rhoE k (fun x => ∏ r : Fin k, g a r (x r)))
        (S1.factMom k (fun x => ∏ r : Fin k, g a r (x r))) := by
    intro a
    have h0 := orderedDistinct_mul_linear_conv P31 S1 lam E hlam0 hlam_lt0 hE hvague k 0 (g a) Fin.elim0
      (hg_cc a) (fun j => Fin.elim0 j)
    simpa [concreteExpectedFactMom, ConcreteSine1.factMom] using h0
  -- Choose `L` large enough for all `n` terms AND `HasValidComparisonScale L lam`:
  set err_a : ℝ := ε / (3 * ((n : ℝ) * (1 + ∑ a : Fin n, |c a|) + 1))
  have herra_pos : 0 < err_a := by
    have : 0 ≤ ∑ a : Fin n, |c a| := Finset.sum_nonneg fun a _ => abs_nonneg _
    positivity
  choose La hLa using fun a => hconv_a a err_a herra_pos
  have hScale710 : TendstoAtTopReal (fun L => ((torusSites L : ℝ)) ^ (-(7 : ℝ) / 10)) 0 := by
    have h0 := Proofs.sec_1_1_replacement_scale_tendsto_zero (-(13 : ℝ) / 120) (by norm_num)
    have hexp : 6 * (-(13 : ℝ) / 120) - (1 : ℝ) / 20 = -(7 : ℝ) / 10 := by norm_num
    intro δ' hδ'
    rcases h0 δ' hδ' with ⟨L₀, hL₀⟩
    exact ⟨L₀, fun L hL => by rw [← hexp]; exact hL₀ L hL⟩
  have hScale210 : TendstoAtTopReal (fun L => ((torusSites L : ℝ)) ^ (-(2 : ℝ) / 10)) 0 := by
    have h0 := Proofs.sec_1_1_replacement_scale_tendsto_zero (-(1 : ℝ) / 40) (by norm_num)
    have hexp : 6 * (-(1 : ℝ) / 40) - (1 : ℝ) / 20 = -(2 : ℝ) / 10 := by norm_num
    intro δ' hδ'
    rcases h0 δ' hδ' with ⟨L₀, hL₀⟩
    exact ⟨L₀, fun L hL => by rw [← hexp]; exact hL₀ L hL⟩
  rcases hScale710 (lam ^ 2 / 3) (by positivity) with ⟨L₄a, hL₄a⟩
  rcases hScale210 (1 / 2) (by norm_num) with ⟨L₄b, hL₄b⟩
  -- Measurability of `orderedDistinctSum` and `S1.orderedSum` for `O`: note `O` is continuous & compactly
  -- supported, so `O` is a uniform limit of `Q_m` (tensor products!), hence `orderedDistinctSum O` and
  -- `S1.orderedSum O` are pointwise limits of measurable functions -> measurable!
  have hmeas_S1_Q : ∀ (p : ℕ) (cp : Fin p → ℝ) (gp : Fin p → Fin k → ℝ → ℝ),
      (∀ a r, IsNonnegCompactCont (gp a r)) →
      (∀ a r u, u ∉ Set.Icc (-(R + 1)) (R + 1) → gp a r u = 0) →
      Measurable (fun ω : S1.Ω => S1.orderedSum k (fun x => ∑ a : Fin p, cp a * ∏ r : Fin k, gp a r (x r)) ω) := by
    intro p cp gp hgp_cc hgp_supp
    -- Express `S1.orderedSum k (∑ c_a ∏ g_a)` as `∑ c_a * S1.orderedSum k (∏ g_a)`!
    have hlin : (fun ω : S1.Ω => S1.orderedSum k (fun x => ∑ a : Fin p, cp a * ∏ r : Fin k, gp a r (x r)) ω) =
        fun ω => ∑ a : Fin p, cp a * S1.orderedSum k (fun x => ∏ r : Fin k, gp a r (x r)) ω := by
      funext ω
      rw [S1.orderedSum_eq_orderedSumIn k _ (R + 1) (by linarith) (fun x ⟨r₀, hr₀⟩ =>
        Finset.sum_eq_zero fun a _ => by rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (hgp_supp a r₀ _ hr₀), mul_zero]) ω]
      have hterm : ∀ a : Fin p, S1.orderedSum k (fun x => ∏ r : Fin k, gp a r (x r)) ω =
          S1.orderedSumIn (R + 1) (by linarith) k (fun x => ∏ r : Fin k, gp a r (x r)) ω := fun a =>
        S1.orderedSum_eq_orderedSumIn k _ (R + 1) (by linarith) (fun x ⟨r₀, hr₀⟩ =>
          Finset.prod_eq_zero (Finset.mem_univ r₀) (hgp_supp a r₀ _ hr₀)) ω
      simp_rw [hterm]
      unfold ConcreteSine1.orderedSumIn
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    rw [hlin]
    refine Finset.measurable_sum _ fun a _ => Measurable.const_mul ?_ (cp a)
    -- Use `hmeas_S1` pattern via `orderedDistinctSum_succ_recurrence` on `k`!
    -- Even simpler: prove a standalone small lemma right below? No, we can prove measurability of
    -- `S1.orderedSum k (∏ r, f r)` by induction on `k` right here in 10 lines!
    have hmeas_prod : ∀ {q : ℕ} (f : Fin q → ℝ → ℝ), (∀ r, IsNonnegCompactCont (f r)) →
        (∀ r u, u ∉ Set.Icc (-(R + 1)) (R + 1) → f r u = 0) →
        Measurable (fun ω : S1.Ω => S1.orderedSum q (fun x => ∏ r, f r (x r)) ω) := by
      intro q
      induction q with
      | zero =>
        intro f _ _
        have : (fun ω : S1.Ω => S1.orderedSum 0 (fun x => ∏ r, f r (x r)) ω) = fun _ => 1 := by
          funext ω; unfold ConcreteSine1.orderedSum
          haveI : Unique (Fin 0 ↪ {x : ℝ // x ∈ S1.pts ω}) :=
            { default := ⟨Fin.elim0, fun a => Fin.elim0 a⟩
              uniq := fun e => by ext r; exact Fin.elim0 r }
          rw [tsum_fintype]; simp
        rw [this]; exact measurable_const
      | succ q ihq =>
        intro f hf hsf
        have hrew : (fun ω : S1.Ω => S1.orderedSum (q + 1) (fun x => ∏ r, f r (x r)) ω) =
            fun ω => S1.orderedSum q (fun x => ∏ r, f r.castSucc (x r)) ω * S1.linearStat (f (Fin.last q)) ω -
              ∑ s : Fin q, S1.orderedSum q
                (fun x => ∏ r, if r = s then f s.castSucc (x r) * f (Fin.last q) (x r) else f r.castSucc (x r)) ω := by
          funext ω
          have hsp : ∀ {d : ℕ} (u : Fin d → ℝ → ℝ), (∀ r t, t ∉ Set.Icc (-(R + 1)) (R + 1) → u r t = 0) →
              ∀ x : Fin d → ℝ, (∃ r, x r ∉ Set.Icc (-(R + 1)) (R + 1)) → (∏ r, u r (x r)) = 0 :=
            fun u hu x ⟨r₀, hr₀⟩ => Finset.prod_eq_zero (Finset.mem_univ r₀) (hu r₀ _ hr₀)
          rw [S1.orderedSum_eq_orderedSumIn (q + 1) _ (R + 1) (by linarith) (hsp f hsf) ω,
              S1.orderedSum_eq_orderedSumIn q _ (R + 1) (by linarith) (hsp _ fun r => hsf r.castSucc) ω]
          have hm : ∀ s : Fin q, S1.orderedSum q
              (fun x => ∏ r, if r = s then f s.castSucc (x r) * f (Fin.last q) (x r) else f r.castSucc (x r)) ω =
              S1.orderedSumIn (R + 1) (by linarith) q
              (fun x => ∏ r, if r = s then f s.castSucc (x r) * f (Fin.last q) (x r) else f r.castSucc (x r)) ω :=
            fun s => S1.orderedSum_eq_orderedSumIn q _ (R + 1) (by linarith)
              (hsp (fun r t => if r = s then f s.castSucc t * f (Fin.last q) t else f r.castSucc t)
                fun r t ht => by split_ifs; rw [hsf s.castSucc t ht, zero_mul]; exact hsf r.castSucc t ht) ω
          simp_rw [hm]
          unfold ConcreteSine1.orderedSumIn
          set fin := (S1.pts_finite ω J_box).toFinset
          rw [orderedDistinctSum_succ_recurrence (fun x : {x : ℝ // x ∈ fin} => x.1) q f]
          have hl : (∑ i : {x : ℝ // x ∈ fin}, f (Fin.last q) i.1) = S1.linearStat (f (Fin.last q)) ω := by
            rw [S1.linearStat_eq_finset_sum _ (R + 1) (by linarith) (hsf (Fin.last q)) ω]
            exact Finset.sum_coe_sort fin (f (Fin.last q))
          rw [hl]
          congr 1
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun tup' _ =>
            Finset.prod_congr rfl fun r _ => by by_cases hrs : r = s <;> simp [hrs]
        rw [hrew]
        refine ((ihq (fun r => f r.castSucc) (fun r => hf r.castSucc) (fun r => hsf r.castSucc)).mul
          (S1.measurable_linearStat (f (Fin.last q)) (hf (Fin.last q)))).sub ?_
        refine Finset.measurable_sum _ fun s _ =>
          ihq (fun r u => if r = s then f s.castSucc u * f (Fin.last q) u else f r.castSucc u)
            (fun r => by
              by_cases hrs : r = s
              · simp only [hrs, ↓reduceIte]
                exact ⟨(hf s.castSucc).1.mul (hf (Fin.last q)).1, (hf s.castSucc).2.1.mul_right,
                  fun u => mul_nonneg ((hf s.castSucc).2.2 u) ((hf (Fin.last q)).2.2 u)⟩
              · simp only [hrs, ↓reduceIte]; exact hf r.castSucc)
            (fun r u hu => by split_ifs; rw [hsf s.castSucc u hu, zero_mul]; exact hsf r.castSucc u hu)
    exact hmeas_prod (gp a) (hgp_cc a) (hgp_supp a)
  -- Pointwise bound `|∑^{≠} O - ∑^{≠} Q| ≤ δ * (count J_box)_k` on ANY finite point set!
  have hcard_box : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (pts : ι → ℝ),
      (∑ tup : Fin k ↪ ι, ∏ r : Fin k, if pts (tup r) ∈ Set.Icc (-(R + 1)) (R + 1) then (1 : ℝ) else 0) =
      (fallingFactorial (Finset.univ.filter fun i : ι => pts i ∈ Set.Icc (-(R + 1)) (R + 1)).card k : ℝ) := by
    intro ι _ _ pts
    set S := Finset.univ.filter fun i : ι => pts i ∈ Set.Icc (-(R + 1)) (R + 1)
    have hprod_ite : ∀ tup : Fin k ↪ ι,
        (∏ r : Fin k, if pts (tup r) ∈ Set.Icc (-(R + 1)) (R + 1) then (1 : ℝ) else 0) =
        if ∀ r : Fin k, tup r ∈ S then (1 : ℝ) else 0 := fun tup => by
      by_cases hall : ∀ r : Fin k, tup r ∈ S
      · rw [if_pos hall]
        refine Finset.prod_eq_one fun r _ => ?_
        have hmem : pts (tup r) ∈ Set.Icc (-(R + 1)) (R + 1) := (Finset.mem_filter.mp (hall r)).2
        rw [if_pos hmem]
      · rw [if_neg hall]
        push Not at hall
        rcases hall with ⟨r₀, hr₀⟩
        have hnot : pts (tup r₀) ∉ Set.Icc (-(R + 1)) (R + 1) := by
          intro hm; exact hr₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
        exact Finset.prod_eq_zero (Finset.mem_univ r₀) (if_neg hnot)
    simp_rw [hprod_ite]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard_eq : (Finset.univ.filter fun tup : Fin k ↪ ι => ∀ r : Fin k, tup r ∈ S).card =
        fallingFactorial S.card k := by
      let e : {tup : Fin k ↪ ι // ∀ r : Fin k, tup r ∈ S} ≃ (Fin k ↪ {i : ι // i ∈ S}) :=
        { toFun := fun ⟨tup, ht⟩ =>
            ⟨fun r => ⟨tup r, ht r⟩, fun a b hab => tup.injective (congrArg Subtype.val hab)⟩
          invFun := fun tup' =>
            ⟨⟨fun r => (tup' r).1, fun a b hab => tup'.injective (Subtype.ext hab)⟩, fun r => (tup' r).2⟩
          left_inv := fun ⟨tup, _⟩ => by ext r; rfl
          right_inv := fun tup' => by ext r; rfl }
      have h1 : (Finset.univ.filter fun tup : Fin k ↪ ι => ∀ r : Fin k, tup r ∈ S).card =
          Fintype.card {tup : Fin k ↪ ι // ∀ r : Fin k, tup r ∈ S} :=
        (Fintype.card_subtype _).symm
      rw [h1, Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
      rfl
    exact_mod_cast hcard_eq
  -- `S1` approximation error `|S1.factMom k O - ∑ a, c a * S1.factMom k (∏ g_a)| ≤ δ * B_k = ε / 3`:
  have hS1_fact_int := (S1.factorial_bound J_box k hk).1
  have hS1_fact_le := (S1.factorial_bound J_box k hk).2
  have hS1_O_meas : Measurable (fun ω : S1.Ω => S1.orderedSum k O ω) := by
    have hex_Qn : ∀ m : ℕ, ∃ (np : ℕ) (cp : Fin np → ℝ) (gp : Fin np → Fin k → ℝ → ℝ),
        (∀ a r, IsNonnegCompactCont (gp a r)) ∧
        (∀ a r u, u ∉ Set.Icc (-(R + 1)) (R + 1) → gp a r u = 0) ∧
        ∀ x : Fin k → ℝ,
          |O x - ∑ a : Fin np, cp a * ∏ r : Fin k, gp a r (x r)| ≤
            ((m : ℝ) + 1)⁻¹ * ∏ r : Fin k, (if x r ∈ Set.Icc (-(R + 1)) (R + 1) then (1 : ℝ) else 0) :=
      fun m => approx_compactContK_by_tensor_products k O hO R hR_pos hsuppO (((m : ℝ) + 1)⁻¹) (by positivity)
    choose np cp gp hgp_cc hgp_supp hgp_approx using hex_Qn
    refine measurable_of_tendsto_metrizable (fun m => hmeas_S1_Q (np m) (cp m) (gp m) (hgp_cc m) (hgp_supp m))
      (tendsto_pi_nhds.mpr fun ω => ?_)
    rw [Metric.tendsto_atTop]
    intro η hη
    set M_ω : ℝ := (fallingFactorial (S1.count ω J_box) k : ℝ)
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (M_ω / η)
    refine ⟨m₀, fun m hm => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    rw [S1.orderedSum_eq_orderedSumIn k O (R + 1) (by linarith) hO_supp1 ω,
        S1.orderedSum_eq_orderedSumIn k _ (R + 1) (by linarith) (fun x ⟨r₀, hr₀⟩ =>
          Finset.sum_eq_zero fun a _ => by rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (hgp_supp m a r₀ _ hr₀), mul_zero]) ω]
    unfold ConcreteSine1.orderedSumIn
    rw [← Finset.sum_sub_distrib]
    set fin := (S1.pts_finite ω J_box).toFinset
    have hle : |∑ tup : Fin k ↪ {x : ℝ // x ∈ fin},
          (O (fun r => (tup r).1) - ∑ a : Fin (np m), cp m a * ∏ r : Fin k, gp m a r (tup r).1)| ≤
        ((m : ℝ) + 1)⁻¹ * M_ω := by
      calc _ ≤ ∑ tup : Fin k ↪ {x : ℝ // x ∈ fin},
              |O (fun r => (tup r).1) - ∑ a : Fin (np m), cp m a * ∏ r : Fin k, gp m a r (tup r).1| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ tup : Fin k ↪ {x : ℝ // x ∈ fin},
              ((m : ℝ) + 1)⁻¹ * ∏ r : Fin k, (if (tup r).1 ∈ Set.Icc (-(R + 1)) (R + 1) then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun tup _ => hgp_approx m _
        _ = ((m : ℝ) + 1)⁻¹ * ∑ tup : Fin k ↪ {x : ℝ // x ∈ fin},
              ∏ r : Fin k, (if (tup r).1 ∈ Set.Icc (-(R + 1)) (R + 1) then (1 : ℝ) else 0) :=
            (Finset.mul_sum _ _ _).symm
        _ = ((m : ℝ) + 1)⁻¹ * M_ω := by
            congr 1
            have hcb := hcard_box (fun x : {x : ℝ // x ∈ fin} => x.1)
            convert hcb using 1
            have hall : (Finset.univ.filter fun i : {x : ℝ // x ∈ fin} => i.1 ∈ Set.Icc (-(R + 1)) (R + 1)) =
                Finset.univ := by
              ext ⟨x, hx⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hmem := ((S1.pts_finite ω J_box).mem_toFinset.mp hx).2
              simpa [J_box, BoundedInterval.mkIcc, BoundedInterval.toSet] using hmem
            rw [hall, Finset.card_univ, Fintype.card_coe]; rfl
    have hlt : ((m : ℝ) + 1)⁻¹ * M_ω < η := by
      have hm_gt : M_ω / η < (m : ℝ) + 1 := by
        have : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        linarith
      rw [div_lt_iff₀ hη] at hm_gt
      rw [inv_mul_eq_div, div_lt_iff₀ (by positivity)]
      linarith
    exact lt_of_le_of_lt hle hlt
  have hS1_O_int : Integrable (fun ω => S1.orderedSum k O ω) S1.prob := by
    obtain ⟨M_O, hMO_nn, hMO⟩ : ∃ M_O : ℝ, 0 ≤ M_O ∧ ∀ x, |O x| ≤ M_O := by
      let K : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k => Set.Icc (-R) R
      have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
      have hne : K.Nonempty := ⟨fun _ => 0, fun _ _ => ⟨by linarith, by linarith⟩⟩
      obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hne hO.1.abs.continuousOn
      refine ⟨|O x₀|, abs_nonneg _, fun x => ?_⟩
      by_cases hx : x ∈ K
      · exact hx₀ hx
      · have hex : ∃ r, x r ∉ Set.Icc (-R) R := by
          by_contra hall; push Not at hall; exact hx fun r _ => hall r
        rw [hsuppO x hex, abs_zero]; exact abs_nonneg _
    refine (hS1_fact_int.const_mul M_O).mono' hS1_O_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, S1.orderedSum_eq_orderedSumIn k O (R + 1) (by linarith) hO_supp1 ω]
    unfold ConcreteSine1.orderedSumIn
    set fin := (S1.pts_finite ω J_box).toFinset
    calc |∑ tup : Fin k ↪ {x : ℝ // x ∈ fin}, O (fun r => (tup r).1)|
        ≤ ∑ tup : Fin k ↪ {x : ℝ // x ∈ fin}, |O (fun r => (tup r).1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _tup : Fin k ↪ {x : ℝ // x ∈ fin}, M_O := Finset.sum_le_sum fun tup _ => hMO _
      _ = M_O * (fallingFactorial (S1.count ω J_box) k : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
              Fintype.card_coe, nsmul_eq_mul, mul_comm]; rfl
  have hS1_g_int : ∀ a : Fin n, Integrable (fun ω => S1.orderedSum k (fun x => ∏ r : Fin k, g a r (x r)) ω) S1.prob := by
    intro a
    have hM_a : ∃ Ma : ℝ, 0 ≤ Ma ∧ ∀ x : Fin k → ℝ, |∏ r : Fin k, g a r (x r)| ≤ Ma := by
      let K : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k => Set.Icc (-(R + 1)) (R + 1)
      have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
      have hne : K.Nonempty := ⟨fun _ => 0, fun _ _ => ⟨by linarith, by linarith⟩⟩
      have hcont : Continuous (fun x : Fin k → ℝ => |∏ r : Fin k, g a r (x r)|) :=
        (continuous_finset_prod _ fun r _ => (hg_cc a r).1.comp (continuous_apply r)).abs
      obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hne hcont.continuousOn
      refine ⟨|∏ r : Fin k, g a r (x₀ r)|, abs_nonneg _, fun x => ?_⟩
      by_cases hx : x ∈ K
      · exact hx₀ hx
      · have hex : ∃ r, x r ∉ Set.Icc (-(R + 1)) (R + 1) := by
          by_contra hall; push Not at hall; exact hx fun r _ => hall r
        rcases hex with ⟨r₀, hr₀⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (hg_supp a r₀ _ hr₀), abs_zero]; exact abs_nonneg _
    rcases hM_a with ⟨Ma, hMa_nn, hMa⟩
    have hmeas_a : Measurable (fun ω => S1.orderedSum k (fun x => ∏ r : Fin k, g a r (x r)) ω) := by
      have h1 := hmeas_S1_Q 1 (fun _ => 1) (fun _ => g a) (fun _ => hg_cc a) (fun _ => hg_supp a)
      simpa using h1
    refine (hS1_fact_int.const_mul Ma).mono' hmeas_a.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, S1.orderedSum_eq_orderedSumIn k _ (R + 1) (by linarith)
      (fun x ⟨r₀, hr₀⟩ => Finset.prod_eq_zero (Finset.mem_univ r₀) (hg_supp a r₀ _ hr₀)) ω]
    unfold ConcreteSine1.orderedSumIn
    set fin := (S1.pts_finite ω J_box).toFinset
    calc |∑ tup : Fin k ↪ {x : ℝ // x ∈ fin}, ∏ r : Fin k, g a r (tup r).1|
        ≤ ∑ tup : Fin k ↪ {x : ℝ // x ∈ fin}, |∏ r : Fin k, g a r (tup r).1| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _tup : Fin k ↪ {x : ℝ // x ∈ fin}, Ma := Finset.sum_le_sum fun tup _ => hMa _
      _ = Ma * (fallingFactorial (S1.count ω J_box) k : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
              Fintype.card_coe, nsmul_eq_mul, mul_comm]; rfl
  have hS1_Q_err :
      |S1.factMom k O - ∑ a : Fin n, c a * S1.factMom k (fun x => ∏ r : Fin k, g a r (x r))| ≤ ε / 3 := by
    unfold ConcreteSine1.factMom
    have hsum_int : (∑ a : Fin n, c a * ∫ ω, S1.orderedSum k (fun x => ∏ r : Fin k, g a r (x r)) ω ∂S1.prob) =
        ∫ ω, S1.orderedSum k Q ω ∂S1.prob := by
      have hrew : ∀ ω : S1.Ω, S1.orderedSum k Q ω =
          ∑ a : Fin n, c a * S1.orderedSum k (fun x => ∏ r : Fin k, g a r (x r)) ω := fun ω => by
        rw [S1.orderedSum_eq_orderedSumIn k Q (R + 1) (by linarith) hQ_supp ω]
        have ht : ∀ a : Fin n, S1.orderedSum k (fun x => ∏ r : Fin k, g a r (x r)) ω =
            S1.orderedSumIn (R + 1) (by linarith) k (fun x => ∏ r : Fin k, g a r (x r)) ω := fun a =>
          S1.orderedSum_eq_orderedSumIn k _ (R + 1) (by linarith)
            (fun x ⟨r₀, hr₀⟩ => Finset.prod_eq_zero (Finset.mem_univ r₀) (hg_supp a r₀ _ hr₀)) ω
        simp_rw [ht]; unfold ConcreteSine1.orderedSumIn Q
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      simp_rw [hrew]
      rw [MeasureTheory.integral_finset_sum _ fun a _ => (hS1_g_int a).const_mul (c a)]
      exact Finset.sum_congr rfl fun a _ => (MeasureTheory.integral_const_mul _ _).symm
    have hS1_Q_int : Integrable (fun ω => S1.orderedSum k Q ω) S1.prob := by
      have hrew : (fun ω => S1.orderedSum k Q ω) =
          fun ω => ∑ a : Fin n, c a * S1.orderedSum k (fun x => ∏ r : Fin k, g a r (x r)) ω := by
        funext ω
        rw [S1.orderedSum_eq_orderedSumIn k Q (R + 1) (by linarith) hQ_supp ω]
        have ht : ∀ a : Fin n, S1.orderedSum k (fun x => ∏ r : Fin k, g a r (x r)) ω =
            S1.orderedSumIn (R + 1) (by linarith) k (fun x => ∏ r : Fin k, g a r (x r)) ω := fun a =>
          S1.orderedSum_eq_orderedSumIn k _ (R + 1) (by linarith)
            (fun x ⟨r₀, hr₀⟩ => Finset.prod_eq_zero (Finset.mem_univ r₀) (hg_supp a r₀ _ hr₀)) ω
        simp_rw [ht]; unfold ConcreteSine1.orderedSumIn Q
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      rw [hrew]
      exact integrable_finset_sum _ fun a _ => (hS1_g_int a).const_mul (c a)
    rw [hsum_int, ← MeasureTheory.integral_sub hS1_O_int hS1_Q_int]
    calc |∫ ω, (S1.orderedSum k O ω - S1.orderedSum k Q ω) ∂S1.prob|
        ≤ ∫ ω, |S1.orderedSum k O ω - S1.orderedSum k Q ω| ∂S1.prob := by
          simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
            (fun ω => S1.orderedSum k O ω - S1.orderedSum k Q ω)
      _ ≤ ∫ ω, δ * (fallingFactorial (S1.count ω J_box) k : ℝ) ∂S1.prob := by
          refine MeasureTheory.integral_mono (hS1_O_int.sub hS1_Q_int).abs (hS1_fact_int.const_mul δ) fun ω => ?_
          rw [S1.orderedSum_eq_orderedSumIn k O (R + 1) (by linarith) hO_supp1 ω,
              S1.orderedSum_eq_orderedSumIn k Q (R + 1) (by linarith) hQ_supp ω]
          unfold ConcreteSine1.orderedSumIn
          rw [← Finset.sum_sub_distrib]
          set fin := (S1.pts_finite ω J_box).toFinset
          calc _ ≤ ∑ tup : Fin k ↪ {x : ℝ // x ∈ fin}, |O (fun r => (tup r).1) - Q (fun r => (tup r).1)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ tup : Fin k ↪ {x : ℝ // x ∈ fin},
                  δ * ∏ r : Fin k, (if (tup r).1 ∈ Set.Icc (-(R + 1)) (R + 1) then (1 : ℝ) else 0) :=
                Finset.sum_le_sum fun tup _ => hQ_approx _
            _ = δ * (fallingFactorial (S1.count ω J_box) k : ℝ) := by
                rw [← Finset.mul_sum]
                congr 1
                have hcb := hcard_box (fun x : {x : ℝ // x ∈ fin} => x.1)
                convert hcb using 1
                have hall : (Finset.univ.filter fun i : {x : ℝ // x ∈ fin} => i.1 ∈ Set.Icc (-(R + 1)) (R + 1)) =
                    Finset.univ := by
                  ext ⟨x, hx⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  have hmem := ((S1.pts_finite ω J_box).mem_toFinset.mp hx).2
                  simpa [J_box, BoundedInterval.mkIcc, BoundedInterval.toSet] using hmem
                rw [hall, Finset.card_univ, Fintype.card_coe]; rfl
      _ = δ * ∫ ω, (fallingFactorial (S1.count ω J_box) k : ℝ) ∂S1.prob := MeasureTheory.integral_const_mul _ _
      _ ≤ δ * B_k := by
          refine mul_le_mul_of_nonneg_left ?_ hδ_pos.le
          have h1 : S1.C_S1 ≤ C_max := le_max_right _ _
          exact le_trans hS1_fact_le (pow_le_pow_left₀ (mul_nonneg S1.hC_S1_pos.le hJlen_pos.le)
            (mul_le_mul_of_nonneg_right h1 hJlen_pos.le) k)
      _ = ε / 3 := by simp only [δ]; field_simp [ne_of_gt hBk_pos]
  -- Now finish for all `L ≥ max 1 (max (univ.sup La) (max L4a L4b))`!
  refine ⟨max 1 (max (Finset.univ.sup La) (max L₄a L₄b)), fun L hL => ?_⟩
  have hL_ge1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hL_ne : L ≠ 0 := by omega
  have : NeZero L := ⟨hL_ne⟩
  have : IsProbabilityMeasure (uniformProductLaw L lam) := isProbabilityMeasure_uniformProductLaw L lam hlam0
  have hL_sup : Finset.univ.sup La ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_4a : L₄a ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  have hL_4b : L₄b ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  have hNpos : (0 : ℝ) < (torusSites L : ℝ) := by
    have : 0 < torusSites L := by simp only [torusSites]; positivity
    exact_mod_cast this
  have hscale : HasValidComparisonScale L lam := by
    refine ⟨hL_ge1, ?_, ?_⟩
    · have h4a := hL₄a L hL_4a
      rw [sub_zero, abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at h4a
      exact le_of_lt h4a
    · have h4b := hL₄b L hL_4b
      rw [sub_zero, abs_of_nonneg (Real.rpow_nonneg hNpos.le _)] at h4b
      have hmul : ((torusSites L : ℝ)) ^ (-(9 : ℝ) / 10) =
          ((torusSites L : ℝ)) ^ (-(7 : ℝ) / 10) * ((torusSites L : ℝ)) ^ (-(2 : ℝ) / 10) := by
        rw [← Real.rpow_add hNpos]; congr 1; norm_num
      rw [hmul]
      nlinarith [Real.rpow_nonneg hNpos.le (-(7 : ℝ) / 10)]
  set J_cut := residualIndexSeq lam L
  have hJ_cut : IsResidualScale (torusSites L) lam J_cut := isResidualScale_residualIndexSeq hlam0 L hscale
  set μ := uniformProductLaw L lam
  have hunif_eq : μ = comparisonProductLaw L (.mixed ∅) lam J_cut := by
    unfold μ uniformProductLaw comparisonProductLaw; congr 1
  -- Measurability & integrability of `orderedDistinctSum L E rhoE k O` and `Q` under `μ`!
  have hmeas_unif_prod : ∀ {q : ℕ} (f : Fin q → ℝ → ℝ), (∀ r, IsNonnegCompactCont (f r)) →
      Measurable (fun V : Torus3 L → ℝ => orderedDistinctSum L E rhoE q (fun x => ∏ r, f r (x r)) V) := by
    intro q
    induction q with
    | zero =>
      intro f _
      have : (fun V : Torus3 L → ℝ => orderedDistinctSum L E rhoE 0 (fun x => ∏ r, f r (x r)) V) = fun _ => 1 := by
        funext V; unfold orderedDistinctSum
        haveI : Unique (Fin 0 ↪ Torus3 L) :=
          { default := ⟨Fin.elim0, fun a => Fin.elim0 a⟩
            uniq := fun e => Function.Embedding.ext fun r => Fin.elim0 r }
        simp
      rw [this]; exact measurable_const
    | succ q ihq =>
      intro f hf
      have hrew : (fun V : Torus3 L → ℝ => orderedDistinctSum L E rhoE (q + 1) (fun x => ∏ r, f r (x r)) V) =
          fun V => orderedDistinctSum L E rhoE q (fun x => ∏ r, f r.castSucc (x r)) V *
            (∑ i : Torus3 L, f (Fin.last q) (unfoldedEigenvalues L E rhoE V i)) -
            ∑ s : Fin q, orderedDistinctSum L E rhoE q
              (fun x => ∏ r, if r = s then f s.castSucc (x r) * f (Fin.last q) (x r) else f r.castSucc (x r)) V := by
        funext V; unfold orderedDistinctSum
        rw [orderedDistinctSum_succ_recurrence (unfoldedEigenvalues L E rhoE V) q f]
        congr 1
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun tup' _ =>
          Finset.prod_congr rfl fun r _ => by by_cases hrs : r = s <;> simp [hrs]
      rw [hrew]
      refine ((ihq (fun r => f r.castSucc) (fun r => hf r.castSucc)).mul
        (measurable_sum_unfolded_cont L E rhoE hrho_pos (f (Fin.last q)) (hf (Fin.last q)).1 (hf (Fin.last q)).2.2)).sub ?_
      refine Finset.measurable_sum _ fun s _ =>
        ihq (fun r u => if r = s then f s.castSucc u * f (Fin.last q) u else f r.castSucc u) fun r => by
          by_cases hrs : r = s
          · simp only [hrs, ↓reduceIte]
            exact ⟨(hf s.castSucc).1.mul (hf (Fin.last q)).1, (hf s.castSucc).2.1.mul_right,
              fun u => mul_nonneg ((hf s.castSucc).2.2 u) ((hf (Fin.last q)).2.2 u)⟩
          · simp only [hrs, ↓reduceIte]; exact hf r.castSucc
  have hUnif_O_meas : Measurable (fun V : Torus3 L → ℝ => orderedDistinctSum L E rhoE k O V) := by
    have hex_Qn : ∀ m : ℕ, ∃ (np : ℕ) (cp : Fin np → ℝ) (gp : Fin np → Fin k → ℝ → ℝ),
        (∀ a r, IsNonnegCompactCont (gp a r)) ∧
        (∀ a r u, u ∉ Set.Icc (-(R + 1)) (R + 1) → gp a r u = 0) ∧
        ∀ x : Fin k → ℝ,
          |O x - ∑ a : Fin np, cp a * ∏ r : Fin k, gp a r (x r)| ≤
            ((m : ℝ) + 1)⁻¹ * ∏ r : Fin k, (if x r ∈ Set.Icc (-(R + 1)) (R + 1) then (1 : ℝ) else 0) :=
      fun m => approx_compactContK_by_tensor_products k O hO R hR_pos hsuppO (((m : ℝ) + 1)⁻¹) (by positivity)
    choose np cp gp hgp_cc hgp_supp hgp_approx using hex_Qn
    have hmeas_m : ∀ m : ℕ, Measurable (fun V : Torus3 L → ℝ =>
        orderedDistinctSum L E rhoE k (fun x => ∑ a : Fin (np m), cp m a * ∏ r : Fin k, gp m a r (x r)) V) := fun m => by
      have hlin : (fun V : Torus3 L → ℝ =>
          orderedDistinctSum L E rhoE k (fun x => ∑ a : Fin (np m), cp m a * ∏ r : Fin k, gp m a r (x r)) V) =
          fun V => ∑ a : Fin (np m), cp m a * orderedDistinctSum L E rhoE k (fun x => ∏ r : Fin k, gp m a r (x r)) V := by
        funext V; unfold orderedDistinctSum
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      rw [hlin]
      exact Finset.measurable_sum _ fun a _ => (hmeas_unif_prod (gp m a) (hgp_cc m a)).const_mul _
    refine measurable_of_tendsto_metrizable hmeas_m (tendsto_pi_nhds.mpr fun V => ?_)
    rw [Metric.tendsto_atTop]
    intro η hη
    set M_V : ℝ := (Fintype.card (Fin k ↪ Torus3 L) : ℝ)
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (M_V / η)
    refine ⟨m₀, fun m hm => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    unfold orderedDistinctSum
    rw [← Finset.sum_sub_distrib]
    have hle : |∑ tup : Fin k ↪ Torus3 L, (O (fun r => unfoldedEigenvalues L E rhoE V (tup r)) -
          ∑ a : Fin (np m), cp m a * ∏ r : Fin k, gp m a r (unfoldedEigenvalues L E rhoE V (tup r)))| ≤
        ((m : ℝ) + 1)⁻¹ * M_V := by
      calc _ ≤ ∑ tup : Fin k ↪ Torus3 L, |O _ - ∑ a : Fin (np m), cp m a * ∏ r : Fin k, gp m a r _| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _tup : Fin k ↪ Torus3 L, ((m : ℝ) + 1)⁻¹ := Finset.sum_le_sum fun tup _ => by
            have h1 := hgp_approx m (fun r => unfoldedEigenvalues L E rhoE V (tup r))
            have h2 : (∏ r : Fin k, if unfoldedEigenvalues L E rhoE V (tup r) ∈ Set.Icc (-(R + 1)) (R + 1) then (1 : ℝ) else 0) ≤ 1 :=
              finset_prod_le_one (fun r _ => by split_ifs <;> norm_num) (fun r _ => by split_ifs <;> norm_num)
            nlinarith [show (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ by positivity]
        _ = ((m : ℝ) + 1)⁻¹ * M_V := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    have hlt : ((m : ℝ) + 1)⁻¹ * M_V < η := by
      have hm_gt : M_V / η < (m : ℝ) + 1 := by
        have : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        linarith
      rw [div_lt_iff₀ hη] at hm_gt
      rw [inv_mul_eq_div, div_lt_iff₀ (by positivity)]
      linarith
    exact lt_of_le_of_lt hle hlt
  have hUnif_fact_int : Integrable (fun V => (fallingFactorial (unfoldedMinorCount L Finset.univ E rhoE J_box V) k : ℝ)) μ := by
    rw [hunif_eq]
    exact integrable_fallingFactorial_unfoldedMinorCount L (.mixed ∅) Finset.univ lam E rhoE J_cut hlam0 hrho_pos J_box k
  have hUnif_fact_le : (∫ V, (fallingFactorial (unfoldedMinorCount L Finset.univ E rhoE J_box V) k : ℝ) ∂μ) ≤ B_k := by
    rw [hunif_eq]
    have h61 := (concrete_lem_6_1_factorial_counts L (.mixed ∅) lam E rhoE J_cut hlam0 hscale hJ_cut trivial
      hrho_pos J_box k Finset.univ).2
    have h1 : C_u ≤ C_max := le_max_left _ _
    exact le_trans h61 (by dsimp only [B_k]; gcongr)
  -- Integrability of `orderedDistinctSum O` and each `g a` under `μ` (both bounded on finite torus)!
  have hUnif_O_int : Integrable (fun V => orderedDistinctSum L E rhoE k O V) μ := by
    obtain ⟨M_O, hMO_nn, hMO⟩ : ∃ M_O : ℝ, 0 ≤ M_O ∧ ∀ x, |O x| ≤ M_O := by
      let K : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k => Set.Icc (-R) R
      have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
      obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn ⟨fun _ => 0, fun _ _ => ⟨by linarith, by linarith⟩⟩ hO.1.abs.continuousOn
      refine ⟨|O x₀|, abs_nonneg _, fun x => ?_⟩
      by_cases hx : x ∈ K
      · exact hx₀ hx
      · have hex : ∃ r, x r ∉ Set.Icc (-R) R := by by_contra hall; push Not at hall; exact hx fun r _ => hall r
        rw [hsuppO x hex, abs_zero]; exact abs_nonneg _
    refine Integrable.of_bound hUnif_O_meas.aestronglyMeasurable
      ((Fintype.card (Fin k ↪ Torus3 L) : ℝ) * M_O) (Filter.Eventually.of_forall fun V => ?_)
    rw [Real.norm_eq_abs]; unfold orderedDistinctSum
    calc |∑ tup : Fin k ↪ Torus3 L, O _| ≤ ∑ tup : Fin k ↪ Torus3 L, |O _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _tup : Fin k ↪ Torus3 L, M_O := Finset.sum_le_sum fun tup _ => hMO _
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hUnif_g_int : ∀ a : Fin n, Integrable (fun V =>
      orderedDistinctSum L E rhoE k (fun x => ∏ r : Fin k, g a r (x r)) V) μ := by
    intro a
    let K : Set (Fin k → ℝ) := Set.univ.pi fun _ : Fin k => Set.Icc (-(R + 1)) (R + 1)
    have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
    have hcont : Continuous (fun x : Fin k → ℝ => |∏ r : Fin k, g a r (x r)|) :=
      (continuous_finset_prod _ fun r _ => (hg_cc a r).1.comp (continuous_apply r)).abs
    obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn ⟨fun _ => 0, fun _ _ => ⟨by linarith, by linarith⟩⟩ hcont.continuousOn
    set Ma := |∏ r : Fin k, g a r (x₀ r)|
    refine Integrable.of_bound (hmeas_unif_prod (g a) (hg_cc a)).aestronglyMeasurable
      ((Fintype.card (Fin k ↪ Torus3 L) : ℝ) * Ma) (Filter.Eventually.of_forall fun V => ?_)
    rw [Real.norm_eq_abs]; unfold orderedDistinctSum
    calc |∑ tup : Fin k ↪ Torus3 L, ∏ r : Fin k, g a r _|
        ≤ ∑ tup : Fin k ↪ Torus3 L, |∏ r : Fin k, g a r _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _tup : Fin k ↪ Torus3 L, Ma := Finset.sum_le_sum fun tup _ => by
          by_cases hx : (fun r => unfoldedEigenvalues L E rhoE V (tup r)) ∈ K
          · exact hx₀ hx
          · have hex : ∃ r, unfoldedEigenvalues L E rhoE V (tup r) ∉ Set.Icc (-(R + 1)) (R + 1) := by
              by_contra hall; push Not at hall; exact hx fun r _ => hall r
            rcases hex with ⟨r₀, hr₀⟩
            rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (hg_supp a r₀ _ hr₀), abs_zero]; exact abs_nonneg _
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- `uniformProductLaw` approximation error `|𝔼_μ[∑^{≠} O] - ∑ a, c a * 𝔼_μ[∑^{≠} ∏ g_a]| ≤ ε / 3`:
  have hUnif_Q_err :
      |concreteExpectedFactMom L μ E rhoE k O -
        ∑ a : Fin n, c a * concreteExpectedFactMom L μ E rhoE k (fun x => ∏ r : Fin k, g a r (x r))| ≤ ε / 3 := by
    unfold concreteExpectedFactMom
    have hQ_lin : ∀ V : Torus3 L → ℝ, orderedDistinctSum L E rhoE k Q V =
        ∑ a : Fin n, c a * orderedDistinctSum L E rhoE k (fun x => ∏ r : Fin k, g a r (x r)) V := fun V => by
      unfold orderedDistinctSum Q
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    have hUnif_Q_int : Integrable (fun V => orderedDistinctSum L E rhoE k Q V) μ := by
      simp_rw [hQ_lin]
      exact integrable_finset_sum _ fun a _ => (hUnif_g_int a).const_mul (c a)
    have hsum_int : (∑ a : Fin n, c a * ∫ V, orderedDistinctSum L E rhoE k (fun x => ∏ r : Fin k, g a r (x r)) V ∂μ) =
        ∫ V, orderedDistinctSum L E rhoE k Q V ∂μ := by
      simp_rw [hQ_lin]
      rw [MeasureTheory.integral_finset_sum _ fun a _ => (hUnif_g_int a).const_mul (c a)]
      exact Finset.sum_congr rfl fun a _ => (MeasureTheory.integral_const_mul _ _).symm
    rw [hsum_int, ← MeasureTheory.integral_sub hUnif_O_int hUnif_Q_int]
    calc |∫ V, (orderedDistinctSum L E rhoE k O V - orderedDistinctSum L E rhoE k Q V) ∂μ|
        ≤ ∫ V, |orderedDistinctSum L E rhoE k O V - orderedDistinctSum L E rhoE k Q V| ∂μ := by
          simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
            (fun V => orderedDistinctSum L E rhoE k O V - orderedDistinctSum L E rhoE k Q V)
      _ ≤ ∫ V, δ * (fallingFactorial (unfoldedMinorCount L Finset.univ E rhoE J_box V) k : ℝ) ∂μ := by
          refine MeasureTheory.integral_mono (hUnif_O_int.sub hUnif_Q_int).abs (hUnif_fact_int.const_mul δ) fun V => ?_
          unfold orderedDistinctSum
          rw [← Finset.sum_sub_distrib]
          calc _ ≤ ∑ tup : Fin k ↪ Torus3 L, |O (fun r => unfoldedEigenvalues L E rhoE V (tup r)) -
                  Q (fun r => unfoldedEigenvalues L E rhoE V (tup r))| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ tup : Fin k ↪ Torus3 L,
                  δ * ∏ r : Fin k, (if unfoldedEigenvalues L E rhoE V (tup r) ∈ Set.Icc (-(R + 1)) (R + 1) then (1 : ℝ) else 0) :=
                Finset.sum_le_sum fun tup _ => hQ_approx _
            _ = δ * (fallingFactorial (unfoldedMinorCount L Finset.univ E rhoE J_box V) k : ℝ) := by
                rw [← Finset.mul_sum]
                congr 1
                have hcb := hcard_box (unfoldedEigenvalues L E rhoE V)
                convert hcb using 1
                congr 2
                have hset_eq : (Finset.univ.filter fun i : Torus3 L =>
                    unfoldedEigenvalues L E rhoE V i ∈ Set.Icc (-(R + 1)) (R + 1)) =
                    (Finset.univ.filter fun i : Torus3 L => unfoldedEigenvalues L E rhoE V i ∈ J_box.toSet) := by
                  ext i; simp [J_box, BoundedInterval.mkIcc, BoundedInterval.toSet]
                rw [hset_eq]
                exact (card_unfoldedEigenvalues_eq_unfoldedMinorCount L V E rhoE J_box).symm
      _ = δ * ∫ V, (fallingFactorial (unfoldedMinorCount L Finset.univ E rhoE J_box V) k : ℝ) ∂μ :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ δ * B_k := mul_le_mul_of_nonneg_left hUnif_fact_le hδ_pos.le
      _ = ε / 3 := by simp only [δ]; field_simp [ne_of_gt hBk_pos]
  -- Tensor-sum comparison error `< ε / 3`:
  have hQ_conv_err :
      |(∑ a : Fin n, c a * concreteExpectedFactMom L μ E rhoE k (fun x => ∏ r : Fin k, g a r (x r))) -
       (∑ a : Fin n, c a * S1.factMom k (fun x => ∏ r : Fin k, g a r (x r)))| < ε / 3 := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ a : Fin n, |c a * concreteExpectedFactMom L μ E rhoE k (fun x => ∏ r : Fin k, g a r (x r)) -
              c a * S1.factMom k (fun x => ∏ r : Fin k, g a r (x r))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin n, |c a| * err_a := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [← mul_sub, abs_mul]
          have ha := hLa a L (le_trans (Finset.le_sup (f := La) (Finset.mem_univ a)) hL_sup)
          simp only [hL_ne, ↓reduceDIte] at ha
          exact mul_le_mul_of_nonneg_left (le_of_lt ha) (abs_nonneg _)
      _ = (∑ a : Fin n, |c a|) * err_a := (Finset.sum_mul _ _ _).symm
      _ < ε / 3 := by
          simp only [err_a]
          have hsum_nn : 0 ≤ ∑ a : Fin n, |c a| := Finset.sum_nonneg fun a _ => abs_nonneg _
          have hden : 0 < 3 * ((n : ℝ) * (1 + ∑ a : Fin n, |c a|) + 1) := by positivity
          rw [show (∑ a : Fin n, |c a|) * (ε / (3 * ((n : ℝ) * (1 + ∑ a : Fin n, |c a|) + 1))) =
              (ε * (∑ a : Fin n, |c a|)) / (3 * ((n : ℝ) * (1 + ∑ a : Fin n, |c a|) + 1)) by ring]
          rw [div_lt_iff₀ hden]
          by_cases hn0 : n = 0
          · subst hn0; simp at hsum_nn ⊢; linarith
          · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
            have hlt_inner : (∑ a : Fin n, |c a|) < (n : ℝ) * (1 + ∑ a : Fin n, |c a|) + 1 := by
              nlinarith
            have hmul := mul_lt_mul_of_pos_left hlt_inner hε
            linarith
  dsimp only [concreteUnifFactMom]
  simp only [hL_ne, ↓reduceDIte]
  set x1 := concreteExpectedFactMom L μ E rhoE k O
  set x2 := ∑ a : Fin n, c a * concreteExpectedFactMom L μ E rhoE k (fun x => ∏ r : Fin k, g a r (x r))
  set x3 := ∑ a : Fin n, c a * S1.factMom k (fun x => ∏ r : Fin k, g a r (x r))
  set x4 := S1.factMom k O
  have htri : |x1 - x4| ≤ |x1 - x2| + |x2 - x3| + |x3 - x4| := by
    have h1 : |x1 - x4| ≤ |x1 - x2| + |x2 - x4| := by
      simpa [sub_add_sub_cancel] using abs_add_le (x1 - x2) (x2 - x4)
    have h2 : |x2 - x4| ≤ |x2 - x3| + |x3 - x4| := by
      simpa [sub_add_sub_cancel] using abs_add_le (x2 - x3) (x3 - x4)
    linarith
  rw [abs_sub_comm x3 x4] at htri
  linarith

end Anderson3DGOE.Concrete
