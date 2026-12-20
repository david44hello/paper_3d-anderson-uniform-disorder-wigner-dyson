-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Defs.Model
public import Anderson3DGOE.Defs.PointProcess
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

@[expose] public section

namespace Anderson3DGOE.Proofs

open scoped BigOperators
open MeasureTheory

/-! ### Section 1: 3D Periodic Cube and Anderson Hamiltonian -/

theorem sec_1_torus3_card (L : ℕ) [NeZero L] :
    Fintype.card (Torus3 L) = torusSites L := by
  simp only [Torus3, torusSites, Fintype.card_prod, ZMod.card]
  ring

theorem sec_1_hopping_diag_zero (L : ℕ) (x : Torus3 L) :
    hoppingMatrix L x x = 0 := by
  simp [hoppingMatrix, IsNeighbor3, isUnitStep]

private lemma isUnitStep_symm {L : ℕ} {a b : ZMod L} (h : isUnitStep a b) :
    isUnitStep b a := by
  rcases h with ⟨hne, h1 | h2⟩
  · exact ⟨hne.symm, Or.inr h1⟩
  · exact ⟨hne.symm, Or.inl h2⟩

private lemma isNeighbor3_symm {L : ℕ} {x y : Torus3 L} (h : IsNeighbor3 x y) :
    IsNeighbor3 y x := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨isUnitStep_symm h1, h2.symm, h3.symm⟩
  · exact Or.inr (Or.inl ⟨h1.symm, isUnitStep_symm h2, h3.symm⟩)
  · exact Or.inr (Or.inr ⟨h1.symm, h2.symm, isUnitStep_symm h3⟩)

theorem sec_1_hopping_isSymm (L : ℕ) :
    (hoppingMatrix L).IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply, hoppingMatrix, Matrix.of_apply]
  have hiff : IsNeighbor3 y x ↔ IsNeighbor3 x y := ⟨isNeighbor3_symm, isNeighbor3_symm⟩
  simp [hiff]

theorem sec_1_anderson_isSymm (L : ℕ) (V : Torus3 L → ℝ) :
    (andersonMatrix L V).IsSymm := by
  rw [andersonMatrix, Matrix.IsSymm, Matrix.transpose_add,
      (sec_1_hopping_isSymm L).eq, Matrix.diagonal_transpose]

theorem sec_1_I3_subset_free_band (e₂ : ℝ) (he₂ : ValidE2 e₂) :
    I3 e₂ ⊆ Set.Ioo (-6 : ℝ) 6 := by
  intro E hE
  rcases he₂ with ⟨he₂_pos, he₂_lt⟩
  rcases hE with ⟨hlo, hhi⟩
  constructor <;> linarith

/-! ### Section 1.1 & Section 2: Binary-Digit Cutoff, Scale Budgets, and Density Bounds -/

private lemma sigmaJ_succ (lam : ℝ) (j : ℕ) :
    sigmaJ lam (j + 1) = sigmaJ lam j / 4 := by
  simp only [sigmaJ, pow_succ]
  ring

private lemma sigmaJ_pos {lam : ℝ} (hlam : 0 < lam) (j : ℕ) :
    0 < sigmaJ lam j := by
  unfold sigmaJ
  positivity

theorem sec_1_1_exists_residual_index (N : ℕ) (lam : ℝ)
    (hlam : 0 < lam) (hN : 1 ≤ N) (hscale : ((N : ℝ)) ^ (-(7 : ℝ) / 10) ≤ lam ^ 2 / 3) :
    ∃ J : ℕ, IsResidualScale N lam J := by
  set t : ℝ := ((N : ℝ)) ^ (-(7 : ℝ) / 10) with ht_def
  have ht_pos : 0 < t := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    exact Real.rpow_pos_of_pos hNpos _
  have hex : ∃ k : ℕ, sigmaJ lam k < t := by
    have hlim : Filter.Tendsto (fun k : ℕ => sigmaJ lam k) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun k : ℕ => ((4 : ℝ)⁻¹) ^ k) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa [sigmaJ] using h0.const_mul (lam ^ 2 / 3)
    have hev := (Metric.tendsto_atTop.mp hlim) t ht_pos
    rcases hev with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hdk := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (sigmaJ_pos hlam k)] at hdk
    exact hdk
  classical
  let k₀ := Nat.find hex
  have hk₀ : sigmaJ lam k₀ < t := Nat.find_spec hex
  have hk₀_pos : 0 < k₀ := by
    by_contra h0
    have hz : k₀ = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz] at hk₀
    have hsig0 : sigmaJ lam 0 = lam ^ 2 / 3 := by simp [sigmaJ]
    linarith
  refine ⟨k₀ - 1, ?_, ?_⟩
  · have hlt : k₀ - 1 < k₀ := Nat.sub_lt hk₀_pos Nat.zero_lt_one
    have hnot : ¬ sigmaJ lam (k₀ - 1) < t := Nat.find_min hex hlt
    rw [← ht_def]
    linarith
  · have hsucc : (k₀ - 1) + 1 = k₀ := Nat.sub_add_cancel hk₀_pos
    have hdiv : sigmaJ lam k₀ = sigmaJ lam (k₀ - 1) / 4 := by
      conv_lhs => rw [← hsucc]
      exact sigmaJ_succ lam (k₀ - 1)
    rw [← ht_def]
    linarith

theorem sec_1_1_replacement_scale_bound (N : ℕ) (lam ε : ℝ) (J : ℕ)
    (hN : 1 ≤ N) (hJ : IsResidualScale N lam J) :
    (N : ℝ) * ((N : ℝ) ^ (6 * ε)) * (sigmaJ lam J) ^ ((3 : ℝ) / 2) ≤
      8 * ((N : ℝ) ^ (6 * ε - (1 : ℝ) / 20)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hsig_nn : 0 ≤ sigmaJ lam J := le_trans (Real.rpow_nonneg (le_of_lt hNpos) _) hJ.1
  have hpow_le : (sigmaJ lam J) ^ ((3 : ℝ) / 2) ≤
      (4 * (N : ℝ) ^ (-(7 : ℝ) / 10)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow hsig_nn (le_of_lt hJ.2) (by norm_num)
  have h4pow : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hmul_pow : (4 * (N : ℝ) ^ (-(7 : ℝ) / 10)) ^ ((3 : ℝ) / 2) =
      8 * (N : ℝ) ^ (-(21 : ℝ) / 20) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (le_of_lt hNpos) _), h4pow,
        ← Real.rpow_mul (le_of_lt hNpos)]
    norm_num
  calc (N : ℝ) * ((N : ℝ) ^ (6 * ε)) * (sigmaJ lam J) ^ ((3 : ℝ) / 2)
      ≤ (N : ℝ) * ((N : ℝ) ^ (6 * ε)) * (8 * (N : ℝ) ^ (-(21 : ℝ) / 20)) := by
        gcongr
        rw [← hmul_pow]
        exact hpow_le
    _ = 8 * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (6 * ε) * (N : ℝ) ^ (-(21 : ℝ) / 20)) := by
        rw [Real.rpow_one]
        ring
    _ = 8 * ((N : ℝ) ^ (6 * ε - (1 : ℝ) / 20)) := by
        rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
        congr 2
        ring

theorem sec_1_1_replacement_scale_tendsto_zero (ε : ℝ) (hε : ε < (1 : ℝ) / 120) :
    TendstoAtTopReal (fun L => ((torusSites L : ℝ)) ^ (6 * ε - (1 : ℝ) / 20)) 0 := by
  intro δ hδ
  have hα : 0 < (1 : ℝ) / 20 - 6 * ε := by linarith
  have hlim : Filter.Tendsto (fun x : ℝ => x ^ (-((1 : ℝ) / 20 - 6 * ε))) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop hα
  have hcube : Filter.Tendsto (fun L : ℕ => ((torusSites L : ℝ))) Filter.atTop Filter.atTop := by
    have hnat : Filter.Tendsto (fun L : ℕ => (L : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop
    have hpow : Filter.Tendsto (fun x : ℝ => x ^ (3 : ℕ)) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by norm_num)
    have hcomp := hpow.comp hnat
    simpa [torusSites, Function.comp_def, Nat.cast_pow] using hcomp
  have hcomp : Filter.Tendsto (fun L : ℕ => ((torusSites L : ℝ)) ^ (-((1 : ℝ) / 20 - 6 * ε)))
      Filter.atTop (nhds 0) := hlim.comp hcube
  rcases (Metric.tendsto_atTop.mp hcomp) δ hδ with ⟨L₀, hL₀⟩
  refine ⟨L₀, fun L hL => ?_⟩
  have hdist := hL₀ L hL
  have hexp : 6 * ε - (1 : ℝ) / 20 = -((1 : ℝ) / 20 - 6 * ε) := by ring
  rw [hexp]
  simpa [Real.dist_eq] using hdist

theorem sec_1_1_gaussian_evolution_room (N : ℕ) (lam : ℝ) (J : ℕ)
    (hN : 2 ≤ N) (hJ : IsResidualScale N lam J) :
    ((N : ℝ)) ^ (-(3 : ℝ) / 4) < sigmaJ lam J := by
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le (by norm_num) hN)
  have hlt : ((N : ℝ)) ^ (-(3 : ℝ) / 4) < ((N : ℝ)) ^ (-(7 : ℝ) / 10) :=
    Real.rpow_lt_rpow_of_exponent_lt hNgt1 (by norm_num)
  exact lt_of_lt_of_le hlt hJ.1

theorem sec_1_1_uniform_residual_moments (v : ℝ) (hv : 0 < v) :
    (∫ x in Set.Icc (-Real.sqrt (3 * v)) (Real.sqrt (3 * v)),
      (2 * Real.sqrt (3 * v))⁻¹ * x) = 0 ∧
    (∫ x in Set.Icc (-Real.sqrt (3 * v)) (Real.sqrt (3 * v)),
      (2 * Real.sqrt (3 * v))⁻¹ * x ^ 2) = v ∧
    (∫ x in Set.Icc (-Real.sqrt (3 * v)) (Real.sqrt (3 * v)),
      (2 * Real.sqrt (3 * v))⁻¹ * |x| ^ 3) = (3 * Real.sqrt 3 / 4) * v ^ ((3 : ℝ) / 2) := by
  set a : ℝ := Real.sqrt (3 * v)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = 3 * v := Real.sq_sqrt (by positivity)
  have hle : -a ≤ a := by linarith
  have hIcc_eq : ∀ f : ℝ → ℝ, (∫ x in Set.Icc (-a) a, f x) = ∫ x in (-a)..a, f x := fun f => by
    rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Icc_eq_integral_Ioc]
  refine ⟨?_, ?_, ?_⟩
  · rw [hIcc_eq, intervalIntegral.integral_const_mul, integral_id]
    ring
  · rw [hIcc_eq, intervalIntegral.integral_const_mul, integral_pow]
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    calc (2 * a)⁻¹ * ((a ^ (2 + 1) - (-a) ^ (2 + 1)) / (↑2 + 1))
        = (2 * a)⁻¹ * ((2 / 3 : ℝ) * a * a ^ 2) := by push_cast; ring
      _ = a ^ 2 / 3 := by field_simp [ha_ne]
      _ = v := by rw [ha_sq]; ring
  · rw [hIcc_eq, intervalIntegral.integral_const_mul]
    have hsplit : (∫ x in (-a)..a, |x| ^ 3) =
        (∫ x in (-a)..(0 : ℝ), |x| ^ 3) + (∫ x in (0 : ℝ)..a, |x| ^ 3) := by
      symm
      exact intervalIntegral.integral_add_adjacent_intervals
        ((continuous_abs.pow 3).intervalIntegrable _ _)
        ((continuous_abs.pow 3).intervalIntegrable _ _)
    have hleft : (∫ x in (-a)..(0 : ℝ), |x| ^ 3) = a ^ 4 / 4 := by
      have hcongr : Set.EqOn (fun x : ℝ => |x| ^ 3) (fun x : ℝ => -(x ^ 3)) (Set.uIcc (-a) 0) := by
        intro x hx
        rw [Set.uIcc_of_le (by linarith : -a ≤ 0)] at hx
        dsimp only
        rw [abs_of_nonpos hx.2]
        ring
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg, integral_pow]
      norm_num
      ring
    have hright : (∫ x in (0 : ℝ)..a, |x| ^ 3) = a ^ 4 / 4 := by
      have hcongr : Set.EqOn (fun x : ℝ => |x| ^ 3) (fun x : ℝ => x ^ 3) (Set.uIcc 0 a) := by
        intro x hx
        rw [Set.uIcc_of_le (le_of_lt ha_pos)] at hx
        dsimp only
        rw [abs_of_nonneg hx.1]
      rw [intervalIntegral.integral_congr hcongr, integral_pow]
      norm_num
    rw [hsplit, hleft, hright]
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    have hv32 : v ^ ((3 : ℝ) / 2) = v * Real.sqrt v := by
      have h1 : (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 := by norm_num
      rw [h1, Real.rpow_add hv, Real.rpow_one, Real.sqrt_eq_rpow]
    have ha_eq : a = Real.sqrt 3 * Real.sqrt v := by
      simp only [a, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    have hstep : (2 * a)⁻¹ * (a ^ 4 / 4 + a ^ 4 / 4) = a * a ^ 2 / 4 := by
      field_simp [ha_ne]
      ring
    rw [hstep, ha_sq, hv32, ha_eq]
    ring

private lemma geom_half_sum_le_one (T : Finset ℕ) (hT : ∀ d ∈ T, 1 ≤ d) :
    (∑ d ∈ T, ((2 : ℝ)⁻¹) ^ d) ≤ 1 := by
  have hsub : T ⊆ Finset.Ico 1 (T.sup id + 1) := by
    intro d hd
    exact Finset.mem_Ico.mpr ⟨hT d hd, Nat.lt_succ_of_le (Finset.le_sup (f := id) hd)⟩
  calc (∑ d ∈ T, ((2 : ℝ)⁻¹) ^ d)
      ≤ ∑ d ∈ Finset.Ico 1 (T.sup id + 1), ((2 : ℝ)⁻¹) ^ d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ j ∈ Finset.range (T.sup id), ((2 : ℝ)⁻¹) ^ (j + 1) := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp [add_comm]
    _ = (2 : ℝ)⁻¹ * ∑ j ∈ Finset.range (T.sup id), ((2 : ℝ)⁻¹) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by rw [pow_succ'])
    _ = 1 - ((2 : ℝ)⁻¹) ^ (T.sup id) := by
        rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
        ring
    _ ≤ 1 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (T.sup id)]

private lemma inv_four_pow_eq (J : ℕ) :
    ((4 : ℝ)⁻¹) ^ J = (((2 : ℝ) ^ J) ^ 2)⁻¹ := by
  rw [inv_pow, ← pow_mul, mul_comm J 2, pow_mul]
  norm_num

theorem sec_1_1_gauss_mixture_density_bound (lam : ℝ) (J : ℕ) (v s x : ℝ)
    (hlam : 0 < lam) (hv : v = sigmaJ lam J) (hs0 : 0 ≤ s) (hs : s ≤ v / 2) :
    gaussMixtureDensity lam J (v - s) x ≤ 4 / lam := by
  have hv_pos : 0 < v := by rw [hv]; exact sigmaJ_pos hlam J
  have hvar_ge : v / 2 ≤ v - s := by linarith
  have hvar_le : v - s ≤ v := by linarith
  have hvar_pos : 0 < v - s := by linarith
  set Δ : ℝ := 2 * lam / (2 ^ J : ℝ)
  have h2J_pos : (0 : ℝ) < (2 ^ J : ℝ) := by positivity
  have hΔ_pos : 0 < Δ := by positivity
  have hΔ_sq : Δ ^ 2 = 12 * v := by
    rw [hv]
    simp only [Δ, sigmaJ, inv_four_pow_eq]
    field_simp [ne_of_gt h2J_pos]
    ring
  set y : ℝ := (x + lam) / Δ - (1 : ℝ) / 2
  have hdiff : ∀ m : ℕ, x - prefixMidpoint lam J m = Δ * (y - (m : ℝ)) := by
    intro m
    simp only [prefixMidpoint, y, Δ]
    field_simp [ne_of_gt h2J_pos, ne_of_gt hlam]
    ring
  set k₀ : ℤ := Int.floor y
  have hk₀_le : (k₀ : ℝ) ≤ y := Int.floor_le y
  have hy_lt : y < (k₀ : ℝ) + 1 := Int.lt_floor_add_one y
  have h2_le_e6 : (2 : ℝ) ≤ Real.exp 6 := by
    linarith [Real.add_one_le_exp (6 : ℝ)]
  have hexp_dist : ∀ (m d : ℕ), 1 ≤ d → (d : ℝ) ≤ |y - (m : ℝ)| →
      Real.exp (-((x - prefixMidpoint lam J m) ^ 2) / (2 * (v - s))) ≤ ((2 : ℝ)⁻¹) ^ d := by
    intro m d hd hdist
    have hsq_ge : 6 * (d : ℝ) ≤ (x - prefixMidpoint lam J m) ^ 2 / (2 * (v - s)) := by
      rw [hdiff m, mul_pow, hΔ_sq]
      have hd_le_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        nlinarith
      have hsq_abs : (d : ℝ) ^ 2 ≤ (y - (m : ℝ)) ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_of_nonneg (Nat.cast_nonneg d)])
      have hnum : 12 * v * (d : ℝ) ≤ 12 * v * (y - (m : ℝ)) ^ 2 := by
        have : (d : ℝ) ≤ (y - (m : ℝ)) ^ 2 := le_trans hd_le_sq hsq_abs
        nlinarith
      have hdiv : 12 * v * (d : ℝ) / (2 * v) ≤ 12 * v * (y - (m : ℝ)) ^ 2 / (2 * (v - s)) := by
        calc 12 * v * (d : ℝ) / (2 * v)
            ≤ 12 * v * (y - (m : ℝ)) ^ 2 / (2 * v) := by gcongr
          _ ≤ 12 * v * (y - (m : ℝ)) ^ 2 / (2 * (v - s)) := by gcongr
      have hsimp : 12 * v * (d : ℝ) / (2 * v) = 6 * (d : ℝ) := by
        field_simp [ne_of_gt hv_pos]; ring
      linarith
    calc Real.exp (-((x - prefixMidpoint lam J m) ^ 2) / (2 * (v - s)))
        = Real.exp (-((x - prefixMidpoint lam J m) ^ 2 / (2 * (v - s)))) := by ring_nf
      _ ≤ Real.exp (-(6 * (d : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 6)⁻¹ ^ d := by
          rw [inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg]
          congr 1; ring
      _ ≤ ((2 : ℝ)⁻¹) ^ d := by gcongr
  have hsum_le :
      (∑ m ∈ Finset.range (2 ^ J),
        Real.exp (-((x - prefixMidpoint lam J m) ^ 2) / (2 * (v - s)))) ≤ 4 := by
    let S : Finset ℕ := Finset.range (2 ^ J)
    let Snear : Finset ℕ := S.filter (fun m : ℕ => (m : ℤ) = k₀ ∨ (m : ℤ) = k₀ + 1)
    let Sleft : Finset ℕ := S.filter (fun m : ℕ => (m : ℤ) < k₀)
    let Sright : Finset ℕ := S.filter (fun m : ℕ => k₀ + 1 < (m : ℤ))
    have hpart : ∀ m ∈ S,
        Real.exp (-((x - prefixMidpoint lam J m) ^ 2) / (2 * (v - s))) ≤
          (if (m : ℤ) = k₀ ∨ (m : ℤ) = k₀ + 1 then (1 : ℝ) else 0) +
          (if (m : ℤ) < k₀ then ((2 : ℝ)⁻¹) ^ (Int.natAbs ((m : ℤ) - k₀)) else 0) +
          (if k₀ + 1 < (m : ℤ) then ((2 : ℝ)⁻¹) ^ (Int.natAbs ((m : ℤ) - k₀) - 1) else 0) := by
      intro m _
      by_cases hnear : (m : ℤ) = k₀ ∨ (m : ℤ) = k₀ + 1
      · have hnotl : ¬ ((m : ℤ) < k₀) := by omega
        have hnotr : ¬ (k₀ + 1 < (m : ℤ)) := by omega
        simp only [hnear, hnotl, hnotr, ↓reduceIte, add_zero]
        exact Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      · by_cases hl : (m : ℤ) < k₀
        · have hnotr : ¬ (k₀ + 1 < (m : ℤ)) := by omega
          simp only [hnear, hl, hnotr, ↓reduceIte, zero_add, add_zero]
          set d : ℕ := Int.natAbs ((m : ℤ) - k₀)
          have hd1 : 1 ≤ d := by dsimp [d]; omega
          have hdist : (d : ℝ) ≤ |y - (m : ℝ)| := by
            have h1 : (d : ℝ) ≤ (k₀ : ℝ) - (m : ℝ) := by
              have : (d : ℤ) ≤ k₀ - (m : ℤ) := by dsimp [d]; omega
              exact_mod_cast this
            exact le_trans (by linarith) (le_abs_self _)
          exact hexp_dist m d hd1 hdist
        · have hr : k₀ + 1 < (m : ℤ) := by omega
          simp only [hnear, hl, hr, ↓reduceIte, zero_add]
          set d : ℕ := Int.natAbs ((m : ℤ) - k₀) - 1
          have hd1 : 1 ≤ d := by dsimp [d]; omega
          have hdist : (d : ℝ) ≤ |y - (m : ℝ)| := by
            have h1 : (d : ℝ) ≤ (m : ℝ) - ((k₀ : ℝ) + 1) := by
              have : (d : ℤ) ≤ (m : ℤ) - (k₀ + 1) := by dsimp [d]; omega
              exact_mod_cast this
            rw [abs_sub_comm]
            exact le_trans (by linarith) (le_abs_self _)
          exact hexp_dist m d hd1 hdist
    have htot := Finset.sum_le_sum hpart
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at htot
    have hnear_le : (∑ m ∈ S, if (m : ℤ) = k₀ ∨ (m : ℤ) = k₀ + 1 then (1 : ℝ) else 0) ≤ 2 := by
      rw [← Finset.sum_filter]
      change (∑ _m ∈ Snear, (1 : ℝ)) ≤ 2
      have hcard : Snear.card ≤ 2 := by
        have hsub : Snear.image (fun m : ℕ => (m : ℤ)) ⊆ {k₀, k₀ + 1} := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨m, hm, rfl⟩
          have hf := (Finset.mem_filter.mp hm).2
          simpa using hf
        have hinj : Set.InjOn (fun m : ℕ => (m : ℤ)) (Snear : Set ℕ) := by
          intro a _ b _ hab
          exact Nat.cast_injective hab
        calc Snear.card = (Snear.image (fun m : ℕ => (m : ℤ))).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ ({k₀, k₀ + 1} : Finset ℤ).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hcard
    have hleft_le : (∑ m ∈ S, if (m : ℤ) < k₀ then ((2 : ℝ)⁻¹) ^ (Int.natAbs ((m : ℤ) - k₀)) else 0) ≤ 1 := by
      rw [← Finset.sum_filter]
      change (∑ m ∈ Sleft, ((2 : ℝ)⁻¹) ^ (Int.natAbs ((m : ℤ) - k₀))) ≤ 1
      let f : ℕ → ℕ := fun m => Int.natAbs ((m : ℤ) - k₀)
      have hinj : Set.InjOn f (Sleft : Set ℕ) := by
        intro a ha b hb hab
        have ha' : (a : ℤ) < k₀ := (Finset.mem_filter.mp ha).2
        have hb' : (b : ℤ) < k₀ := (Finset.mem_filter.mp hb).2
        dsimp [f] at hab; omega
      have himg : (∑ m ∈ Sleft, ((2 : ℝ)⁻¹) ^ (f m)) = ∑ d ∈ Sleft.image f, ((2 : ℝ)⁻¹) ^ d :=
        (Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)).symm
      rw [show (∑ m ∈ Sleft, ((2 : ℝ)⁻¹) ^ (Int.natAbs ((m : ℤ) - k₀))) =
          ∑ m ∈ Sleft, ((2 : ℝ)⁻¹) ^ (f m) from rfl, himg]
      exact geom_half_sum_le_one _ (fun d hd => by
        rcases Finset.mem_image.mp hd with ⟨m, hm, rfl⟩
        have hm' : (m : ℤ) < k₀ := (Finset.mem_filter.mp hm).2
        dsimp [f]; omega)
    have hright_le : (∑ m ∈ S, if k₀ + 1 < (m : ℤ) then ((2 : ℝ)⁻¹) ^ (Int.natAbs ((m : ℤ) - k₀) - 1) else 0) ≤ 1 := by
      rw [← Finset.sum_filter]
      change (∑ m ∈ Sright, ((2 : ℝ)⁻¹) ^ (Int.natAbs ((m : ℤ) - k₀) - 1)) ≤ 1
      let g : ℕ → ℕ := fun m => Int.natAbs ((m : ℤ) - k₀) - 1
      have hinj : Set.InjOn g (Sright : Set ℕ) := by
        intro a ha b hb hab
        have ha' : k₀ + 1 < (a : ℤ) := (Finset.mem_filter.mp ha).2
        have hb' : k₀ + 1 < (b : ℤ) := (Finset.mem_filter.mp hb).2
        dsimp [g] at hab; omega
      have himg : (∑ m ∈ Sright, ((2 : ℝ)⁻¹) ^ (g m)) = ∑ d ∈ Sright.image g, ((2 : ℝ)⁻¹) ^ d :=
        (Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)).symm
      rw [show (∑ m ∈ Sright, ((2 : ℝ)⁻¹) ^ (Int.natAbs ((m : ℤ) - k₀) - 1)) =
          ∑ m ∈ Sright, ((2 : ℝ)⁻¹) ^ (g m) from rfl, himg]
      exact geom_half_sum_le_one _ (fun d hd => by
        rcases Finset.mem_image.mp hd with ⟨m, hm, rfl⟩
        have hm' : k₀ + 1 < (m : ℤ) := (Finset.mem_filter.mp hm).2
        dsimp [g]; omega)
    linarith
  have hsqrt_ge : lam / (2 ^ J : ℝ) ≤ Real.sqrt (2 * Real.pi * (v - s)) := by
    have h3v : (lam / (2 ^ J : ℝ)) ^ 2 = 3 * v := by
      rw [hv]; simp only [sigmaJ, inv_four_pow_eq]
      field_simp [ne_of_gt h2J_pos]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hle_rad : (lam / (2 ^ J : ℝ)) ^ 2 ≤ 2 * Real.pi * (v - s) := by
      rw [h3v]
      nlinarith
    calc lam / (2 ^ J : ℝ) = Real.sqrt ((lam / (2 ^ J : ℝ)) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (2 * Real.pi * (v - s)) := Real.sqrt_le_sqrt hle_rad
  have hpref_le : ((2 ^ J : ℝ))⁻¹ * (Real.sqrt (2 * Real.pi * (v - s)))⁻¹ ≤ 1 / lam := by
    have hinv : (Real.sqrt (2 * Real.pi * (v - s)))⁻¹ ≤ (lam / (2 ^ J : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) hsqrt_ge
    calc ((2 ^ J : ℝ))⁻¹ * (Real.sqrt (2 * Real.pi * (v - s)))⁻¹
        ≤ ((2 ^ J : ℝ))⁻¹ * (lam / (2 ^ J : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 1 / lam := by
          field_simp [ne_of_gt h2J_pos, ne_of_gt hlam]
  unfold gaussMixtureDensity
  rw [← Finset.mul_sum, ← mul_assoc]
  calc ((2 ^ J : ℝ))⁻¹ * (Real.sqrt (2 * Real.pi * (v - s)))⁻¹ *
        ∑ m ∈ Finset.range (2 ^ J),
          Real.exp (-((x - prefixMidpoint lam J m) ^ 2) / (2 * (v - s)))
      ≤ (1 / lam) * 4 :=
        mul_le_mul hpref_le hsum_le (Finset.sum_nonneg (fun _ _ => le_of_lt (Real.exp_pos _)))
          (by positivity)
    _ = 4 / lam := by ring

theorem sec_2_retained_variance_ratio (sig s : ℝ)
    (hs0 : 0 ≤ s) (hs : s ≤ sig / 80) (hsig : 0 < sig) :
    (24 : ℝ) / 100 ≤ retainedRatio sig s ∧ retainedRatio sig s ≤ (625 : ℝ) / 1000 := by
  unfold retainedRatio
  have hden : 0 < sig - s := by linarith
  constructor
  · rw [le_div_iff₀ hden]
    linarith
  · rw [div_le_iff₀ hden]
    linarith

theorem sec_2_prop_2_2_exponents (a : ℝ) (ha0 : 0 < a) (ha : a < (5 : ℝ) / 1000) :
    (1 - a) * (1 + (85 : ℝ) / 100 * a + (5 : ℝ) / 1000 * ((85 : ℝ) / 100 * a)) < 1 ∧
    (85 : ℝ) / 100 * a + (5 : ℝ) / 1000 * ((85 : ℝ) / 100 * a) <
      (1 + (85 : ℝ) / 100 * a) / 3 := by
  constructor <;> nlinarith

end Anderson3DGOE.Proofs
