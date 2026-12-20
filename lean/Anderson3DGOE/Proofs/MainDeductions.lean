-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Defs.Model
public import Anderson3DGOE.Defs.PointProcess
public import Anderson3DGOE.Defs.Inputs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

@[expose] public section

namespace Anderson3DGOE.Proofs

open scoped BigOperators
open MeasureTheory

/-! ### Section 6: Falling-Factorial Interlacing and Length-Biasing Integral Geometry -/

private lemma descFactorial_mono_left {a b : ℕ} (h : a ≤ b) (k : ℕ) :
    a.descFactorial k ≤ b.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    exact Nat.mul_le_mul (Nat.sub_le_sub_right h k) ih

theorem sec_6_falling_factorial_interlacing (m m' k : ℕ) (hk : 1 ≤ k) (hm : m - 1 ≤ m') :
    fallingFactorial m k ≤ m * fallingFactorial m' (k - 1) := by
  unfold fallingFactorial
  cases k with
  | zero => omega
  | succ j =>
    simp only [Nat.add_sub_cancel]
    cases m with
    | zero =>
      simp [Nat.descFactorial]
    | succ n =>
      rw [Nat.succ_descFactorial_succ]
      have hle : n ≤ m' := by omega
      exact Nat.mul_le_mul_left (n + 1) (descFactorial_mono_left hle j)

theorem cor_1_2_length_bias_integral (s : ℝ) (hs : 0 ≤ s) :
    (∫ x : ℝ, overlapLength s x) = s := by
  set p : ℝ := min 0 (1 - s)
  set q : ℝ := max 0 (1 - s)
  have hsp : -s ≤ p := le_min (by linarith) (by linarith)
  have hpq : p ≤ q := min_le_max
  have hq1 : q ≤ 1 := max_le (by norm_num) (by linarith)
  have hcont : Continuous (fun x : ℝ => overlapLength s x) := by
    unfold overlapLength
    exact continuous_const.max
      (((continuous_id.add continuous_const).min continuous_const).sub
        (continuous_id.max continuous_const))
  have hzero_out : ∀ x : ℝ, x ∉ Set.Icc (-s) 1 → overlapLength s x = 0 := by
    intro x hx
    unfold overlapLength
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    rcases hx with hlt | hgt
    · have h1 : min (x + s) 1 ≤ x + s := min_le_left _ _
      have h2 : (0 : ℝ) ≤ max x 0 := le_max_right _ _
      exact max_eq_left (by linarith)
    · have h1 : min (x + s) 1 ≤ 1 := min_le_right _ _
      have h2 : x ≤ max x 0 := le_max_left _ _
      exact max_eq_left (by linarith)
  have hIcc : (∫ x : ℝ, overlapLength s x) = ∫ x in Set.Icc (-s) 1, overlapLength s x := by
    rw [← MeasureTheory.integral_indicator measurableSet_Icc]
    congr 1
    ext x
    by_cases hx : x ∈ Set.Icc (-s) 1
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hzero_out x hx]
  rw [hIcc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -s ≤ 1)]
  have hsplit1 : (∫ x in (-s)..1, overlapLength s x) =
      (∫ x in (-s)..p, overlapLength s x) + (∫ x in p..1, overlapLength s x) := by
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have hsplit2 : (∫ x in p..1, overlapLength s x) =
      (∫ x in p..q, overlapLength s x) + (∫ x in q..1, overlapLength s x) := by
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  rw [hsplit1, hsplit2]
  have h1 : (∫ x in (-s)..p, overlapLength s x) = (p + s) ^ 2 / 2 := by
    have hcongr : Set.EqOn (fun x : ℝ => overlapLength s x) (fun x : ℝ => x + s) (Set.uIcc (-s) p) := by
      intro x hx
      rw [Set.uIcc_of_le hsp] at hx
      rcases hx with ⟨hlo, hhi⟩
      have hx0 : x ≤ 0 := le_trans hhi (min_le_left _ _)
      have hxs1 : x + s ≤ 1 := by
        have : x ≤ 1 - s := le_trans hhi (min_le_right _ _)
        linarith
      dsimp only
      unfold overlapLength
      rw [min_eq_left hxs1, max_eq_right hx0, sub_zero, max_eq_right (by linarith)]
    rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_add (f := fun x : ℝ => x) (g := fun _ : ℝ => s)
          (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
        integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h2 : (∫ x in p..q, overlapLength s x) = (q - p) * min s 1 := by
    have hcongr : Set.EqOn (fun x : ℝ => overlapLength s x) (fun _ : ℝ => min s 1) (Set.uIcc p q) := by
      intro x hx
      rw [Set.uIcc_of_le hpq] at hx
      rcases hx with ⟨hlo, hhi⟩
      dsimp only
      unfold overlapLength
      by_cases hs1 : s ≤ 1
      · have hp0 : p = 0 := min_eq_left (by linarith)
        have hq1s : q = 1 - s := max_eq_right (by linarith)
        rw [hp0] at hlo
        rw [hq1s] at hhi
        rw [min_eq_left (by linarith : x + s ≤ 1), max_eq_left hlo,
            show x + s - x = s by ring, max_eq_right hs, min_eq_left hs1]
      · push Not at hs1
        have hp1s : p = 1 - s := min_eq_right (by linarith)
        have hq0 : q = 0 := max_eq_left (by linarith)
        rw [hp1s] at hlo
        rw [hq0] at hhi
        rw [min_eq_right (by linarith : 1 ≤ x + s), max_eq_right hhi,
            sub_zero, max_eq_right (by norm_num), min_eq_right (le_of_lt hs1)]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
  have h3 : (∫ x in q..1, overlapLength s x) = (1 - q) ^ 2 / 2 := by
    have hcongr : Set.EqOn (fun x : ℝ => overlapLength s x) (fun x : ℝ => 1 - x) (Set.uIcc q 1) := by
      intro x hx
      rw [Set.uIcc_of_le hq1] at hx
      rcases hx with ⟨hlo, hhi⟩
      have hx0 : 0 ≤ x := le_trans (le_max_left _ _) hlo
      have hxs1 : 1 ≤ x + s := by
        have : 1 - s ≤ x := le_trans (le_max_right _ _) hlo
        linarith
      dsimp only
      unfold overlapLength
      rw [min_eq_right hxs1, max_eq_left hx0, max_eq_right (by linarith : 0 ≤ 1 - x)]
    rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun x : ℝ => x)
          (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
        intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  rw [h1, h2, h3]
  by_cases hs1 : s ≤ 1
  · have hp0 : p = 0 := min_eq_left (by linarith)
    have hq1s : q = 1 - s := max_eq_right (by linarith)
    rw [hp0, hq1s, min_eq_left hs1]
    ring
  · push Not at hs1
    have hp1s : p = 1 - s := min_eq_right (by linarith)
    have hq0 : q = 0 := max_eq_left (by linarith)
    rw [hp1s, hq0, min_eq_right (le_of_lt hs1)]
    ring

/-! ### Part II: Deduced Supporting Lemmas (Lemma 5.2 & Lemma 6.1) -/

theorem lem_5_2_aux_gaussian_limit_of (T : AndersonTheory) (I : PaperInputs T)
    (lam E : ℝ) (hlam0 : 0 < lam) (hlam : lam < T.lam₀) (hE : E ∈ I3 T.e₂) :
    VagueConvViaLaplace (T.lapGauss lam E) T.lapS1 := by
  intro f hf ε hε
  have hε3 : 0 < ε / 3 := by linarith
  rcases I.auxGauss.deformed_goe_coupling_and_unfolding lam E f hlam0 hlam hE hf (ε / 3) hε3 with ⟨L₁, hL₁⟩
  rcases I.auxGauss.lsy_fixed_energy_comparison lam E f hlam0 hlam hE hf (ε / 3) hε3 with ⟨L₂, hL₂⟩
  rcases I.auxGauss.vv_apsss_goe_limit f hf (ε / 3) hε3 with ⟨L₃, hL₃⟩
  refine ⟨max L₁ (max L₂ L₃), fun L hL => ?_⟩
  have h1 := hL₁ L (le_trans (le_max_left _ _) hL)
  have h2 := hL₂ L (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL)
  have h3 := hL₃ L (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL)
  rw [sub_zero] at h1 h2
  have htri : |T.lapGauss lam E L f - T.lapS1 f| ≤
      |T.lapGauss lam E L f - T.lapDeformedGOE lam E L f| +
      |T.lapDeformedGOE lam E L f - T.lapGOE L f| +
      |T.lapGOE L f - T.lapS1 f| := by
    calc |T.lapGauss lam E L f - T.lapS1 f|
        = |(T.lapGauss lam E L f - T.lapDeformedGOE lam E L f) +
           ((T.lapDeformedGOE lam E L f - T.lapGOE L f) +
            (T.lapGOE L f - T.lapS1 f))| := by ring_nf
      _ ≤ |T.lapGauss lam E L f - T.lapDeformedGOE lam E L f| +
          |(T.lapDeformedGOE lam E L f - T.lapGOE L f) +
           (T.lapGOE L f - T.lapS1 f)| := abs_add_le _ _
      _ ≤ _ := by linarith [abs_add_le (T.lapDeformedGOE lam E L f - T.lapGOE L f)
                    (T.lapGOE L f - T.lapS1 f)]
  linarith

theorem lem_6_1_factorial_counts_of (T : AndersonTheory) (I : PaperInputs T)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam : lam < T.lam₀)
    (hcard : ∀ (L : ℕ) [NeZero L], Fintype.card (Torus3 L) = torusSites L) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L] (law : ComparisonLaw L) (minor : Finset (Torus3 L))
        (E : ℝ) (J : BoundedInterval) (k : ℕ),
        HasValidComparisonScale L lam → law.IsValid → E ∈ I3 T.e₂ → 1 ≤ k →
        0 ≤ T.expectedCountFact L law minor lam E J k ∧
        T.expectedCountFact L law minor lam E J k ≤ (C * J.length) ^ k := by
  rcases I.dos.rho_bounds lam hlam0 hlam with ⟨c_lo, C_hi, hc_lo_pos, _, hrho_b⟩
  have hCdens_pos : 0 < I.counts.C_dens lam := I.counts.hC_dens_pos lam hlam0 hlam
  set C : ℝ := I.counts.C_dens lam / c_lo
  have hC_pos : 0 < C := div_pos hCdens_pos hc_lo_pos
  refine ⟨C, hC_pos, ?_⟩
  have hind : ∀ (L : ℕ) [NeZero L] (law : ComparisonLaw L) (E : ℝ) (J : BoundedInterval)
      (hscale : HasValidComparisonScale L lam) (hlaw : law.IsValid) (hE : E ∈ I3 T.e₂)
      (k : ℕ) (minor : Finset (Torus3 L)),
      0 ≤ T.expectedCountFact L law minor lam E J k ∧
      T.expectedCountFact L law minor lam E J k ≤ (C * J.length) ^ k := by
    intro L _ law E J hscale hlaw hE k
    induction k with
    | zero =>
      intro minor
      rw [I.counts.count_fact_zero, pow_zero]
      exact ⟨by norm_num, le_rfl⟩
    | succ k ih =>
      intro minor
      have hrho_ge : c_lo ≤ T.rho lam E := (hrho_b E hE).1
      have hrho_pos : 0 < T.rho lam E := lt_of_lt_of_le hc_lo_pos hrho_ge
      have hstep := I.counts.count_fact_minor_step L law minor lam E J k hscale hlaw hlam0 hlam hE hrho_pos
      refine ⟨hstep.1, ?_⟩
      have hJ_nn : 0 ≤ J.length := sub_nonneg.mpr J.hab
      have hN_pos : (0 : ℝ) < (torusSites L : ℝ) := by
        have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
        have : 0 < torusSites L := by simp only [torusSites]; positivity
        exact_mod_cast this
      have hterm_le : ∀ x ∈ minor,
          (I.counts.C_dens lam / ((torusSites L : ℝ) * T.rho lam E)) * J.length *
            T.expectedCountFact L law (minor.erase x) lam E J k ≤
          ((torusSites L : ℝ)⁻¹ * (C * J.length)) * (C * J.length) ^ k := by
        intro x _
        have hih := (ih (minor.erase x)).2
        have hcoef_nn : 0 ≤ (I.counts.C_dens lam / ((torusSites L : ℝ) * T.rho lam E)) * J.length := by
          positivity
        have hcoef_le : (I.counts.C_dens lam / ((torusSites L : ℝ) * T.rho lam E)) * J.length ≤
            (torusSites L : ℝ)⁻¹ * (C * J.length) := by
          have hdiv : I.counts.C_dens lam / ((torusSites L : ℝ) * T.rho lam E) ≤
              I.counts.C_dens lam / ((torusSites L : ℝ) * c_lo) := by
            gcongr
          have hrew : I.counts.C_dens lam / ((torusSites L : ℝ) * c_lo) =
              (torusSites L : ℝ)⁻¹ * C := by
            simp only [C]
            field_simp [ne_of_gt hN_pos, ne_of_gt hc_lo_pos]
          rw [hrew] at hdiv
          have := mul_le_mul_of_nonneg_right hdiv hJ_nn
          linarith
        calc (I.counts.C_dens lam / ((torusSites L : ℝ) * T.rho lam E)) * J.length *
              T.expectedCountFact L law (minor.erase x) lam E J k
            ≤ (I.counts.C_dens lam / ((torusSites L : ℝ) * T.rho lam E)) * J.length *
              (C * J.length) ^ k := mul_le_mul_of_nonneg_left hih hcoef_nn
          _ ≤ ((torusSites L : ℝ)⁻¹ * (C * J.length)) * (C * J.length) ^ k :=
              mul_le_mul_of_nonneg_right hcoef_le (pow_nonneg (mul_nonneg (le_of_lt hC_pos) hJ_nn) k)
      have hsum_le :
          (∑ x ∈ minor,
            (I.counts.C_dens lam / ((torusSites L : ℝ) * T.rho lam E)) * J.length *
              T.expectedCountFact L law (minor.erase x) lam E J k) ≤
          (minor.card : ℝ) * (((torusSites L : ℝ)⁻¹ * (C * J.length)) * (C * J.length) ^ k) := by
        calc _ ≤ ∑ _x ∈ minor, ((torusSites L : ℝ)⁻¹ * (C * J.length)) * (C * J.length) ^ k :=
              Finset.sum_le_sum hterm_le
          _ = (minor.card : ℝ) * (((torusSites L : ℝ)⁻¹ * (C * J.length)) * (C * J.length) ^ k) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_le : (minor.card : ℝ) ≤ (torusSites L : ℝ) := by
        have h1 : minor.card ≤ Fintype.card (Torus3 L) := Finset.card_le_univ minor
        rw [hcard L] at h1
        exact_mod_cast h1
      have hfrac_le : (minor.card : ℝ) * (torusSites L : ℝ)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hN_pos]
        exact hcard_le
      have hpow_nn : 0 ≤ (C * J.length) * (C * J.length) ^ k := by positivity
      calc T.expectedCountFact L law minor lam E J (k + 1)
          ≤ (minor.card : ℝ) * (((torusSites L : ℝ)⁻¹ * (C * J.length)) * (C * J.length) ^ k) :=
            le_trans hstep.2 hsum_le
        _ = ((minor.card : ℝ) * (torusSites L : ℝ)⁻¹) * ((C * J.length) * (C * J.length) ^ k) := by ring
        _ ≤ 1 * ((C * J.length) * (C * J.length) ^ k) :=
            mul_le_mul_of_nonneg_right hfrac_le hpow_nn
        _ = (C * J.length) ^ (k + 1) := by rw [one_mul, pow_succ']
  intro L _ law minor E J k hscale hlaw hE _
  exact hind L law E J hscale hlaw hE k minor

/-! ### Part I: Main Theorems and Corollaries (Section 1) -/

theorem theorem_1_1_point_process_conv_of (T : AndersonTheory) (I : PaperInputs T)
    (hExistsJ : ∀ (N : ℕ) (lam : ℝ), 0 < lam → 1 ≤ N →
      ((N : ℝ)) ^ (-(7 : ℝ) / 10) ≤ lam ^ 2 / 3 → ∃ J : ℕ, IsResidualScale N lam J)
    (hScaleBound : ∀ (N : ℕ) (lam ε : ℝ) (J : ℕ), 1 ≤ N → IsResidualScale N lam J →
      (N : ℝ) * ((N : ℝ) ^ (6 * ε)) * (sigmaJ lam J) ^ ((3 : ℝ) / 2) ≤
        8 * ((N : ℝ) ^ (6 * ε - (1 : ℝ) / 20)))
    (hScaleZero : ∀ (ε : ℝ), ε < (1 : ℝ) / 120 →
      TendstoAtTopReal (fun L => ((torusSites L : ℝ)) ^ (6 * ε - (1 : ℝ) / 20)) 0)
    (hTele : ∀ (N : ℕ) (a : ℕ → ℝ) (B : ℝ), (∀ m : ℕ, m < N → |a (m + 1) - a m| ≤ B) →
      |a N - a 0| ≤ (N : ℝ) * B) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ lam : ℝ, 0 < lam → lam < lam₀ →
        ContinuousOn (T.rho lam) (I3 T.e₂) ∧
        (∀ E : ℝ, E ∈ I3 T.e₂ → 0 < T.rho lam E) ∧
        (∀ E : ℝ, E ∈ I3 T.e₂ → VagueConvViaLaplace (T.lapUnif lam E) T.lapS1) := by
  refine ⟨T.lam₀, T.hlam₀, fun lam hlam0 hlam => ?_⟩
  refine ⟨I.dos.rho_continuous_on lam hlam0 hlam, ?_, ?_⟩
  · intro E hE
    rcases I.dos.rho_bounds lam hlam0 hlam with ⟨c_lo, _, hc_lo, _, hrb⟩
    exact lt_of_lt_of_le hc_lo (hrb E hE).1
  · intro E hE f hf ε hε
    have hCs_pos : 0 < I.replacement.C_smooth lam := I.replacement.hC_smooth_pos lam hlam0 hlam
    have hδb : 0 < ε / (4 * I.replacement.C_smooth lam) := by positivity
    rcases I.replacement.smooth_l1_vanishes f hf _ hδb with ⟨b, hb_pos, hb_err⟩
    have hsmooth_small : I.replacement.C_smooth lam * T.smoothingL1Err b f < ε / 4 := by
      have := mul_lt_mul_of_pos_left hb_err hCs_pos
      have heq : I.replacement.C_smooth lam * (ε / (4 * I.replacement.C_smooth lam)) = ε / 4 := by
        field_simp [ne_of_gt hCs_pos]
      linarith
    set ε_rep : ℝ := (1 : ℝ) / 240
    have hε_rep0 : 0 < ε_rep := by norm_num
    have hε_rep_lt : ε_rep < (1 : ℝ) / 120 := by norm_num
    rcases I.replacement.single_site_step_bound lam E b ε_rep f
        hlam0 hlam hE hb_pos hε_rep0 hε_rep_lt hf with ⟨C_step, tailErr, L₁, hC_step_nn, htail, hstep⟩
    rcases htail (ε / 8) (by linarith) with ⟨L₂, hL₂⟩
    have hdenom_pos : 0 < (C_step + 1) * 8 := by linarith
    rcases hScaleZero ε_rep hε_rep_lt ((ε / 8) / ((C_step + 1) * 8)) (by positivity) with ⟨L₃, hL₃⟩
    have hScale710 : TendstoAtTopReal (fun L => ((torusSites L : ℝ)) ^ (-(7 : ℝ) / 10)) 0 := by
      have h := hScaleZero (-(13 : ℝ) / 120) (by norm_num)
      have hexp : 6 * (-(13 : ℝ) / 120) - (1 : ℝ) / 20 = -(7 : ℝ) / 10 := by norm_num
      intro δ hδ
      rcases h δ hδ with ⟨L₀, hL₀⟩
      exact ⟨L₀, fun L hL => by rw [← hexp]; exact hL₀ L hL⟩
    rcases hScale710 (lam ^ 2 / 3) (by positivity) with ⟨L₄, hL₄⟩
    rcases lem_5_2_aux_gaussian_limit_of T I lam E hlam0 hlam hE f hf (ε / 4) (by linarith) with ⟨L₅, hL₅⟩
    refine ⟨max 1 (max L₁ (max L₂ (max L₃ (max L₄ L₅)))), fun L hL => ?_⟩
    have hL_ge1 : 1 ≤ L := le_trans (le_max_left _ _) hL
    have hL_ge1' : 1 ≤ torusSites L := by
      simp only [torusSites]
      exact one_le_pow₀ hL_ge1
    have hL_geL1 : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
    have hL_geL2 : L₂ ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
    have hL_geL3 : L₃ ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL
    have hL_geL4 : L₄ ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hL
    have hL_geL5 : L₅ ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hL
    have h710_le : ((torusSites L : ℝ)) ^ (-(7 : ℝ) / 10) ≤ lam ^ 2 / 3 := by
      have h4 := hL₄ L hL_geL4
      rw [sub_zero, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at h4
      exact le_of_lt h4
    rcases hExistsJ (torusSites L) lam hlam0 hL_ge1' h710_le with ⟨J, hJ⟩
    have htele_bound :
        |T.lapSmoothedStep lam E L b f (torusSites L) - T.lapSmoothedStep lam E L b f 0| ≤
        (torusSites L : ℝ) *
          (C_step * ((torusSites L : ℝ)) ^ (6 * ε_rep) * (sigmaJ lam J) ^ ((3 : ℝ) / 2) + tailErr L) :=
      hTele (torusSites L) (T.lapSmoothedStep lam E L b f) _ (hstep L J hL_geL1 hJ)
    have hmain_scale :
        (torusSites L : ℝ) * (C_step * ((torusSites L : ℝ)) ^ (6 * ε_rep) * (sigmaJ lam J) ^ ((3 : ℝ) / 2)) ≤
        C_step * (8 * ((torusSites L : ℝ)) ^ (6 * ε_rep - (1 : ℝ) / 20)) := by
      have hb := hScaleBound (torusSites L) lam ε_rep J hL_ge1' hJ
      calc (torusSites L : ℝ) * (C_step * ((torusSites L : ℝ)) ^ (6 * ε_rep) * (sigmaJ lam J) ^ ((3 : ℝ) / 2))
          = C_step * ((torusSites L : ℝ) * ((torusSites L : ℝ)) ^ (6 * ε_rep) * (sigmaJ lam J) ^ ((3 : ℝ) / 2)) := by ring
        _ ≤ C_step * (8 * ((torusSites L : ℝ)) ^ (6 * ε_rep - (1 : ℝ) / 20)) :=
            mul_le_mul_of_nonneg_left hb hC_step_nn
    have hmain_small : C_step * (8 * ((torusSites L : ℝ)) ^ (6 * ε_rep - (1 : ℝ) / 20)) < ε / 8 := by
      have h3 := hL₃ L hL_geL3
      rw [sub_zero, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at h3
      have hmul := mul_lt_mul_of_pos_left h3 hdenom_pos
      have hcancel : (C_step + 1) * 8 * (ε / 8 / ((C_step + 1) * 8)) = ε / 8 := by
        field_simp [ne_of_gt hdenom_pos]
      have hnn : 0 ≤ ((torusSites L : ℝ)) ^ (6 * ε_rep - (1 : ℝ) / 20) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      nlinarith
    have htail_small : (torusSites L : ℝ) * tailErr L < ε / 8 := by
      have h2 := hL₂ L hL_geL2
      rw [sub_zero] at h2
      exact lt_of_le_of_lt (le_abs_self _) h2
    have hrep_small : |T.lapSmoothedStep lam E L b f (torusSites L) - T.lapSmoothedStep lam E L b f 0| < ε / 4 := by
      rw [mul_add] at htele_bound
      linarith
    have hsu := I.replacement.smooth_err_unif lam E b L f hlam0 hlam hE hb_pos hf
    have hsg := I.replacement.smooth_err_gauss lam E b L f hlam0 hlam hE hb_pos hf
    have hgl := hL₅ L hL_geL5
    have htri : |T.lapUnif lam E L f - T.lapS1 f| ≤
        |T.lapUnif lam E L f - T.lapSmoothedStep lam E L b f (torusSites L)| +
        |T.lapSmoothedStep lam E L b f (torusSites L) - T.lapSmoothedStep lam E L b f 0| +
        |T.lapGauss lam E L f - T.lapSmoothedStep lam E L b f 0| +
        |T.lapGauss lam E L f - T.lapS1 f| := by
      have h1 : |T.lapUnif lam E L f - T.lapS1 f| ≤
          |T.lapUnif lam E L f - T.lapSmoothedStep lam E L b f (torusSites L)| +
          |T.lapSmoothedStep lam E L b f (torusSites L) - T.lapS1 f| := by
        simpa [sub_add_sub_cancel] using abs_add_le
          (T.lapUnif lam E L f - T.lapSmoothedStep lam E L b f (torusSites L))
          (T.lapSmoothedStep lam E L b f (torusSites L) - T.lapS1 f)
      have h2 : |T.lapSmoothedStep lam E L b f (torusSites L) - T.lapS1 f| ≤
          |T.lapSmoothedStep lam E L b f (torusSites L) - T.lapSmoothedStep lam E L b f 0| +
          |T.lapSmoothedStep lam E L b f 0 - T.lapS1 f| := by
        simpa [sub_add_sub_cancel] using abs_add_le
          (T.lapSmoothedStep lam E L b f (torusSites L) - T.lapSmoothedStep lam E L b f 0)
          (T.lapSmoothedStep lam E L b f 0 - T.lapS1 f)
      have h3 : |T.lapSmoothedStep lam E L b f 0 - T.lapS1 f| ≤
          |T.lapSmoothedStep lam E L b f 0 - T.lapGauss lam E L f| +
          |T.lapGauss lam E L f - T.lapS1 f| := by
        simpa [sub_add_sub_cancel] using abs_add_le
          (T.lapSmoothedStep lam E L b f 0 - T.lapGauss lam E L f)
          (T.lapGauss lam E L f - T.lapS1 f)
      rw [abs_sub_comm (T.lapSmoothedStep lam E L b f 0) (T.lapGauss lam E L f)] at h3
      linarith
    linarith

theorem theorem_1_1_factorial_moments_of (T : AndersonTheory) (I : PaperInputs T)
    (h1a : ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ lam : ℝ, 0 < lam → lam < lam₀ →
        ContinuousOn (T.rho lam) (I3 T.e₂) ∧
        (∀ E : ℝ, E ∈ I3 T.e₂ → 0 < T.rho lam E) ∧
        (∀ E : ℝ, E ∈ I3 T.e₂ → VagueConvViaLaplace (T.lapUnif lam E) T.lapS1))
    (h61 : ∀ lam : ℝ, 0 < lam → lam < T.lam₀ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (L : ℕ) [NeZero L] (law : ComparisonLaw L) (minor : Finset (Torus3 L))
          (E : ℝ) (J : BoundedInterval) (k : ℕ),
          HasValidComparisonScale L lam → law.IsValid → E ∈ I3 T.e₂ → 1 ≤ k →
          0 ≤ T.expectedCountFact L law minor lam E J k ∧
          T.expectedCountFact L law minor lam E J k ≤ (C * J.length) ^ k) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ (lam E : ℝ) (k : ℕ) (O : (Fin k → ℝ) → ℝ),
        0 < lam → lam < lam₀ → E ∈ I3 T.e₂ → 1 ≤ k → IsCompactContK k O →
        TendstoAtTopReal (fun L => T.factMomUnif lam E L k O) (T.factMomS1 k O) := by
  rcases h1a with ⟨lam₁, hlam₁_pos, h1a_body⟩
  refine ⟨min lam₁ T.lam₀, lt_min hlam₁_pos T.hlam₀, ?_⟩
  intro lam E k O hlam0 hlam hE hk hO
  have hlam_lt1 : lam < lam₁ := lt_of_lt_of_le hlam (min_le_left _ _)
  have hlam_lt0 : lam < T.lam₀ := lt_of_lt_of_le hlam (min_le_right _ _)
  have hvague := (h1a_body lam hlam0 hlam_lt1).2.2 E hE
  rcases h61 lam hlam0 hlam_lt0 with ⟨C, hC_pos, hC_bound⟩
  have hunif_bound : ∃ C : ℝ, 0 < C ∧ ∀ (J : BoundedInterval) (k : ℕ) (L : ℕ) [NeZero L],
      HasValidComparisonScale L lam → 1 ≤ k →
      T.expectedCountFact L (ComparisonLaw.mixed ∅) Finset.univ lam E J k ≤ (C * J.length) ^ k :=
    ⟨C, hC_pos, fun J k L _ hsc hk' =>
      (hC_bound L (ComparisonLaw.mixed ∅) Finset.univ E J k hsc trivial hE hk').2⟩
  exact I.replacement.vague_and_bounds_imply_factMom lam E hlam0 hlam_lt0 hE hvague hunif_bound k O hk hO

theorem corollary_1_2_window_spacings_of (T : AndersonTheory) (I : PaperInputs T)
    (h1a : ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ lam : ℝ, 0 < lam → lam < lam₀ →
        ContinuousOn (T.rho lam) (I3 T.e₂) ∧
        (∀ E : ℝ, E ∈ I3 T.e₂ → 0 < T.rho lam E) ∧
        (∀ E : ℝ, E ∈ I3 T.e₂ → VagueConvViaLaplace (T.lapUnif lam E) T.lapS1))
    (h61 : ∀ lam : ℝ, 0 < lam → lam < T.lam₀ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (L : ℕ) [NeZero L] (law : ComparisonLaw L) (minor : Finset (Torus3 L))
          (E : ℝ) (J : BoundedInterval) (k : ℕ),
          HasValidComparisonScale L lam → law.IsValid → E ∈ I3 T.e₂ → 1 ≤ k →
          0 ≤ T.expectedCountFact L law minor lam E J k ∧
          T.expectedCountFact L law minor lam E J k ≤ (C * J.length) ^ k) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ (lam E : ℝ) (J : BoundedInterval) (φ : ℝ → ℝ),
        0 < lam → lam < lam₀ → E ∈ I3 T.e₂ → 0 < J.length → IsBoundedCont φ →
        TendstoAtTopReal
          (fun L => T.expectedWindowGapSum lam E L J φ / T.expectedWindowCount lam E L J)
          (T.nuIntegral φ) := by
  rcases h1a with ⟨lam₁, hlam₁_pos, h1a_body⟩
  refine ⟨min lam₁ T.lam₀, lt_min hlam₁_pos T.hlam₀, ?_⟩
  intro lam E J φ hlam0 hlam hE hJpos hφ
  have hlam_lt1 : lam < lam₁ := lt_of_lt_of_le hlam (min_le_left _ _)
  have hlam_lt0 : lam < T.lam₀ := lt_of_lt_of_le hlam (min_le_right _ _)
  have hvague := (h1a_body lam hlam0 hlam_lt1).2.2 E hE
  rcases h61 lam hlam0 hlam_lt0 with ⟨C, hC_pos, hC_bound⟩
  have hunif_bound : ∃ C : ℝ, 0 < C ∧ ∀ (J' : BoundedInterval) (k : ℕ) (L : ℕ) [NeZero L],
      HasValidComparisonScale L lam → 1 ≤ k →
      T.expectedCountFact L (ComparisonLaw.mixed ∅) Finset.univ lam E J' k ≤ (C * J'.length) ^ k :=
    ⟨C, hC_pos, fun J' k L _ hsc hk' =>
      (hC_bound L (ComparisonLaw.mixed ∅) Finset.univ E J' k hsc trivial hE hk').2⟩
  have hnum := I.gaps.window_gap_sum_conv lam E J φ hlam0 hlam_lt0 hE hJpos hφ hvague hunif_bound
  have hden := I.gaps.window_count_conv lam E J hlam0 hlam_lt0 hE hJpos hvague hunif_bound
  intro ε hε
  set len : ℝ := J.length
  set ν : ℝ := T.nuIntegral φ
  have hδ₁_pos : 0 < ε * len / 4 := by positivity
  have hδ₂_pos : 0 < min (len / 2) (ε * len / (4 * (|ν| + 1))) :=
    lt_min (by linarith) (by positivity)
  rcases hnum (ε * len / 4) hδ₁_pos with ⟨L₁, hL₁⟩
  rcases hden (min (len / 2) (ε * len / (4 * (|ν| + 1)))) hδ₂_pos with ⟨L₂, hL₂⟩
  refine ⟨max L₁ L₂, fun L hL => ?_⟩
  have h1 := hL₁ L (le_trans (le_max_left _ _) hL)
  have h2 := hL₂ L (le_trans (le_max_right _ _) hL)
  have h2a : |T.expectedWindowCount lam E L J - len| < len / 2 :=
    lt_of_lt_of_le h2 (min_le_left _ _)
  have h2b : |T.expectedWindowCount lam E L J - len| < ε * len / (4 * (|ν| + 1)) :=
    lt_of_lt_of_le h2 (min_le_right _ _)
  have hden_ge : len / 2 < T.expectedWindowCount lam E L J := by
    have := (abs_lt.mp h2a).1
    linarith
  have hden_pos : 0 < T.expectedWindowCount lam E L J := by linarith
  have hident :
      T.expectedWindowGapSum lam E L J φ / T.expectedWindowCount lam E L J - ν =
      ((T.expectedWindowGapSum lam E L J φ - len * ν) -
        ν * (T.expectedWindowCount lam E L J - len)) / T.expectedWindowCount lam E L J := by
    field_simp [ne_of_gt hden_pos]
    ring
  rw [hident, abs_div, abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
  have htri :
      |(T.expectedWindowGapSum lam E L J φ - len * ν) -
        ν * (T.expectedWindowCount lam E L J - len)| ≤
      |T.expectedWindowGapSum lam E L J φ - len * ν| +
        |ν| * |T.expectedWindowCount lam E L J - len| := by
    calc _ ≤ |T.expectedWindowGapSum lam E L J φ - len * ν| +
             |ν * (T.expectedWindowCount lam E L J - len)| := abs_sub _ _
      _ = _ := by rw [abs_mul]
  have hterm2 : |ν| * |T.expectedWindowCount lam E L J - len| ≤ ε * len / 4 := by
    have hmul : (|ν| + 1) * |T.expectedWindowCount lam E L J - len| <
        (|ν| + 1) * (ε * len / (4 * (|ν| + 1))) :=
      mul_lt_mul_of_pos_left h2b (by positivity)
    have hcancel : (|ν| + 1) * (ε * len / (4 * (|ν| + 1))) = ε * len / 4 := by
      field_simp [show |ν| + 1 ≠ 0 by positivity]
    have hnn : 0 ≤ |T.expectedWindowCount lam E L J - len| := abs_nonneg _
    nlinarith
  nlinarith

theorem corollary_1_2_straddling_gap_of (T : AndersonTheory) (I : PaperInputs T)
    (h1a : ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ lam : ℝ, 0 < lam → lam < lam₀ →
        ContinuousOn (T.rho lam) (I3 T.e₂) ∧
        (∀ E : ℝ, E ∈ I3 T.e₂ → 0 < T.rho lam E) ∧
        (∀ E : ℝ, E ∈ I3 T.e₂ → VagueConvViaLaplace (T.lapUnif lam E) T.lapS1)) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ (lam E missingVal : ℝ) (φ : ℝ → ℝ),
        0 < lam → lam < lam₀ → E ∈ I3 T.e₂ → IsBoundedCont φ →
        TendstoAtTopReal (fun L => T.expectedStraddlingGap lam E L missingVal φ)
          (T.nuWeightedIntegral (fun s => s) φ) := by
  rcases h1a with ⟨lam₁, hlam₁_pos, h1a_body⟩
  refine ⟨min lam₁ T.lam₀, lt_min hlam₁_pos T.hlam₀, ?_⟩
  intro lam E missingVal φ hlam0 hlam hE hφ
  have hlam_lt1 : lam < lam₁ := lt_of_lt_of_le hlam (min_le_left _ _)
  have hlam_lt0 : lam < T.lam₀ := lt_of_lt_of_le hlam (min_le_right _ _)
  have hvague := (h1a_body lam hlam0 hlam_lt1).2.2 E hE
  have hconv := I.gaps.straddling_gap_conv_weighted lam E missingVal φ hlam0 hlam_lt0 hE hφ hvague
  have hweight : T.nuWeightedIntegral (fun s => ∫ x : ℝ, overlapLength s x) φ =
      T.nuWeightedIntegral (fun s => s) φ :=
    T.nuWeightedIntegral_congr_nonneg _ _ φ (fun s hs => cor_1_2_length_bias_integral s hs)
  rwa [hweight] at hconv

/-! ### Part IV: Non-Vacuity Consistency Witness -/

theorem anderson_theory_nonvacuous :
    ∃ T : AndersonTheory, Nonempty (PaperInputs T) := by
  let T : AndersonTheory :=
    { e₂ := (1 : ℝ) / 200
      he₂ := ⟨by norm_num, by norm_num⟩
      lam₀ := 1
      hlam₀ := by norm_num
      rho := fun _ _ => 1
      lapUnif := fun _ _ _ _ => 0
      lapGauss := fun _ _ _ _ => 0
      lapDeformedGOE := fun _ _ _ _ => 0
      lapGOE := fun _ _ => 0
      lapS1 := fun _ => 0
      lapSmoothedStep := fun _ _ _ _ _ _ => 0
      smoothingL1Err := fun b _ => b
      factMomUnif := fun _ _ _ _ _ => 0
      factMomS1 := fun _ _ => 0
      expectedCountFact := fun _ _ _ _ _ _ k => if k = 0 then 1 else 0
      expectedWindowGapSum := fun _ _ _ _ _ => 0
      expectedWindowCount := fun _ _ _ J => J.length
      nuIntegral := fun _ => 0
      expectedStraddlingGap := fun _ _ _ _ _ => 0
      nuWeightedIntegral := fun _ _ => 0
      nuWeightedIntegral_congr_nonneg := fun _ _ _ _ => rfl }
  refine ⟨T, ⟨{
    dos :=
      { rho_continuous_on := fun _ _ _ => continuousOn_const
        rho_bounds := fun _ _ _ => ⟨1, 1, by norm_num, le_rfl, fun _ _ => ⟨le_rfl, le_rfl⟩⟩ }
    auxGauss :=
      { deformed_goe_coupling_and_unfolding := fun _ _ _ _ _ _ _ ε hε =>
          ⟨0, fun _ _ => by simp [T, hε]⟩
        lsy_fixed_energy_comparison := fun _ _ _ _ _ _ _ ε hε =>
          ⟨0, fun _ _ => by simp [T, hε]⟩
        vv_apsss_goe_limit := fun _ _ ε hε =>
          ⟨0, fun _ _ => by simp [T, hε]⟩ }
    counts :=
      { C_dens := fun _ => 1
        hC_dens_pos := fun _ _ _ => by norm_num
        count_fact_zero := fun _ _ _ _ _ _ => rfl
        count_fact_minor_step := fun L _ law minor lam E J k _ _ _ _ _ _ => by
          refine ⟨by simp [T], ?_⟩
          simp only [T, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          apply Finset.sum_nonneg
          intro x _
          have hJnn : 0 ≤ J.length := sub_nonneg.mpr J.hab
          split_ifs <;> positivity }
    replacement :=
      { C_smooth := fun _ => 1
        hC_smooth_pos := fun _ _ _ => by norm_num
        smooth_err_gauss := fun _ _ b _ _ _ _ _ hb _ => by simp [T, le_of_lt hb]
        smooth_err_unif := fun _ _ b _ _ _ _ _ hb _ => by simp [T, le_of_lt hb]
        smooth_l1_vanishes := fun _ _ δ hδ => ⟨δ / 2, by linarith, by simp [T]; linarith⟩
        single_site_step_bound := fun _ _ _ _ _ _ _ _ _ _ _ _ =>
          ⟨0, fun _ => 0, 0, le_rfl, fun ε hε => ⟨0, fun _ _ => by simp [hε]⟩,
            fun _ _ _ _ _ _ => by simp [T]⟩
        vague_and_bounds_imply_factMom := fun _ _ _ _ _ _ _ _ _ _ _ ε hε =>
          ⟨0, fun _ _ => by simp [T, hε]⟩ }
    gaps :=
      { window_gap_sum_conv := fun _ _ _ _ _ _ _ _ _ _ _ ε hε =>
          ⟨0, fun _ _ => by simp [T, hε]⟩
        window_count_conv := fun _ _ _ _ _ _ _ _ _ ε hε =>
          ⟨0, fun _ _ => by simp [T, hε]⟩
        straddling_gap_conv_weighted := fun _ _ _ _ _ _ _ _ _ ε hε =>
          ⟨0, fun _ _ => by simp [T, hε]⟩ }
  }⟩⟩

end Anderson3DGOE.Proofs
