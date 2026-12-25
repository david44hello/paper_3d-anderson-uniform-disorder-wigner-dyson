-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Defs.ConcreteModel
public import Anderson3DGOE.Concrete.Lemma61
public import Anderson3DGOE.Concrete.StageInterfaces
public import Anderson3DGOE.Concrete.Section6FactMom
public import Anderson3DGOE.Concrete.GapHelpers
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

namespace Anderson3DGOE.Concrete

open scoped BigOperators ENNReal
open MeasureTheory

/-! ### Void-Probability Convergence, Mean-Count Convergence, and `𝒮_1` Stationarity / Palm Identities -/

/-! #### 1. Zero-Probability Endpoints and Interval Void-Probability Convergence -/

theorem ae_notMem_pts_S1 (S1 : ConcreteSine1) (x₀ : ℝ) :
    ∀ᵐ ω ∂S1.prob, x₀ ∉ S1.pts ω := by
  rw [ae_iff]
  simp only [Classical.not_not]
  have hle : ∀ n : ℕ, S1.prob {ω : S1.Ω | x₀ ∈ S1.pts ω} ≤ ENNReal.ofReal (2 / ((n : ℝ) + 1)) := by
    intro n
    set δ : ℝ := 1 / ((n : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    set I : BoundedInterval := BoundedInterval.mkIcc (x₀ - δ) (x₀ + δ) (by linarith)
    have hsub : {ω : S1.Ω | x₀ ∈ S1.pts ω} ⊆ {ω : S1.Ω | (1 : ℝ) ≤ (S1.count ω I : ℝ)} := by
      intro ω hω
      have hmem : x₀ ∈ (S1.pts_finite ω I).toFinset :=
        (S1.pts_finite ω I).mem_toFinset.mpr ⟨hω, by
          simp [I, BoundedInterval.mkIcc, BoundedInterval.toSet]; linarith⟩
      have hpos : 1 ≤ S1.count ω I := Finset.card_pos.mpr ⟨x₀, hmem⟩
      exact_mod_cast hpos
    have hInt : Integrable (fun ω => (S1.count ω I : ℝ)) S1.prob := by
      have h1 := (S1.factorial_bound I 1 (le_rfl)).1
      simpa [ConcreteSine1.count, fallingFactorial] using h1
    have hMarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω => Nat.cast_nonneg (α := ℝ) (S1.count ω I)) hInt (1 : ℝ)
    rw [one_mul, MeasureTheory.measureReal_def] at hMarkov
    have hmean : (∫ ω, (S1.count ω I : ℝ) ∂S1.prob) = 2 / ((n : ℝ) + 1) := by
      unfold ConcreteSine1.count
      rw [S1.unit_intensity I]
      simp [I, BoundedInterval.mkIcc, BoundedInterval.length, δ]
      ring
    rw [hmean] at hMarkov
    calc S1.prob {ω : S1.Ω | x₀ ∈ S1.pts ω}
        ≤ S1.prob {ω : S1.Ω | (1 : ℝ) ≤ (S1.count ω I : ℝ)} := measure_mono hsub
      _ = ENNReal.ofReal (S1.prob {ω : S1.Ω | (1 : ℝ) ≤ (S1.count ω I : ℝ)}).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (2 / ((n : ℝ) + 1)) := ENNReal.ofReal_le_ofReal hMarkov
  have htend : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (2 / ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  exact le_antisymm (ge_of_tendsto' htend hle) zero_le

theorem ae_notMem_pts_unif (L : ℕ) [NeZero L] (lam E rhoE : ℝ)
    (hlam0 : 0 < lam) (hscale : HasValidComparisonScale L lam) (hrho_pos : 0 < rhoE) (x₀ : ℝ) :
    ∀ᵐ V ∂(uniformProductLaw L lam), ∀ i : Torus3 L, unfoldedEigenvalues L E rhoE V i ≠ x₀ := by
  classical
  haveI : IsProbabilityMeasure (uniformProductLaw L lam) := isProbabilityMeasure_uniformProductLaw L lam hlam0
  set J_cut := residualIndexSeq lam L
  have hJ_cut : IsResidualScale (torusSites L) lam J_cut := isResidualScale_residualIndexSeq hlam0 L hscale
  have hunif_eq : uniformProductLaw L lam = comparisonProductLaw L (.mixed ∅) lam J_cut := by
    unfold uniformProductLaw comparisonProductLaw; congr 1
  rw [ae_iff]
  simp only [Classical.not_forall, Classical.not_not]
  have hle : ∀ n : ℕ, uniformProductLaw L lam {V | ∃ i : Torus3 L, unfoldedEigenvalues L E rhoE V i = x₀} ≤
      ENNReal.ofReal ((4 / (lam * rhoE)) * (2 / ((n : ℝ) + 1))) := by
    intro n
    set δ : ℝ := 1 / ((n : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    set I : BoundedInterval := BoundedInterval.mkIcc (x₀ - δ) (x₀ + δ) (by linarith)
    have hsub : {V | ∃ i : Torus3 L, unfoldedEigenvalues L E rhoE V i = x₀} ⊆
        {V | (1 : ℝ) ≤ (unfoldedMinorCount L Finset.univ E rhoE I V : ℝ)} := by
      rintro V ⟨i₀, hi₀⟩
      change (1 : ℝ) ≤ (unfoldedMinorCount L Finset.univ E rhoE I V : ℝ)
      rw [← card_unfoldedEigenvalues_eq_unfoldedMinorCount L V E rhoE I]
      have hmem : i₀ ∈ Finset.univ.filter fun i : Torus3 L => unfoldedEigenvalues L E rhoE V i ∈ I.toSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hi₀]; simp [I, BoundedInterval.mkIcc, BoundedInterval.toSet]; linarith⟩
      exact_mod_cast Finset.card_pos.mpr ⟨i₀, hmem⟩
    have hInt : Integrable (fun V => (unfoldedMinorCount L Finset.univ E rhoE I V : ℝ)) (uniformProductLaw L lam) := by
      rw [hunif_eq]
      have h1 := integrable_fallingFactorial_unfoldedMinorCount L (.mixed ∅) Finset.univ lam E rhoE J_cut
        hlam0 hrho_pos I 1
      simpa [fallingFactorial] using h1
    have hMarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun V => Nat.cast_nonneg (α := ℝ) (unfoldedMinorCount L Finset.univ E rhoE I V))
      hInt (1 : ℝ)
    rw [one_mul, MeasureTheory.measureReal_def] at hMarkov
    have h61 : (∫ V, (unfoldedMinorCount L Finset.univ E rhoE I V : ℝ) ∂(uniformProductLaw L lam)) ≤
        (4 / (lam * rhoE)) * (2 / ((n : ℝ) + 1)) := by
      rw [hunif_eq]
      have h := (concrete_lem_6_1_factorial_counts L (.mixed ∅) lam E rhoE J_cut hlam0 hscale hJ_cut trivial
        hrho_pos I 1 Finset.univ).2
      unfold concreteExpectedFallingCount at h
      simp only [fallingFactorial, Nat.descFactorial_one, pow_one] at h
      have hlen : I.length = 2 / ((n : ℝ) + 1) := by
        simp [I, BoundedInterval.mkIcc, BoundedInterval.length, δ]; ring
      rw [hlen] at h
      exact h
    calc uniformProductLaw L lam {V | ∃ i : Torus3 L, unfoldedEigenvalues L E rhoE V i = x₀}
        ≤ uniformProductLaw L lam {V | (1 : ℝ) ≤ (unfoldedMinorCount L Finset.univ E rhoE I V : ℝ)} :=
          measure_mono hsub
      _ = ENNReal.ofReal (uniformProductLaw L lam {V | (1 : ℝ) ≤ (unfoldedMinorCount L Finset.univ E rhoE I V : ℝ)}).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal ((4 / (lam * rhoE)) * (2 / ((n : ℝ) + 1))) :=
          ENNReal.ofReal_le_ofReal (le_trans hMarkov h61)
  have htend : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal ((4 / (lam * rhoE)) * (2 / ((n : ℝ) + 1))))
      Filter.atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    have h0 : Filter.Tendsto (fun n : ℕ => (4 / (lam * rhoE)) * (2 / ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := 4 / (lam * rhoE))).mul
        (tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
  exact le_antisymm (ge_of_tendsto' htend hle) zero_le

/-- Helper: valid comparison scale holds for all sufficiently large `L`. -/
theorem eventually_hasValidComparisonScale (lam : ℝ) (hlam0 : 0 < lam) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → HasValidComparisonScale L lam := by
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
  refine ⟨max 1 (max L₄a L₄b), fun L hL => ?_⟩
  have hL_ge1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hL_4a : L₄a ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_4b : L₄b ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hNpos : (0 : ℝ) < (torusSites L : ℝ) := by
    have : 0 < torusSites L := by simp only [torusSites]; positivity
    exact_mod_cast this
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

/-- **Void-probability convergence**: for every closed interval `[a, b]`,
`ℙ_N(𝒳_N([a, b]) = 0) → ℙ_{S1}(S1([a, b]) = 0)` as `L → ∞`. -/
theorem void_prob_tendsto
    (P31 : Prop31Concrete) (S1 : ConcreteSine1)
    (lam E : ℝ) (hlam0 : 0 < lam) (hlam : lam < P31.lam₀) (hE : E ∈ I3 P31.e₂)
    (hvague : VagueConvViaLaplace (concreteUnifLaplace lam E (P31.rho lam E)) S1.laplace)
    (a b : ℝ) (hab : a ≤ b) :
    TendstoAtTopReal
      (fun L => if h : L = 0 then 0 else
        haveI : NeZero L := ⟨h⟩
        (uniformProductLaw L lam {V | unfoldedMinorCount L Finset.univ E (P31.rho lam E)
          (BoundedInterval.mkIcc a b hab) V = 0}).toReal)
      (S1.prob {ω | S1.count ω (BoundedInterval.mkIcc a b hab) = 0}).toReal := by
  classical
  rcases P31.rho_bounds lam hlam0 hlam with ⟨c_lo, _, hc_lo, _, hrb⟩
  set rhoE : ℝ := P31.rho lam E
  have hrho_pos : 0 < rhoE := lt_of_lt_of_le hc_lo (hrb E hE).1
  set I : BoundedInterval := BoundedInterval.mkIcc a b hab
  set C_u : ℝ := 4 / (lam * rhoE)
  set C_max : ℝ := max C_u 1
  have hCmax_pos : 0 < C_max := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  intro ε hε
  set M : ℝ := max 1 (Real.log (7 / ε))
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hexpM : Real.exp (-M) < ε / 6 := by
    have hlog : Real.log (7 / ε) ≤ M := le_max_right _ _
    have h1 : Real.exp (-M) ≤ Real.exp (-Real.log (7 / ε)) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-Real.log (7 / ε)) = ε / 7 := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    linarith
  set δ : ℝ := ε / (13 * C_max)
  have hδ_pos : 0 < δ := by positivity
  have hδ_err : 2 * C_max * δ < ε / 6 := by
    simp only [δ]
    have hden : 0 < 13 * C_max := by positivity
    rw [show 2 * C_max * (ε / (13 * C_max)) = (2 / 13) * ε by field_simp [ne_of_gt hCmax_pos]]
    linarith
  set f := bumpInterval a b δ M
  have hf_props := bumpInterval_props a b δ M hab hδ_pos hM_pos
  set I_L : BoundedInterval := BoundedInterval.mkIco (a - δ) a (by linarith)
  set I_R : BoundedInterval := BoundedInterval.mkIoc b (b + δ) (by linarith)
  -- S1 sandwich: `|ℙ_S1(I void) - S1.laplace f| ≤ exp(-M) + 2 δ`!
  have hS1_void_meas : MeasurableSet {ω : S1.Ω | S1.count ω I = 0} := by
    have heq : {ω : S1.Ω | S1.count ω I = 0} = (fun ω => (S1.count ω I : ℝ)) ⁻¹' {(0 : ℝ)} := by
      ext ω; simp [ConcreteSine1.count]
    rw [heq]
    exact (S1.measurable_count I) (measurableSet_singleton 0)
  have hS1_ind_eq : (S1.prob {ω | S1.count ω I = 0}).toReal =
      ∫ ω, (if S1.count ω I = 0 then (1 : ℝ) else 0) ∂S1.prob := by
    have h1 : (fun ω => if S1.count ω I = 0 then (1 : ℝ) else 0) =
        Set.indicator {ω | S1.count ω I = 0} (fun _ => (1 : ℝ)) := by
      funext ω; by_cases h : S1.count ω I = 0 <;> simp [h]
    rw [h1, MeasureTheory.integral_indicator_const _ hS1_void_meas, smul_eq_mul, mul_one,
        MeasureTheory.measureReal_def]
  have hS1_int_ind : Integrable (fun ω => if S1.count ω I = 0 then (1 : ℝ) else 0) S1.prob := by
    have h1 : (fun ω => if S1.count ω I = 0 then (1 : ℝ) else 0) =
        Set.indicator {ω | S1.count ω I = 0} (fun _ => (1 : ℝ)) := by
      funext ω; by_cases h : S1.count ω I = 0 <;> simp [h]
    rw [h1]; exact (integrable_const (1 : ℝ)).indicator hS1_void_meas
  have hS1_int_exp : Integrable (fun ω => Real.exp (-(S1.linearStat f ω))) S1.prob := by
    have hmeas : Measurable (fun ω => Real.exp (-(S1.linearStat f ω))) :=
      Real.continuous_exp.measurable.comp (S1.measurable_linearStat f hf_props.1).neg
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hnn : 0 ≤ S1.linearStat f ω := by
      set R := max (|a - δ|) (|b + δ|) + 1
      rw [S1.linearStat_eq_finset_sum f R (by positivity) (fun u hu => hf_props.2.2.2 u fun hoo => hu ⟨by
        have := neg_abs_le (a - δ); linarith [le_max_left (|a - δ|) (|b + δ|), hoo.1], by
        have := le_abs_self (b + δ); linarith [le_max_right (|a - δ|) (|b + δ|), hoo.2]⟩) ω]
      exact Finset.sum_nonneg fun x _ => (hf_props.2.1 x).1
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hS1_int_IL : Integrable (fun ω => (S1.count ω I_L : ℝ)) S1.prob := by
    simpa [ConcreteSine1.count, fallingFactorial] using (S1.factorial_bound I_L 1 le_rfl).1
  have hS1_int_IR : Integrable (fun ω => (S1.count ω I_R : ℝ)) S1.prob := by
    simpa [ConcreteSine1.count, fallingFactorial] using (S1.factorial_bound I_R 1 le_rfl).1
  have hS1_sand : ∀ ω : S1.Ω,
      Real.exp (-(S1.linearStat f ω)) ≤ (if S1.count ω I = 0 then (1 : ℝ) else 0) + Real.exp (-M) ∧
      (if S1.count ω I = 0 then (1 : ℝ) else 0) ≤
        Real.exp (-(S1.linearStat f ω)) + (S1.count ω I_L : ℝ) + (S1.count ω I_R : ℝ) := by
    intro ω
    set R := max (|a - δ|) (|b + δ|) + 1
    have hR : 0 < R := by positivity
    have hsupp : ∀ u, u ∉ Set.Icc (-R) R → f u = 0 := fun u hu => hf_props.2.2.2 u fun hoo =>
      hu ⟨by have := neg_abs_le (a - δ); linarith [le_max_left (|a - δ|) (|b + δ|), hoo.1],
          by have := le_abs_self (b + δ); linarith [le_max_right (|a - δ|) (|b + δ|), hoo.2]⟩
    rw [S1.linearStat_eq_finset_sum f R hR hsupp ω]
    set fin := (S1.pts_finite ω (BoundedInterval.mkIcc (-R) R (by linarith))).toFinset
    have hsw := bumpInterval_sandwich_finset fin a b δ M hab hδ_pos hM_pos
    have hsub_card : ∀ (J : BoundedInterval), J.toSet ⊆ Set.Icc (-R) R →
        (fin.filter fun x => x ∈ J.toSet).card = S1.count ω J := by
      intro J hJ
      unfold ConcreteSine1.count
      congr 1
      ext x
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff, fin,
        BoundedInterval.mkIcc, BoundedInterval.toSet, ↓reduceIte, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨hx1, _⟩, hx2⟩ => ⟨hx1, hx2⟩, fun ⟨hx1, hx2⟩ => ⟨⟨hx1, hJ hx2⟩, hx2⟩⟩
    have hcI : (fin.filter fun x => x ∈ Set.Icc a b).card = S1.count ω I := by
      simpa [I, BoundedInterval.mkIcc, BoundedInterval.toSet] using
        hsub_card I fun x hx => ⟨by have := neg_abs_le (a - δ); simp [I, BoundedInterval.mkIcc, BoundedInterval.toSet] at hx; linarith [le_max_left (|a - δ|) (|b + δ|)],
          by have := le_abs_self (b + δ); simp [I, BoundedInterval.mkIcc, BoundedInterval.toSet] at hx; linarith [le_max_right (|a - δ|) (|b + δ|)]⟩
    have hcL : (fin.filter fun x => x ∈ Set.Ico (a - δ) a).card = S1.count ω I_L := by
      simpa [I_L, BoundedInterval.mkIco, BoundedInterval.toSet] using
        hsub_card I_L fun x hx => ⟨by have := neg_abs_le (a - δ); simp [I_L, BoundedInterval.mkIco, BoundedInterval.toSet] at hx; linarith [le_max_left (|a - δ|) (|b + δ|)],
          by have := le_abs_self (b + δ); simp [I_L, BoundedInterval.mkIco, BoundedInterval.toSet] at hx; linarith [le_max_right (|a - δ|) (|b + δ|)]⟩
    have hcR : (fin.filter fun x => x ∈ Set.Ioc b (b + δ)).card = S1.count ω I_R := by
      simpa [I_R, BoundedInterval.mkIoc, BoundedInterval.toSet] using
        hsub_card I_R fun x hx => ⟨by have := neg_abs_le (a - δ); simp [I_R, BoundedInterval.mkIoc, BoundedInterval.toSet] at hx; linarith [le_max_left (|a - δ|) (|b + δ|)],
          by have := le_abs_self (b + δ); simp [I_R, BoundedInterval.mkIoc, BoundedInterval.toSet] at hx; linarith [le_max_right (|a - δ|) (|b + δ|)]⟩
    dsimp only at hsw
    rw [hcI, hcL, hcR] at hsw
    exact hsw
  have hS1_diff : |(S1.prob {ω | S1.count ω I = 0}).toReal - S1.laplace f| < ε / 3 := by
    rw [hS1_ind_eq, abs_lt]
    have hupper : S1.laplace f ≤ (∫ ω, (if S1.count ω I = 0 then (1 : ℝ) else 0) ∂S1.prob) + Real.exp (-M) := by
      unfold ConcreteSine1.laplace
      calc _ ≤ ∫ ω, ((if S1.count ω I = 0 then (1 : ℝ) else 0) + Real.exp (-M)) ∂S1.prob :=
            MeasureTheory.integral_mono hS1_int_exp (hS1_int_ind.add (integrable_const _)) fun ω => (hS1_sand ω).1
        _ = _ := by
            rw [MeasureTheory.integral_add hS1_int_ind (integrable_const _), MeasureTheory.integral_const,
                MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one, one_smul]
    have hlower : (∫ ω, (if S1.count ω I = 0 then (1 : ℝ) else 0) ∂S1.prob) ≤ S1.laplace f + 2 * δ := by
      unfold ConcreteSine1.laplace
      have h12 : Integrable (fun ω => Real.exp (-(S1.linearStat f ω)) + (S1.count ω I_L : ℝ)) S1.prob :=
        hS1_int_exp.add hS1_int_IL
      calc _ ≤ ∫ ω, (Real.exp (-(S1.linearStat f ω)) + (S1.count ω I_L : ℝ) + (S1.count ω I_R : ℝ)) ∂S1.prob :=
            MeasureTheory.integral_mono hS1_int_ind (h12.add hS1_int_IR) fun ω => (hS1_sand ω).2
        _ = (∫ ω, Real.exp (-(S1.linearStat f ω)) ∂S1.prob) +
            (∫ ω, (S1.count ω I_L : ℝ) ∂S1.prob) + (∫ ω, (S1.count ω I_R : ℝ) ∂S1.prob) := by
            rw [MeasureTheory.integral_add h12 hS1_int_IR, MeasureTheory.integral_add hS1_int_exp hS1_int_IL]
        _ = (∫ ω, Real.exp (-(S1.linearStat f ω)) ∂S1.prob) + 2 * δ := by
            unfold ConcreteSine1.count
            rw [S1.unit_intensity I_L, S1.unit_intensity I_R]
            simp [I_L, I_R, BoundedInterval.mkIco, BoundedInterval.mkIoc, BoundedInterval.length]; ring
    have h2δ : 2 * δ ≤ 2 * C_max * δ := by
      have : (1 : ℝ) ≤ C_max := le_max_right _ _
      nlinarith
    constructor <;> linarith
  -- Now get `L` large enough for both `HasValidComparisonScale L lam` and `hvague f`!
  rcases eventually_hasValidComparisonScale lam hlam0 with ⟨L_sc, hL_sc⟩
  rcases hvague f hf_props.1 (ε / 3) (by linarith) with ⟨L_v, hL_v⟩
  refine ⟨max 1 (max L_sc L_v), fun L hL => ?_⟩
  have hL_ne : L ≠ 0 := by have := le_trans (le_max_left _ _) hL; omega
  have : NeZero L := ⟨hL_ne⟩
  have hscale : HasValidComparisonScale L lam := hL_sc L (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL)
  have hLv : |concreteUnifLaplace lam E rhoE L f - S1.laplace f| < ε / 3 :=
    hL_v L (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL)
  simp only [concreteUnifLaplace, hL_ne, ↓reduceDIte] at hLv
  set J_cut := residualIndexSeq lam L
  have hJ_cut : IsResidualScale (torusSites L) lam J_cut := isResidualScale_residualIndexSeq hlam0 L hscale
  set μ := uniformProductLaw L lam
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformProductLaw L lam hlam0
  have hunif_eq : μ = comparisonProductLaw L (.mixed ∅) lam J_cut := by
    unfold μ uniformProductLaw comparisonProductLaw; congr 1
  -- Uniform model sandwich: `|ℙ_μ(I void) - concreteLaplace L μ E rhoE f| < ε / 3`!
  have hU_void_meas : MeasurableSet {V : Torus3 L → ℝ | unfoldedMinorCount L Finset.univ E rhoE I V = 0} := by
    have heq : {V : Torus3 L → ℝ | unfoldedMinorCount L Finset.univ E rhoE I V = 0} =
        (fun V => (unfoldedMinorCount L Finset.univ E rhoE I V : ℝ)) ⁻¹' {(0 : ℝ)} := by
      ext V; simp
    rw [heq]
    exact (measurable_unfoldedMinorCount_real L Finset.univ E rhoE hrho_pos I) (measurableSet_singleton 0)
  have hU_ind_eq : (μ {V | unfoldedMinorCount L Finset.univ E rhoE I V = 0}).toReal =
      ∫ V, (if unfoldedMinorCount L Finset.univ E rhoE I V = 0 then (1 : ℝ) else 0) ∂μ := by
    have h1 : (fun V => if unfoldedMinorCount L Finset.univ E rhoE I V = 0 then (1 : ℝ) else 0) =
        Set.indicator {V | unfoldedMinorCount L Finset.univ E rhoE I V = 0} (fun _ => (1 : ℝ)) := by
      funext V; by_cases h : unfoldedMinorCount L Finset.univ E rhoE I V = 0 <;> simp [h]
    rw [h1, MeasureTheory.integral_indicator_const _ hU_void_meas, smul_eq_mul, mul_one,
        MeasureTheory.measureReal_def]
  have hU_int_ind : Integrable (fun V => if unfoldedMinorCount L Finset.univ E rhoE I V = 0 then (1 : ℝ) else 0) μ := by
    have h1 : (fun V => if unfoldedMinorCount L Finset.univ E rhoE I V = 0 then (1 : ℝ) else 0) =
        Set.indicator {V | unfoldedMinorCount L Finset.univ E rhoE I V = 0} (fun _ => (1 : ℝ)) := by
      funext V; by_cases h : unfoldedMinorCount L Finset.univ E rhoE I V = 0 <;> simp [h]
    rw [h1]; exact (integrable_const (1 : ℝ)).indicator hU_void_meas
  have hU_int_exp : Integrable (fun V => Real.exp (-(∑ i : Torus3 L, f (unfoldedEigenvalues L E rhoE V i)))) μ := by
    have hmeas : Measurable (fun V => Real.exp (-(∑ i : Torus3 L, f (unfoldedEigenvalues L E rhoE V i)))) :=
      Real.continuous_exp.measurable.comp
        (measurable_sum_unfolded_cont L E rhoE hrho_pos f hf_props.1.1 hf_props.1.2.2).neg
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun V => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun i _ => (hf_props.2.1 _).1))
  have hU_int_IL : Integrable (fun V => (unfoldedMinorCount L Finset.univ E rhoE I_L V : ℝ)) μ := by
    rw [hunif_eq]; simpa [fallingFactorial] using
      integrable_fallingFactorial_unfoldedMinorCount L (.mixed ∅) Finset.univ lam E rhoE J_cut hlam0 hrho_pos I_L 1
  have hU_int_IR : Integrable (fun V => (unfoldedMinorCount L Finset.univ E rhoE I_R V : ℝ)) μ := by
    rw [hunif_eq]; simpa [fallingFactorial] using
      integrable_fallingFactorial_unfoldedMinorCount L (.mixed ∅) Finset.univ lam E rhoE J_cut hlam0 hrho_pos I_R 1
  have hU_sand : ∀ V : Torus3 L → ℝ,
      Real.exp (-(∑ i : Torus3 L, f (unfoldedEigenvalues L E rhoE V i))) ≤
        (if unfoldedMinorCount L Finset.univ E rhoE I V = 0 then (1 : ℝ) else 0) + Real.exp (-M) ∧
      (if unfoldedMinorCount L Finset.univ E rhoE I V = 0 then (1 : ℝ) else 0) ≤
        Real.exp (-(∑ i : Torus3 L, f (unfoldedEigenvalues L E rhoE V i))) +
        (unfoldedMinorCount L Finset.univ E rhoE I_L V : ℝ) +
        (unfoldedMinorCount L Finset.univ E rhoE I_R V : ℝ) := by
    intro V
    have hsw := bumpInterval_sandwich_fintype (unfoldedEigenvalues L E rhoE V) a b δ M hab hδ_pos hM_pos
    have hcI : (Finset.univ.filter fun i : Torus3 L => unfoldedEigenvalues L E rhoE V i ∈ Set.Icc a b).card =
        unfoldedMinorCount L Finset.univ E rhoE I V := by
      simpa [I, BoundedInterval.mkIcc, BoundedInterval.toSet] using
        card_unfoldedEigenvalues_eq_unfoldedMinorCount L V E rhoE I
    have hcL : (Finset.univ.filter fun i : Torus3 L => unfoldedEigenvalues L E rhoE V i ∈ Set.Ico (a - δ) a).card =
        unfoldedMinorCount L Finset.univ E rhoE I_L V := by
      simpa [I_L, BoundedInterval.mkIco, BoundedInterval.toSet] using
        card_unfoldedEigenvalues_eq_unfoldedMinorCount L V E rhoE I_L
    have hcR : (Finset.univ.filter fun i : Torus3 L => unfoldedEigenvalues L E rhoE V i ∈ Set.Ioc b (b + δ)).card =
        unfoldedMinorCount L Finset.univ E rhoE I_R V := by
      simpa [I_R, BoundedInterval.mkIoc, BoundedInterval.toSet] using
        card_unfoldedEigenvalues_eq_unfoldedMinorCount L V E rhoE I_R
    dsimp only at hsw
    rw [hcI, hcL, hcR] at hsw
    exact hsw
  have hU_diff : |(μ {V | unfoldedMinorCount L Finset.univ E rhoE I V = 0}).toReal -
      concreteLaplace L μ E rhoE f| < ε / 3 := by
    rw [hU_ind_eq, abs_lt]
    have hupper : concreteLaplace L μ E rhoE f ≤
        (∫ V, (if unfoldedMinorCount L Finset.univ E rhoE I V = 0 then (1 : ℝ) else 0) ∂μ) + Real.exp (-M) := by
      unfold concreteLaplace
      calc _ ≤ ∫ V, ((if unfoldedMinorCount L Finset.univ E rhoE I V = 0 then (1 : ℝ) else 0) + Real.exp (-M)) ∂μ :=
            MeasureTheory.integral_mono hU_int_exp (hU_int_ind.add (integrable_const _)) fun V => (hU_sand V).1
        _ = _ := by
            rw [MeasureTheory.integral_add hU_int_ind (integrable_const _), MeasureTheory.integral_const,
                MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one, one_smul]
    have h61_L : (∫ V, (unfoldedMinorCount L Finset.univ E rhoE I_L V : ℝ) ∂μ) ≤ C_u * δ := by
      rw [hunif_eq]
      have h := (concrete_lem_6_1_factorial_counts L (.mixed ∅) lam E rhoE J_cut hlam0 hscale hJ_cut trivial
        hrho_pos I_L 1 Finset.univ).2
      unfold concreteExpectedFallingCount at h
      simpa [fallingFactorial, I_L, BoundedInterval.mkIco, BoundedInterval.length, C_u] using h
    have h61_R : (∫ V, (unfoldedMinorCount L Finset.univ E rhoE I_R V : ℝ) ∂μ) ≤ C_u * δ := by
      rw [hunif_eq]
      have h := (concrete_lem_6_1_factorial_counts L (.mixed ∅) lam E rhoE J_cut hlam0 hscale hJ_cut trivial
        hrho_pos I_R 1 Finset.univ).2
      unfold concreteExpectedFallingCount at h
      simpa [fallingFactorial, I_R, BoundedInterval.mkIoc, BoundedInterval.length, C_u] using h
    have hlower : (∫ V, (if unfoldedMinorCount L Finset.univ E rhoE I V = 0 then (1 : ℝ) else 0) ∂μ) ≤
        concreteLaplace L μ E rhoE f + 2 * C_u * δ := by
      unfold concreteLaplace
      have h12 : Integrable (fun V => Real.exp (-(∑ i : Torus3 L, f (unfoldedEigenvalues L E rhoE V i))) +
          (unfoldedMinorCount L Finset.univ E rhoE I_L V : ℝ)) μ := hU_int_exp.add hU_int_IL
      calc _ ≤ ∫ V, (Real.exp (-(∑ i : Torus3 L, f (unfoldedEigenvalues L E rhoE V i))) +
              (unfoldedMinorCount L Finset.univ E rhoE I_L V : ℝ) +
              (unfoldedMinorCount L Finset.univ E rhoE I_R V : ℝ)) ∂μ :=
            MeasureTheory.integral_mono hU_int_ind (h12.add hU_int_IR) fun V => (hU_sand V).2
        _ = (∫ V, Real.exp (-(∑ i : Torus3 L, f (unfoldedEigenvalues L E rhoE V i))) ∂μ) +
            (∫ V, (unfoldedMinorCount L Finset.univ E rhoE I_L V : ℝ) ∂μ) +
            (∫ V, (unfoldedMinorCount L Finset.univ E rhoE I_R V : ℝ) ∂μ) := by
            rw [MeasureTheory.integral_add h12 hU_int_IR, MeasureTheory.integral_add hU_int_exp hU_int_IL]
        _ ≤ _ := by linarith
    have h2Cu : 2 * C_u * δ ≤ 2 * C_max * δ := by
      have : C_u ≤ C_max := le_max_left _ _
      nlinarith
    constructor <;> linarith
  dsimp only
  simp only [hL_ne, ↓reduceDIte]
  have htri : |(μ {V | unfoldedMinorCount L Finset.univ E rhoE I V = 0}).toReal -
        (S1.prob {ω | S1.count ω I = 0}).toReal| ≤
      |(μ {V | unfoldedMinorCount L Finset.univ E rhoE I V = 0}).toReal - concreteLaplace L μ E rhoE f| +
      |concreteLaplace L μ E rhoE f - S1.laplace f| +
      |(S1.prob {ω | S1.count ω I = 0}).toReal - S1.laplace f| := by
    set x1 := (μ {V | unfoldedMinorCount L Finset.univ E rhoE I V = 0}).toReal
    set x2 := concreteLaplace L μ E rhoE f
    set x3 := S1.laplace f
    set x4 := (S1.prob {ω | S1.count ω I = 0}).toReal
    have h1 : |x1 - x4| ≤ |x1 - x2| + |x2 - x4| := by
      simpa [sub_add_sub_cancel] using abs_add_le (x1 - x2) (x2 - x4)
    have h2 : |x2 - x4| ≤ |x2 - x3| + |x3 - x4| := by
      simpa [sub_add_sub_cancel] using abs_add_le (x2 - x3) (x3 - x4)
    rw [abs_sub_comm x3 x4] at h2
    linarith
  linarith

/-- **Mean count convergence**: for every bounded interval `J`,
`𝔼_N[𝒳_N(J)] → |J|` as `L → ∞`. -/
theorem mean_count_tendsto
    (P31 : Prop31Concrete) (S1 : ConcreteSine1)
    (lam E : ℝ) (hlam0 : 0 < lam) (hlam : lam < P31.lam₀) (hE : E ∈ I3 P31.e₂)
    (hvague : VagueConvViaLaplace (concreteUnifLaplace lam E (P31.rho lam E)) S1.laplace)
    (J : BoundedInterval) :
    TendstoAtTopReal
      (fun L => if h : L = 0 then 0 else
        haveI : NeZero L := ⟨h⟩
        ∫ V, (unfoldedMinorCount L Finset.univ E (P31.rho lam E) J V : ℝ) ∂(uniformProductLaw L lam))
      J.length := by
  classical
  rcases P31.rho_bounds lam hlam0 hlam with ⟨c_lo, _, hc_lo, _, hrb⟩
  set rhoE : ℝ := P31.rho lam E
  have hrho_pos : 0 < rhoE := lt_of_lt_of_le hc_lo (hrb E hE).1
  set C_u : ℝ := 4 / (lam * rhoE)
  set C_max : ℝ := max C_u 1
  have hCmax_pos : 0 < C_max := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  intro ε hε
  set δ : ℝ := ε / (7 * C_max)
  have hδ_pos : 0 < δ := by positivity
  have hδ_err : 2 * C_max * δ < ε / 3 := by
    simp only [δ]
    rw [show 2 * C_max * (ε / (7 * C_max)) = (2 / 7) * ε by field_simp [ne_of_gt hCmax_pos]]
    linarith
  set f := bumpInterval J.a J.b δ 1
  have hf_props := bumpInterval_props J.a J.b δ 1 J.hab hδ_pos (by norm_num)
  set I_L : BoundedInterval := BoundedInterval.mkIcc (J.a - δ) J.a (by linarith)
  set I_R : BoundedInterval := BoundedInterval.mkIcc J.b (J.b + δ) (by linarith)
  -- `laplace_to_product_moment` with `m = 1` gives `𝔼_N[𝒳_N(f)] → 𝔼_{S1}[S1(f)]`!
  have hm1 := laplace_to_product_moment P31 S1 lam E hlam0 hlam hE hvague 1 (fun _ => f) (fun _ => hf_props.1)
  rcases hm1 (ε / 3) (by linarith) with ⟨L_m, hL_m⟩
  rcases eventually_hasValidComparisonScale lam hlam0 with ⟨L_sc, hL_sc⟩
  -- Compare `S1.linearStat f` with `S1.count ω J`:
  have hS1_pt : ∀ ω : S1.Ω,
      (S1.count ω J : ℝ) ≤ S1.linearStat f ω ∧
      S1.linearStat f ω ≤ (S1.count ω J : ℝ) + (S1.count ω I_L : ℝ) + (S1.count ω I_R : ℝ) := by
    intro ω
    set R := max (|J.a - δ|) (|J.b + δ|) + 1
    have hR : 0 < R := by positivity
    have hsupp : ∀ u, u ∉ Set.Icc (-R) R → f u = 0 := fun u hu => hf_props.2.2.2 u fun hoo =>
      hu ⟨by have := neg_abs_le (J.a - δ); linarith [le_max_left (|J.a - δ|) (|J.b + δ|), hoo.1],
          by have := le_abs_self (J.b + δ); linarith [le_max_right (|J.a - δ|) (|J.b + δ|), hoo.2]⟩
    rw [S1.linearStat_eq_finset_sum f R hR hsupp ω]
    set fin := (S1.pts_finite ω (BoundedInterval.mkIcc (-R) R (by linarith))).toFinset
    have hcard_eq : ∀ K : BoundedInterval, K.toSet ⊆ Set.Icc (-R) R →
        (S1.count ω K : ℝ) = ∑ x ∈ fin, if x ∈ K.toSet then (1 : ℝ) else 0 := by
      intro K hK
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1; unfold ConcreteSine1.count; congr 1
      ext x
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff, fin,
        BoundedInterval.mkIcc, BoundedInterval.toSet, ↓reduceIte, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hx1, hx2⟩ => ⟨⟨hx1, hK hx2⟩, hx2⟩, fun ⟨⟨hx1, _⟩, hx2⟩ => ⟨hx1, hx2⟩⟩
    have hJ_sub : J.toSet ⊆ Set.Icc (-R) R := fun x hx => by
      have h1 : J.a ≤ x := by cases hlc : J.leftClosed <;> simp [BoundedInterval.toSet, hlc] at hx <;> linarith
      have h2 : x ≤ J.b := by cases hrc : J.rightClosed <;> simp [BoundedInterval.toSet, hrc] at hx <;> linarith
      exact ⟨by have := neg_abs_le (J.a - δ); linarith [le_max_left (|J.a - δ|) (|J.b + δ|)],
             by have := le_abs_self (J.b + δ); linarith [le_max_right (|J.a - δ|) (|J.b + δ|)]⟩
    have hIL_sub : I_L.toSet ⊆ Set.Icc (-R) R := fun x hx => by
      simp [I_L, BoundedInterval.mkIcc, BoundedInterval.toSet] at hx
      exact ⟨by have := neg_abs_le (J.a - δ); linarith [le_max_left (|J.a - δ|) (|J.b + δ|)],
             by have := le_abs_self (J.b + δ); linarith [le_max_right (|J.a - δ|) (|J.b + δ|), J.hab]⟩
    have hIR_sub : I_R.toSet ⊆ Set.Icc (-R) R := fun x hx => by
      simp [I_R, BoundedInterval.mkIcc, BoundedInterval.toSet] at hx
      exact ⟨by have := neg_abs_le (J.a - δ); linarith [le_max_left (|J.a - δ|) (|J.b + δ|), J.hab],
             by have := le_abs_self (J.b + δ); linarith [le_max_right (|J.a - δ|) (|J.b + δ|)]⟩
    rw [hcard_eq J hJ_sub, hcard_eq I_L hIL_sub, hcard_eq I_R hIR_sub, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    constructor
    · refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : x ∈ J.toSet
      · simp only [hx, ↓reduceIte]
        have h1 : J.a ≤ x := by cases hlc : J.leftClosed <;> simp [BoundedInterval.toSet, hlc] at hx <;> linarith
        have h2 : x ≤ J.b := by cases hrc : J.rightClosed <;> simp [BoundedInterval.toSet, hrc] at hx <;> linarith
        dsimp only [f]; rw [hf_props.2.2.1 x ⟨h1, h2⟩]
      · simp only [hx, ↓reduceIte]; exact (hf_props.2.1 x).1
    · refine Finset.sum_le_sum fun x _ => ?_
      by_cases hoo : x ∈ Set.Ioo (J.a - δ) (J.b + δ)
      · by_cases hxa : x ≤ J.a
        · have hxL : x ∈ I_L.toSet := by
            simp [I_L, BoundedInterval.mkIcc, BoundedInterval.toSet]
            constructor <;> linarith [hoo.1]
          simp only [hxL, ↓reduceIte]
          have h1 : f x ≤ 1 := (hf_props.2.1 x).2
          have h2 : (0 : ℝ) ≤ (if x ∈ J.toSet then 1 else 0) := by split_ifs <;> norm_num
          have h3 : (0 : ℝ) ≤ (if x ∈ I_R.toSet then 1 else 0) := by split_ifs <;> norm_num
          linarith
        · by_cases hxb : J.b ≤ x
          · have hxR : x ∈ I_R.toSet := by
              simp [I_R, BoundedInterval.mkIcc, BoundedInterval.toSet]
              constructor <;> linarith [hoo.2]
            simp only [hxR, ↓reduceIte]
            have h1 : f x ≤ 1 := (hf_props.2.1 x).2
            have h2 : (0 : ℝ) ≤ (if x ∈ J.toSet then 1 else 0) := by split_ifs <;> norm_num
            have h3 : (0 : ℝ) ≤ (if x ∈ I_L.toSet then 1 else 0) := by split_ifs <;> norm_num
            linarith
          · have hxJ : x ∈ J.toSet := by
              cases hlc : J.leftClosed <;> cases hrc : J.rightClosed <;>
                simp [BoundedInterval.toSet, hlc, hrc] <;> constructor <;> linarith
            simp only [hxJ, ↓reduceIte]
            have h1 : f x ≤ 1 := (hf_props.2.1 x).2
            have h2 : (0 : ℝ) ≤ (if x ∈ I_L.toSet then 1 else 0) := by split_ifs <;> norm_num
            have h3 : (0 : ℝ) ≤ (if x ∈ I_R.toSet then 1 else 0) := by split_ifs <;> norm_num
            linarith
      · dsimp only [f]; rw [hf_props.2.2.2 x hoo]
        have h1 : (0 : ℝ) ≤ (if x ∈ J.toSet then 1 else 0) := by split_ifs <;> norm_num
        have h2 : (0 : ℝ) ≤ (if x ∈ I_L.toSet then 1 else 0) := by split_ifs <;> norm_num
        have h3 : (0 : ℝ) ≤ (if x ∈ I_R.toSet then 1 else 0) := by split_ifs <;> norm_num
        linarith
  have hS1_int_J : Integrable (fun ω => (S1.count ω J : ℝ)) S1.prob := by
    simpa [ConcreteSine1.count, fallingFactorial] using (S1.factorial_bound J 1 le_rfl).1
  have hS1_int_IL : Integrable (fun ω => (S1.count ω I_L : ℝ)) S1.prob := by
    simpa [ConcreteSine1.count, fallingFactorial] using (S1.factorial_bound I_L 1 le_rfl).1
  have hS1_int_IR : Integrable (fun ω => (S1.count ω I_R : ℝ)) S1.prob := by
    simpa [ConcreteSine1.count, fallingFactorial] using (S1.factorial_bound I_R 1 le_rfl).1
  have hS1_int_f : Integrable (S1.linearStat f) S1.prob := by
    refine ((hS1_int_J.add hS1_int_IL).add hS1_int_IR).mono' (S1.measurable_linearStat f hf_props.1).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    have hnn : 0 ≤ S1.linearStat f ω := le_trans (Nat.cast_nonneg _) (hS1_pt ω).1
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact (hS1_pt ω).2
  have hS1_diff : |(∫ ω, S1.linearStat f ω ∂S1.prob) - J.length| < ε / 3 := by
    have hlo : J.length ≤ ∫ ω, S1.linearStat f ω ∂S1.prob := by
      rw [← S1.unit_intensity J]
      exact MeasureTheory.integral_mono hS1_int_J hS1_int_f fun ω => (hS1_pt ω).1
    have hhi : (∫ ω, S1.linearStat f ω ∂S1.prob) ≤ J.length + 2 * δ := by
      have h12 : Integrable (fun ω => (S1.count ω J : ℝ) + (S1.count ω I_L : ℝ)) S1.prob := hS1_int_J.add hS1_int_IL
      calc _ ≤ ∫ ω, ((S1.count ω J : ℝ) + (S1.count ω I_L : ℝ) + (S1.count ω I_R : ℝ)) ∂S1.prob :=
            MeasureTheory.integral_mono hS1_int_f (h12.add hS1_int_IR) fun ω => (hS1_pt ω).2
        _ = (∫ ω, (S1.count ω J : ℝ) ∂S1.prob) + (∫ ω, (S1.count ω I_L : ℝ) ∂S1.prob) +
            (∫ ω, (S1.count ω I_R : ℝ) ∂S1.prob) := by
            rw [MeasureTheory.integral_add h12 hS1_int_IR, MeasureTheory.integral_add hS1_int_J hS1_int_IL]
        _ = J.length + 2 * δ := by
            unfold ConcreteSine1.count
            rw [S1.unit_intensity J, S1.unit_intensity I_L, S1.unit_intensity I_R]
            simp [I_L, I_R, BoundedInterval.mkIcc, BoundedInterval.length]; ring
    have h2δ : 2 * δ ≤ 2 * C_max * δ := by have : (1 : ℝ) ≤ C_max := le_max_right _ _; nlinarith
    rw [abs_lt]; constructor <;> linarith
  refine ⟨max 1 (max L_sc L_m), fun L hL => ?_⟩
  have hL_ne : L ≠ 0 := by have := le_trans (le_max_left _ _) hL; omega
  have : NeZero L := ⟨hL_ne⟩
  have hscale : HasValidComparisonScale L lam := hL_sc L (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL)
  have hLm := hL_m L (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL)
  simp only [hL_ne, ↓reduceDIte, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] at hLm
  set J_cut := residualIndexSeq lam L
  have hJ_cut : IsResidualScale (torusSites L) lam J_cut := isResidualScale_residualIndexSeq hlam0 L hscale
  set μ := uniformProductLaw L lam
  have : IsProbabilityMeasure μ := isProbabilityMeasure_uniformProductLaw L lam hlam0
  have hunif_eq : μ = comparisonProductLaw L (.mixed ∅) lam J_cut := by
    unfold μ uniformProductLaw comparisonProductLaw; congr 1
  have hU_pt : ∀ V : Torus3 L → ℝ,
      (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) ≤ ∑ i : Torus3 L, f (unfoldedEigenvalues L E rhoE V i) ∧
      (∑ i : Torus3 L, f (unfoldedEigenvalues L E rhoE V i)) ≤
        (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) +
        (unfoldedMinorCount L Finset.univ E rhoE I_L V : ℝ) +
        (unfoldedMinorCount L Finset.univ E rhoE I_R V : ℝ) := by
    intro V
    have hcard_eq : ∀ K : BoundedInterval,
        (unfoldedMinorCount L Finset.univ E rhoE K V : ℝ) =
        ∑ i : Torus3 L, if unfoldedEigenvalues L E rhoE V i ∈ K.toSet then (1 : ℝ) else 0 := fun K => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (card_unfoldedEigenvalues_eq_unfoldedMinorCount L V E rhoE K).symm
    rw [hcard_eq J, hcard_eq I_L, hcard_eq I_R, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    constructor
    · refine Finset.sum_le_sum fun i _ => ?_
      set x := unfoldedEigenvalues L E rhoE V i
      by_cases hx : x ∈ J.toSet
      · simp only [hx, ↓reduceIte]
        have h1 : J.a ≤ x := by cases hlc : J.leftClosed <;> simp [BoundedInterval.toSet, hlc] at hx <;> linarith
        have h2 : x ≤ J.b := by cases hrc : J.rightClosed <;> simp [BoundedInterval.toSet, hrc] at hx <;> linarith
        dsimp only [f]; rw [hf_props.2.2.1 x ⟨h1, h2⟩]
      · simp only [hx, ↓reduceIte]; exact (hf_props.2.1 x).1
    · refine Finset.sum_le_sum fun i _ => ?_
      set x := unfoldedEigenvalues L E rhoE V i
      by_cases hoo : x ∈ Set.Ioo (J.a - δ) (J.b + δ)
      · by_cases hxa : x ≤ J.a
        · have hxL : x ∈ I_L.toSet := by
            simp [I_L, BoundedInterval.mkIcc, BoundedInterval.toSet]
            constructor <;> linarith [hoo.1]
          simp only [hxL, ↓reduceIte]
          have h1 : f x ≤ 1 := (hf_props.2.1 x).2
          have h2 : (0 : ℝ) ≤ (if x ∈ J.toSet then 1 else 0) := by split_ifs <;> norm_num
          have h3 : (0 : ℝ) ≤ (if x ∈ I_R.toSet then 1 else 0) := by split_ifs <;> norm_num
          linarith
        · by_cases hxb : J.b ≤ x
          · have hxR : x ∈ I_R.toSet := by
              simp [I_R, BoundedInterval.mkIcc, BoundedInterval.toSet]
              constructor <;> linarith [hoo.2]
            simp only [hxR, ↓reduceIte]
            have h1 : f x ≤ 1 := (hf_props.2.1 x).2
            have h2 : (0 : ℝ) ≤ (if x ∈ J.toSet then 1 else 0) := by split_ifs <;> norm_num
            have h3 : (0 : ℝ) ≤ (if x ∈ I_L.toSet then 1 else 0) := by split_ifs <;> norm_num
            linarith
          · have hxJ : x ∈ J.toSet := by
              cases hlc : J.leftClosed <;> cases hrc : J.rightClosed <;>
                simp [BoundedInterval.toSet, hlc, hrc] <;> constructor <;> linarith
            simp only [hxJ, ↓reduceIte]
            have h1 : f x ≤ 1 := (hf_props.2.1 x).2
            have h2 : (0 : ℝ) ≤ (if x ∈ I_L.toSet then 1 else 0) := by split_ifs <;> norm_num
            have h3 : (0 : ℝ) ≤ (if x ∈ I_R.toSet then 1 else 0) := by split_ifs <;> norm_num
            linarith
      · dsimp only [f]; rw [hf_props.2.2.2 x hoo]
        have h1 : (0 : ℝ) ≤ (if x ∈ J.toSet then 1 else 0) := by split_ifs <;> norm_num
        have h2 : (0 : ℝ) ≤ (if x ∈ I_L.toSet then 1 else 0) := by split_ifs <;> norm_num
        have h3 : (0 : ℝ) ≤ (if x ∈ I_R.toSet then 1 else 0) := by split_ifs <;> norm_num
        linarith
  have hU_int_J : Integrable (fun V => (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ)) μ := by
    rw [hunif_eq]; simpa [fallingFactorial] using
      integrable_fallingFactorial_unfoldedMinorCount L (.mixed ∅) Finset.univ lam E rhoE J_cut hlam0 hrho_pos J 1
  have hU_int_IL : Integrable (fun V => (unfoldedMinorCount L Finset.univ E rhoE I_L V : ℝ)) μ := by
    rw [hunif_eq]; simpa [fallingFactorial] using
      integrable_fallingFactorial_unfoldedMinorCount L (.mixed ∅) Finset.univ lam E rhoE J_cut hlam0 hrho_pos I_L 1
  have hU_int_IR : Integrable (fun V => (unfoldedMinorCount L Finset.univ E rhoE I_R V : ℝ)) μ := by
    rw [hunif_eq]; simpa [fallingFactorial] using
      integrable_fallingFactorial_unfoldedMinorCount L (.mixed ∅) Finset.univ lam E rhoE J_cut hlam0 hrho_pos I_R 1
  have hU_int_f : Integrable (fun V => ∑ i : Torus3 L, f (unfoldedEigenvalues L E rhoE V i)) μ := by
    refine ((hU_int_J.add hU_int_IL).add hU_int_IR).mono'
      (measurable_sum_unfolded_cont L E rhoE hrho_pos f hf_props.1.1 hf_props.1.2.2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun V => ?_)
    have hnn : 0 ≤ ∑ i : Torus3 L, f (unfoldedEigenvalues L E rhoE V i) :=
      Finset.sum_nonneg fun i _ => (hf_props.2.1 _).1
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact (hU_pt V).2
  have hU_diff : |(∫ V, (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) ∂μ) -
      (∫ V, ∑ i : Torus3 L, f (unfoldedEigenvalues L E rhoE V i) ∂μ)| < ε / 3 := by
    have hlo : (∫ V, (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) ∂μ) ≤
        ∫ V, ∑ i : Torus3 L, f (unfoldedEigenvalues L E rhoE V i) ∂μ :=
      MeasureTheory.integral_mono hU_int_J hU_int_f fun V => (hU_pt V).1
    have h61_L : (∫ V, (unfoldedMinorCount L Finset.univ E rhoE I_L V : ℝ) ∂μ) ≤ C_u * δ := by
      rw [hunif_eq]
      have h := (concrete_lem_6_1_factorial_counts L (.mixed ∅) lam E rhoE J_cut hlam0 hscale hJ_cut trivial
        hrho_pos I_L 1 Finset.univ).2
      unfold concreteExpectedFallingCount at h
      simpa [fallingFactorial, I_L, BoundedInterval.mkIcc, BoundedInterval.length, C_u] using h
    have h61_R : (∫ V, (unfoldedMinorCount L Finset.univ E rhoE I_R V : ℝ) ∂μ) ≤ C_u * δ := by
      rw [hunif_eq]
      have h := (concrete_lem_6_1_factorial_counts L (.mixed ∅) lam E rhoE J_cut hlam0 hscale hJ_cut trivial
        hrho_pos I_R 1 Finset.univ).2
      unfold concreteExpectedFallingCount at h
      simpa [fallingFactorial, I_R, BoundedInterval.mkIcc, BoundedInterval.length, C_u] using h
    have hhi : (∫ V, ∑ i : Torus3 L, f (unfoldedEigenvalues L E rhoE V i) ∂μ) ≤
        (∫ V, (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) ∂μ) + 2 * C_u * δ := by
      have h12 : Integrable (fun V => (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) +
          (unfoldedMinorCount L Finset.univ E rhoE I_L V : ℝ)) μ := hU_int_J.add hU_int_IL
      calc _ ≤ ∫ V, ((unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) +
              (unfoldedMinorCount L Finset.univ E rhoE I_L V : ℝ) +
              (unfoldedMinorCount L Finset.univ E rhoE I_R V : ℝ)) ∂μ :=
            MeasureTheory.integral_mono hU_int_f (h12.add hU_int_IR) fun V => (hU_pt V).2
        _ = (∫ V, (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) ∂μ) +
            (∫ V, (unfoldedMinorCount L Finset.univ E rhoE I_L V : ℝ) ∂μ) +
            (∫ V, (unfoldedMinorCount L Finset.univ E rhoE I_R V : ℝ) ∂μ) := by
            rw [MeasureTheory.integral_add h12 hU_int_IR, MeasureTheory.integral_add hU_int_J hU_int_IL]
        _ ≤ _ := by linarith
    have h2Cu : 2 * C_u * δ ≤ 2 * C_max * δ := by have : C_u ≤ C_max := le_max_left _ _; nlinarith
    rw [abs_lt]; constructor <;> linarith
  dsimp only
  simp only [hL_ne, ↓reduceDIte]
  set x1 := ∫ V, (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) ∂μ
  set x2 := ∫ V, ∑ i : Torus3 L, f (unfoldedEigenvalues L E rhoE V i) ∂μ
  set x3 := ∫ ω, S1.linearStat f ω ∂S1.prob
  set x4 := J.length
  have htri : |x1 - x4| ≤ |x1 - x2| + |x2 - x3| + |x3 - x4| := by
    have h1 : |x1 - x4| ≤ |x1 - x2| + |x2 - x4| := by
      simpa [sub_add_sub_cancel] using abs_add_le (x1 - x2) (x2 - x4)
    have h2 : |x2 - x4| ≤ |x2 - x3| + |x3 - x4| := by
      simpa [sub_add_sub_cancel] using abs_add_le (x2 - x3) (x3 - x4)
    linarith
  linarith

/-! #### 2. `ConcreteSine1` Measurability, Stationarity of Window Gap Sums, and Palm Length-Biasing -/

/-- Helper: right-shifted successor gap at `t` in `S1`, equal to `S1.straddlingGap (S1.shift t ω) missingVal`. -/
noncomputable def ConcreteSine1.gapAt (S1 : ConcreteSine1) (t missingVal : ℝ) (ω : S1.Ω) : ℝ :=
  letI := Classical.dec ((S1.pts ω ∩ Set.Iic t).Nonempty ∧ (S1.pts ω ∩ Set.Ioi t).Nonempty)
  if _h : (S1.pts ω ∩ Set.Iic t).Nonempty ∧ (S1.pts ω ∩ Set.Ioi t).Nonempty then
    sInf (S1.pts ω ∩ Set.Ioi t) - sSup (S1.pts ω ∩ Set.Iic t)
  else
    missingVal

theorem ConcreteSine1.gapAt_eq_straddlingGap_shift (S1 : ConcreteSine1) (t missingVal : ℝ) (ω : S1.Ω) :
    S1.gapAt t missingVal ω = S1.straddlingGap (S1.shift t ω) missingVal := by
  classical
  unfold ConcreteSine1.gapAt ConcreteSine1.straddlingGap
  have hpts := S1.shift_pts t ω
  have hL_img : S1.pts (S1.shift t ω) ∩ Set.Iic 0 = (fun x => x - t) '' (S1.pts ω ∩ Set.Iic t) := by
    rw [hpts]; ext y; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Iic]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, ⟨hx, by linarith⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxt⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, by linarith⟩
  have hR_img : S1.pts (S1.shift t ω) ∩ Set.Ioi 0 = (fun x => x - t) '' (S1.pts ω ∩ Set.Ioi t) := by
    rw [hpts]; ext y; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, ⟨hx, by linarith⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxt⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, by linarith⟩
  have hL_iff : (S1.pts (S1.shift t ω) ∩ Set.Iic 0).Nonempty ↔ (S1.pts ω ∩ Set.Iic t).Nonempty := by
    rw [hL_img]; exact Set.image_nonempty
  have hR_iff : (S1.pts (S1.shift t ω) ∩ Set.Ioi 0).Nonempty ↔ (S1.pts ω ∩ Set.Ioi t).Nonempty := by
    rw [hR_img]; exact Set.image_nonempty
  by_cases h : (S1.pts ω ∩ Set.Iic t).Nonempty ∧ (S1.pts ω ∩ Set.Ioi t).Nonempty
  · have h' : (S1.pts (S1.shift t ω) ∩ Set.Iic 0).Nonempty ∧ (S1.pts (S1.shift t ω) ∩ Set.Ioi 0).Nonempty :=
      ⟨hL_iff.mpr h.1, hR_iff.mpr h.2⟩
    rw [dif_pos h, dif_pos h', hL_img, hR_img]
    have hR_inf : sInf ((fun x => x - t) '' (S1.pts ω ∩ Set.Ioi t)) = sInf (S1.pts ω ∩ Set.Ioi t) - t := by
      have hbdd : BddBelow (S1.pts ω ∩ Set.Ioi t) := ⟨t, fun x hx => le_of_lt hx.2⟩
      have hbdd' : BddBelow ((fun x => x - t) '' (S1.pts ω ∩ Set.Ioi t)) :=
        ⟨0, by rintro _ ⟨y, hy, rfl⟩; linarith [Set.mem_Ioi.mp hy.2]⟩
      apply le_antisymm
      · rw [le_sub_iff_add_le]
        apply le_csInf h.2
        intro x hx
        linarith [csInf_le hbdd' (Set.mem_image_of_mem _ hx)]
      · apply le_csInf (h.2.image _)
        rintro _ ⟨x, hx, rfl⟩
        linarith [csInf_le hbdd hx]
    have hL_sup : sSup ((fun x => x - t) '' (S1.pts ω ∩ Set.Iic t)) = sSup (S1.pts ω ∩ Set.Iic t) - t := by
      have hbdd : BddAbove (S1.pts ω ∩ Set.Iic t) := ⟨t, fun x hx => hx.2⟩
      have hbdd' : BddAbove ((fun x => x - t) '' (S1.pts ω ∩ Set.Iic t)) :=
        ⟨0, by rintro _ ⟨y, hy, rfl⟩; linarith [Set.mem_Iic.mp hy.2]⟩
      apply le_antisymm
      · apply csSup_le (h.1.image _)
        rintro _ ⟨x, hx, rfl⟩
        linarith [le_csSup hbdd hx]
      · rw [sub_le_iff_le_add]
        apply csSup_le h.1
        intro x hx
        linarith [le_csSup hbdd' (Set.mem_image_of_mem _ hx)]
    rw [hR_inf, hL_sup]; ring
  · have h' : ¬((S1.pts (S1.shift t ω) ∩ Set.Iic 0).Nonempty ∧ (S1.pts (S1.shift t ω) ∩ Set.Ioi 0).Nonempty) :=
      fun hh => h ⟨hL_iff.mp hh.1, hR_iff.mp hh.2⟩
    rw [dif_neg h, dif_neg h']

/-- Measurability of `ω ↦ sInf (S1.pts ω ∩ (t, ∞))` and `ω ↦ sSup (S1.pts ω ∩ (-∞, t])` on the
bi-infinite full-measure event, hence `AEMeasurable (S1.gapAt t missingVal) S1.prob`. -/
theorem ConcreteSine1.aemeasurable_gapAt (S1 : ConcreteSine1) (t missingVal : ℝ) :
    AEMeasurable (S1.gapAt t missingVal) S1.prob := by
  classical
  -- Construct an explicit `Measurable` function `g_meas` agreeing with `gapAt t missingVal` on `ae_biinfinite`!
  -- Right endpoint `R_t(ω) = t + sup_{q ∈ ℚ_{≥0}} q * 1_{count(Ioc t (t + q)) = 0}`!
  -- Actually simpler: approximate from above by dyadic grid `k / 2^n`!
  let mkR (n k : ℕ) : BoundedInterval :=
    BoundedInterval.mkIoc t (t + ((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) (by
      have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) := by positivity
      linarith)
  let mkL (n k : ℕ) : BoundedInterval :=
    BoundedInterval.mkIoc (t - ((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) t (by
      have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) := by positivity
      linarith)
  let rightApprox (n : ℕ) (ω : S1.Ω) : ℝ :=
    t + (∑ k ∈ Finset.range (n * 2 ^ n),
      if S1.count ω (mkR n k) = 0 then (1 : ℝ) / (2 ^ n : ℝ) else 0)
  let leftApprox (n : ℕ) (ω : S1.Ω) : ℝ :=
    t - (∑ k ∈ Finset.range (n * 2 ^ n),
      if S1.count ω (mkL n k) = 0 then (1 : ℝ) / (2 ^ n : ℝ) else 0)
  have hmeas_R : ∀ n : ℕ, Measurable (rightApprox n) := fun n => by
    refine measurable_const.add (Finset.measurable_sum _ fun k _ => ?_)
    have hset : MeasurableSet {ω : S1.Ω | S1.count ω (mkR n k) = 0} := by
      have heq : {ω : S1.Ω | S1.count ω (mkR n k) = 0} = (fun ω => (S1.count ω (mkR n k) : ℝ)) ⁻¹' {(0 : ℝ)} := by
        ext ω; simp [ConcreteSine1.count]
      rw [heq]; exact (S1.measurable_count _) (measurableSet_singleton 0)
    exact measurable_const.ite hset measurable_const
  have hmeas_L : ∀ n : ℕ, Measurable (leftApprox n) := fun n => by
    refine measurable_const.sub (Finset.measurable_sum _ fun k _ => ?_)
    have hset : MeasurableSet {ω : S1.Ω | S1.count ω (mkL n k) = 0} := by
      have heq : {ω : S1.Ω | S1.count ω (mkL n k) = 0} = (fun ω => (S1.count ω (mkL n k) : ℝ)) ⁻¹' {(0 : ℝ)} := by
        ext ω; simp [ConcreteSine1.count]
      rw [heq]; exact (S1.measurable_count _) (measurableSet_singleton 0)
    exact measurable_const.ite hset measurable_const
  -- Show `rightApprox n ω - leftApprox n ω → gapAt t missingVal ω` for a.e. `ω` (bi-infinite & `t ∉ pts ω`)!
  have hae : ∀ᵐ ω ∂S1.prob,
      Filter.Tendsto (fun n : ℕ => rightApprox n ω - leftApprox n ω) Filter.atTop (nhds (S1.gapAt t missingVal ω)) := by
    filter_upwards [S1.ae_biinfinite, ae_notMem_pts_S1 S1 t] with ω hbi ht_not
    have hneR : (S1.pts ω ∩ Set.Ioi t).Nonempty := (hbi (max t (-t))).1.mono fun x hx =>
      ⟨hx.1, lt_of_le_of_lt (le_max_left t (-t)) hx.2⟩
    have hneL : (S1.pts ω ∩ Set.Iic t).Nonempty := (hbi (max t (-t))).2.mono fun x hx =>
      ⟨hx.1, le_trans hx.2 (by linarith [le_max_right t (-t)])⟩
    have hgap : S1.gapAt t missingVal ω = sInf (S1.pts ω ∩ Set.Ioi t) - sSup (S1.pts ω ∩ Set.Iic t) := by
      unfold ConcreteSine1.gapAt; rw [dif_pos ⟨hneL, hneR⟩]
    rw [hgap]
    rcases hneR with ⟨xR, hxR⟩
    rcases hneL with ⟨xL, hxL⟩
    set r₀ := sInf (S1.pts ω ∩ Set.Ioi t)
    set l₀ := sSup (S1.pts ω ∩ Set.Iic t)
    have hr₀_mem : r₀ ∈ S1.pts ω ∩ Set.Ioi t := by
      have hfinR : (S1.pts ω ∩ Set.Ioc t xR).Finite :=
        (S1.pts_finite ω (BoundedInterval.mkIoc t xR (le_of_lt hxR.2))).subset fun x hx => ⟨hx.1, hx.2⟩
      have hne' : (S1.pts ω ∩ Set.Ioc t xR).Nonempty := ⟨xR, hxR.1, hxR.2, le_rfl⟩
      have heq : r₀ = sInf (S1.pts ω ∩ Set.Ioc t xR) := by
        apply le_antisymm
        · exact csInf_le_csInf ⟨t, fun x hx => le_of_lt hx.2⟩ hne' fun x hx => ⟨hx.1, hx.2.1⟩
        · apply le_csInf ⟨xR, hxR⟩; intro x hx
          by_cases hle : x ≤ xR
          · exact csInf_le hfinR.bddBelow ⟨hx.1, hx.2, hle⟩
          · exact le_trans (csInf_le hfinR.bddBelow ⟨hxR.1, hxR.2, le_rfl⟩) (le_of_not_ge hle)
      have hm := hfinR.isClosed.csInf_mem hne' hfinR.bddBelow
      rw [← heq] at hm; exact ⟨hm.1, hm.2.1⟩
    have hl₀_mem : l₀ ∈ S1.pts ω ∩ Set.Iic t := by
      have hfinL : (S1.pts ω ∩ Set.Icc xL t).Finite :=
        (S1.pts_finite ω (BoundedInterval.mkIcc xL t hxL.2)).subset fun x hx => ⟨hx.1, hx.2⟩
      have hne' : (S1.pts ω ∩ Set.Icc xL t).Nonempty := ⟨xL, hxL.1, le_rfl, hxL.2⟩
      have heq : l₀ = sSup (S1.pts ω ∩ Set.Icc xL t) := by
        apply le_antisymm
        · apply csSup_le ⟨xL, hxL⟩; intro x hx
          by_cases hge : xL ≤ x
          · exact le_csSup hfinL.bddAbove ⟨hx.1, hge, hx.2⟩
          · exact le_trans (le_of_not_ge hge) (le_csSup hfinL.bddAbove ⟨hxL.1, le_rfl, hxL.2⟩)
        · exact csSup_le_csSup ⟨t, fun x hx => hx.2⟩ hne' fun x hx => ⟨hx.1, hx.2.2⟩
      have hm := hfinL.isClosed.csSup_mem hne' hfinL.bddAbove
      rw [← heq] at hm; exact ⟨hm.1, hm.2.2⟩
    have hr₀_gt : t < r₀ := Set.mem_Ioi.mp hr₀_mem.2
    have hl₀_lt : l₀ < t := lt_of_le_of_ne (Set.mem_Iic.mp hl₀_mem.2) fun h => ht_not (h ▸ hl₀_mem.1)
    -- Show `rightApprox n ω → r₀` and `leftApprox n ω → l₀`!
    refine Filter.Tendsto.sub ?_ ?_
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (r₀ - t + 1)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      have hn1 : r₀ - t + 1 < (n : ℝ) := lt_of_lt_of_le hN₁ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
      have hn2 : 2 / ε < (n : ℝ) := lt_of_lt_of_le hN₂ (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
      have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      have h2n_ge : (n : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := n))
      set m : ℕ := ⌊(r₀ - t) * (2 ^ n : ℝ)⌋₊
      have hm_le : (m : ℝ) ≤ (r₀ - t) * (2 ^ n : ℝ) := Nat.floor_le (mul_nonneg (by linarith) h2n_pos.le)
      have hm_gt : (r₀ - t) * (2 ^ n : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hm_lt : m < n * 2 ^ n := by
        have h1 : (m : ℝ) < (n : ℝ) * (2 ^ n : ℝ) := by nlinarith
        exact_mod_cast h1
      have hzero_iff : ∀ k : ℕ, S1.count ω (mkR n k) = 0 ↔ t + ((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) < r₀ := by
        intro k
        unfold ConcreteSine1.count
        rw [Finset.card_eq_zero, Set.Finite.toFinset_eq_empty]
        constructor
        · intro hempty
          by_contra hge; push Not at hge
          have hmem : r₀ ∈ S1.pts ω ∩ (mkR n k).toSet :=
            ⟨hr₀_mem.1, by simp [mkR, BoundedInterval.mkIoc, BoundedInterval.toSet]; exact ⟨hr₀_gt, by push_cast at hge; linarith⟩⟩
          rw [hempty] at hmem; exact hmem
        · intro hlt
          ext x; simp only [Set.mem_inter_iff, mkR, BoundedInterval.mkIoc, BoundedInterval.toSet,
            Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hxS hx1 hx2
          have hle : r₀ ≤ x := csInf_le ⟨t, fun y hy => le_of_lt hy.2⟩ ⟨hxS, hx1⟩
          push_cast at hx2 hlt; linarith
      set S_k := (Finset.range (n * 2 ^ n)).filter fun k => S1.count ω (mkR n k) = 0
      have hsub1 : Finset.range (m - 1) ⊆ S_k := by
        intro k hk
        have hkm : k < m - 1 := Finset.mem_range.mp hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (hzero_iff k).mpr ?_⟩
        have h1 : ((k + 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : k + 1 < m)
        have h2 : ((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) < r₀ - t := (div_lt_iff₀ h2n_pos).mpr (lt_of_lt_of_le h1 hm_le)
        linarith
      have hsub2 : S_k ⊆ Finset.range m := by
        intro k hk
        have h0 := (hzero_iff k).mp (Finset.mem_filter.mp hk).2
        have h1 : ((k + 1 : ℕ) : ℝ) < (r₀ - t) * (2 ^ n : ℝ) := (div_lt_iff₀ h2n_pos).mp (by linarith)
        have h2 : k + 1 ≤ m := Nat.le_floor (le_of_lt h1)
        exact Finset.mem_range.mpr (by omega)
      have hcard_lo : m - 1 ≤ S_k.card := by simpa using Finset.card_le_card hsub1
      have hcard_hi : S_k.card ≤ m := by simpa using Finset.card_le_card hsub2
      have hsum_eq : rightApprox n ω = t + (S_k.card : ℝ) / (2 ^ n : ℝ) := by
        dsimp only [rightApprox]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      rw [Real.dist_eq, hsum_eq]
      have hcard_lo' : (m : ℝ) - 1 ≤ (S_k.card : ℝ) := by
        by_cases hm0 : m = 0
        · rw [hm0]; simp; linarith [Nat.cast_nonneg (α := ℝ) S_k.card]
        · have hsub_c : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simp [Nat.cast_sub (Nat.pos_of_ne_zero hm0)]
          linarith [show ((m - 1 : ℕ) : ℝ) ≤ (S_k.card : ℝ) from by exact_mod_cast hcard_lo]
      have hcard_hi' : (S_k.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcard_hi
      have hmesh : 2 / (2 ^ n : ℝ) < ε := by
        have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
        have h1 : 2 / (2 ^ n : ℝ) ≤ 2 / (n : ℝ) := by gcongr
        have h2 : 2 / (n : ℝ) < ε := (div_lt_iff₀ hnpos).mpr (by have := (div_lt_iff₀ hε).mp hn2; linarith)
        linarith
      have hdiff_lo : -(2 / (2 ^ n : ℝ)) < ((S_k.card : ℝ) - (r₀ - t) * (2 ^ n : ℝ)) / (2 ^ n : ℝ) := by
        rw [← neg_div, div_lt_div_iff_of_pos_right h2n_pos]; linarith
      have hdiff_hi : ((S_k.card : ℝ) - (r₀ - t) * (2 ^ n : ℝ)) / (2 ^ n : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) h2n_pos.le
      have hrew : t + (S_k.card : ℝ) / (2 ^ n : ℝ) - r₀ =
          ((S_k.card : ℝ) - (r₀ - t) * (2 ^ n : ℝ)) / (2 ^ n : ℝ) := by
        field_simp [ne_of_gt h2n_pos]; ring
      rw [hrew, abs_lt]; constructor <;> linarith
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (t - l₀ + 1)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      have hn1 : t - l₀ + 1 < (n : ℝ) := lt_of_lt_of_le hN₁ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
      have hn2 : 2 / ε < (n : ℝ) := lt_of_lt_of_le hN₂ (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
      have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      have h2n_ge : (n : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := n))
      set m : ℕ := ⌊(t - l₀) * (2 ^ n : ℝ)⌋₊
      have hm_le : (m : ℝ) ≤ (t - l₀) * (2 ^ n : ℝ) := Nat.floor_le (mul_nonneg (by linarith) h2n_pos.le)
      have hm_gt : (t - l₀) * (2 ^ n : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hm_lt : m < n * 2 ^ n := by
        have h1 : (m : ℝ) < (n : ℝ) * (2 ^ n : ℝ) := by nlinarith
        exact_mod_cast h1
      have hzero_iff : ∀ k : ℕ, S1.count ω (mkL n k) = 0 ↔ l₀ ≤ t - ((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) := by
        intro k
        unfold ConcreteSine1.count
        rw [Finset.card_eq_zero, Set.Finite.toFinset_eq_empty]
        constructor
        · intro hempty
          by_contra hgt; push Not at hgt
          have hmem : l₀ ∈ S1.pts ω ∩ (mkL n k).toSet :=
            ⟨hl₀_mem.1, by simp [mkL, BoundedInterval.mkIoc, BoundedInterval.toSet]; exact ⟨by push_cast at hgt; linarith, le_of_lt hl₀_lt⟩⟩
          rw [hempty] at hmem; exact hmem
        · intro hle
          ext x; simp only [Set.mem_inter_iff, mkL, BoundedInterval.mkIoc, BoundedInterval.toSet,
            Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hxS hx1 hx2
          have hge : x ≤ l₀ := le_csSup ⟨t, fun y hy => hy.2⟩ ⟨hxS, hx2⟩
          push_cast at hx1 hle; linarith
      set S_k := (Finset.range (n * 2 ^ n)).filter fun k => S1.count ω (mkL n k) = 0
      have hsub1 : Finset.range (m - 1) ⊆ S_k := by
        intro k hk
        have hkm : k < m - 1 := Finset.mem_range.mp hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (hzero_iff k).mpr ?_⟩
        have h1 : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ m)
        have h2 : ((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) ≤ t - l₀ := (div_le_iff₀ h2n_pos).mpr (le_trans h1 hm_le)
        linarith
      have hsub2 : S_k ⊆ Finset.range m := by
        intro k hk
        have h0 := (hzero_iff k).mp (Finset.mem_filter.mp hk).2
        have h1 : ((k + 1 : ℕ) : ℝ) ≤ (t - l₀) * (2 ^ n : ℝ) := (div_le_iff₀ h2n_pos).mp (by linarith)
        have h2 : k + 1 ≤ m := Nat.le_floor h1
        exact Finset.mem_range.mpr (by omega)
      have hcard_lo : m - 1 ≤ S_k.card := by simpa using Finset.card_le_card hsub1
      have hcard_hi : S_k.card ≤ m := by simpa using Finset.card_le_card hsub2
      have hsum_eq : leftApprox n ω = t - (S_k.card : ℝ) / (2 ^ n : ℝ) := by
        dsimp only [leftApprox]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      rw [Real.dist_eq, hsum_eq]
      have hcard_lo' : (m : ℝ) - 1 ≤ (S_k.card : ℝ) := by
        by_cases hm0 : m = 0
        · rw [hm0]; simp; linarith [Nat.cast_nonneg (α := ℝ) S_k.card]
        · have hsub_c : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simp [Nat.cast_sub (Nat.pos_of_ne_zero hm0)]
          linarith [show ((m - 1 : ℕ) : ℝ) ≤ (S_k.card : ℝ) from by exact_mod_cast hcard_lo]
      have hcard_hi' : (S_k.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcard_hi
      have hmesh : 2 / (2 ^ n : ℝ) < ε := by
        have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
        have h1 : 2 / (2 ^ n : ℝ) ≤ 2 / (n : ℝ) := by gcongr
        have h2 : 2 / (n : ℝ) < ε := (div_lt_iff₀ hnpos).mpr (by have := (div_lt_iff₀ hε).mp hn2; linarith)
        linarith
      have hrew : t - (S_k.card : ℝ) / (2 ^ n : ℝ) - l₀ =
          ((t - l₀) * (2 ^ n : ℝ) - (S_k.card : ℝ)) / (2 ^ n : ℝ) := by
        field_simp [ne_of_gt h2n_pos]; ring
      have hdiff_lo : 0 ≤ ((t - l₀) * (2 ^ n : ℝ) - (S_k.card : ℝ)) / (2 ^ n : ℝ) :=
        div_nonneg (by linarith) h2n_pos.le
      have hdiff_hi : ((t - l₀) * (2 ^ n : ℝ) - (S_k.card : ℝ)) / (2 ^ n : ℝ) < 2 / (2 ^ n : ℝ) := by
        rw [div_lt_div_iff_of_pos_right h2n_pos]; linarith
      rw [hrew, abs_lt]; constructor <;> linarith
  exact aemeasurable_of_tendsto_metrizable_ae Filter.atTop (fun n => (hmeas_R n).sub (hmeas_L n) |>.aemeasurable) hae

end Anderson3DGOE.Concrete
