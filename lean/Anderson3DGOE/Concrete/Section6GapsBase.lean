-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Defs.ConcreteModel
public import Anderson3DGOE.Concrete.SimpleSpectrum
public import Anderson3DGOE.Concrete.Lemma61
public import Anderson3DGOE.Concrete.StageInterfaces
public import Anderson3DGOE.Concrete.Section6Replacement
public import Anderson3DGOE.Concrete.Section6FactMom
public import Anderson3DGOE.Concrete.GapHelpers
public import Anderson3DGOE.Concrete.GapVoidAndPalm
public import Anderson3DGOE.Concrete.S1Palm
import Mathlib.Tactic

@[expose] public section

namespace Anderson3DGOE.Concrete

open scoped BigOperators ENNReal
open MeasureTheory

/-! ### Concrete Section 6: Proof of Corollary 1.2(a) & Corollary 1.2(b) (`cor:gaps`)

Zero Prokhorov, zero Skorokhod, zero Portmanteau, zero own Section 6 steps assumed!
-/

/-! #### 1. Elementary `TendstoAtTopReal` Combinators -/

theorem tendstoAtTopReal_const (c : ℝ) : TendstoAtTopReal (fun _ => c) c := by
  intro ε hε
  exact ⟨0, fun _ _ => by simp [hε]⟩

theorem tendstoAtTopReal_add {a b : ℕ → ℝ} {ℓ₁ ℓ₂ : ℝ}
    (ha : TendstoAtTopReal a ℓ₁) (hb : TendstoAtTopReal b ℓ₂) :
    TendstoAtTopReal (fun L => a L + b L) (ℓ₁ + ℓ₂) := by
  intro ε hε
  obtain ⟨L₁, hL₁⟩ := ha (ε / 2) (by linarith)
  obtain ⟨L₂, hL₂⟩ := hb (ε / 2) (by linarith)
  refine ⟨max L₁ L₂, fun L hL => ?_⟩
  have h1 := hL₁ L (le_trans (le_max_left _ _) hL)
  have h2 := hL₂ L (le_trans (le_max_right _ _) hL)
  calc
    |(a L + b L) - (ℓ₁ + ℓ₂)| = |(a L - ℓ₁) + (b L - ℓ₂)| := by ring_nf
    _ ≤ |a L - ℓ₁| + |b L - ℓ₂| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

theorem tendstoAtTopReal_sub {a b : ℕ → ℝ} {ℓ₁ ℓ₂ : ℝ}
    (ha : TendstoAtTopReal a ℓ₁) (hb : TendstoAtTopReal b ℓ₂) :
    TendstoAtTopReal (fun L => a L - b L) (ℓ₁ - ℓ₂) := by
  intro ε hε
  obtain ⟨L₁, hL₁⟩ := ha (ε / 2) (by linarith)
  obtain ⟨L₂, hL₂⟩ := hb (ε / 2) (by linarith)
  refine ⟨max L₁ L₂, fun L hL => ?_⟩
  have h1 := hL₁ L (le_trans (le_max_left _ _) hL)
  have h2 := hL₂ L (le_trans (le_max_right _ _) hL)
  calc
    |(a L - b L) - (ℓ₁ - ℓ₂)| = |(a L - ℓ₁) - (b L - ℓ₂)| := by ring_nf
    _ ≤ |a L - ℓ₁| + |b L - ℓ₂| := abs_sub _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

theorem tendstoAtTopReal_const_mul {a : ℕ → ℝ} {ℓ : ℝ} (c : ℝ)
    (ha : TendstoAtTopReal a ℓ) :
    TendstoAtTopReal (fun L => c * a L) (c * ℓ) := by
  intro ε hε
  by_cases hc : c = 0
  · refine ⟨0, fun L _ => ?_⟩
    simp [hc, hε]
  · have hcp : 0 < |c| := abs_pos.mpr hc
    obtain ⟨L₀, hL₀⟩ := ha (ε / |c|) (div_pos hε hcp)
    refine ⟨L₀, fun L hL => ?_⟩
    have h1 := hL₀ L hL
    calc
      |c * a L - c * ℓ| = |c| * |a L - ℓ| := by rw [← mul_sub, abs_mul]
      _ < |c| * (ε / |c|) := mul_lt_mul_of_pos_left h1 hcp
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hcp)

theorem tendstoAtTopReal_finset_sum {ι : Type*} (s : Finset ι)
    (a : ι → ℕ → ℝ) (ℓ : ι → ℝ) (ha : ∀ i ∈ s, TendstoAtTopReal (a i) (ℓ i)) :
    TendstoAtTopReal (fun L => ∑ i ∈ s, a i L) (∑ i ∈ s, ℓ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using tendstoAtTopReal_const 0
  | @insert j s' hj ih =>
      have hj_t : TendstoAtTopReal (a j) (ℓ j) := ha j (Finset.mem_insert_self j s')
      have hs'_t : TendstoAtTopReal (fun L => ∑ i ∈ s', a i L) (∑ i ∈ s', ℓ i) :=
        ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      have hadd := tendstoAtTopReal_add hj_t hs'_t
      intro ε hε
      obtain ⟨L₀, hL₀⟩ := hadd ε hε
      refine ⟨L₀, fun L hL => ?_⟩
      simpa only [Finset.sum_insert hj] using hL₀ L hL

theorem tendstoAtTopReal_div {a b : ℕ → ℝ} {ℓ₁ ℓ₂ : ℝ}
    (ha : TendstoAtTopReal a ℓ₁) (hb : TendstoAtTopReal b ℓ₂) (hℓ₂ : 0 < ℓ₂) :
    TendstoAtTopReal (fun L => a L / b L) (ℓ₁ / ℓ₂) := by
  intro ε hε
  have h1 : 0 < ℓ₂ / 2 := by linarith
  obtain ⟨L₁, hL₁⟩ := hb (ℓ₂ / 2) h1
  have hden : 0 < ℓ₂ ^ 2 / 2 := by positivity
  have hδ₁ : 0 < (ε / 2) * (ℓ₂ / 2) := by positivity
  have hδ₂ : 0 < (ε / 2) * (ℓ₂ ^ 2 / 2) / (|ℓ₁| + 1) := by positivity
  obtain ⟨L₂, hL₂⟩ := ha ((ε / 2) * (ℓ₂ / 2)) hδ₁
  obtain ⟨L₃, hL₃⟩ := hb ((ε / 2) * (ℓ₂ ^ 2 / 2) / (|ℓ₁| + 1)) hδ₂
  refine ⟨max L₁ (max L₂ L₃), fun L hL => ?_⟩
  have h_b_half : |b L - ℓ₂| < ℓ₂ / 2 := hL₁ L (le_trans (le_max_left _ _) hL)
  have h_b_pos : ℓ₂ / 2 < b L := by
    have := (abs_lt.mp h_b_half).1
    linarith
  have hbL_ne : b L ≠ 0 := by linarith
  have hℓ₂_ne : ℓ₂ ≠ 0 := ne_of_gt hℓ₂
  have h_a_err := hL₂ L (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL)
  have h_b_err := hL₃ L (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL)
  have h_prod_pos : 0 < b L * ℓ₂ := mul_pos (by linarith) hℓ₂
  have h_prod_ge : ℓ₂ ^ 2 / 2 ≤ b L * ℓ₂ := by nlinarith
  have h_rewrite : a L / b L - ℓ₁ / ℓ₂ =
      ((a L - ℓ₁) * ℓ₂ + ℓ₁ * (ℓ₂ - b L)) / (b L * ℓ₂) := by
    field_simp
    ring
  rw [h_rewrite, abs_div, abs_of_pos h_prod_pos]
  have h_num : |(a L - ℓ₁) * ℓ₂ + ℓ₁ * (ℓ₂ - b L)| <
      (ε / 2) * (b L * ℓ₂) + (ε / 2) * (ℓ₂ ^ 2 / 2) := by
    have h_term1 : |(a L - ℓ₁) * ℓ₂| < (ε / 2) * (b L * ℓ₂) := by
      rw [abs_mul, abs_of_pos hℓ₂]
      have : |a L - ℓ₁| * ℓ₂ < ((ε / 2) * (ℓ₂ / 2)) * ℓ₂ :=
        mul_lt_mul_of_pos_right h_a_err hℓ₂
      have h_le : ((ε / 2) * (ℓ₂ / 2)) * ℓ₂ ≤ (ε / 2) * (b L * ℓ₂) := by nlinarith
      linarith
    have h_term2 : |ℓ₁ * (ℓ₂ - b L)| < (ε / 2) * (ℓ₂ ^ 2 / 2) := by
      rw [abs_mul, abs_sub_comm]
      have h_l1 : |ℓ₁| ≤ |ℓ₁| + 1 := by linarith
      have h_rhs_pos : 0 < (ε / 2) * (ℓ₂ ^ 2 / 2) / (|ℓ₁| + 1) := hδ₂
      calc
        |ℓ₁| * |b L - ℓ₂| ≤ (|ℓ₁| + 1) * |b L - ℓ₂| :=
          mul_le_mul_of_nonneg_right h_l1 (abs_nonneg _)
        _ < (|ℓ₁| + 1) * ((ε / 2) * (ℓ₂ ^ 2 / 2) / (|ℓ₁| + 1)) :=
          mul_lt_mul_of_pos_left h_b_err (by positivity)
        _ = (ε / 2) * (ℓ₂ ^ 2 / 2) := by
          have hne : |ℓ₁| + 1 ≠ 0 := by positivity
          field_simp
    calc
      |(a L - ℓ₁) * ℓ₂ + ℓ₁ * (ℓ₂ - b L)|
          ≤ |(a L - ℓ₁) * ℓ₂| + |ℓ₁ * (ℓ₂ - b L)| := abs_add_le _ _
      _ < (ε / 2) * (b L * ℓ₂) + (ε / 2) * (ℓ₂ ^ 2 / 2) := by linarith
  have h_tot : (ε / 2) * (b L * ℓ₂) + (ε / 2) * (ℓ₂ ^ 2 / 2) ≤ ε * (b L * ℓ₂) := by nlinarith
  exact (div_lt_iff₀ h_prod_pos).mpr (lt_of_lt_of_le h_num h_tot)

/-! #### 2. `S1` Tail Void Probability Vanishing as `M → ∞` -/

theorem S1_count_eq_zero_iff_disjoint (S1 : ConcreteSine1) (ω : S1.Ω) (J : BoundedInterval) :
    S1.count ω J = 0 ↔ S1.pts ω ∩ J.toSet = ∅ := by
  simp only [ConcreteSine1.count, Finset.card_eq_zero, Set.Finite.toFinset_eq_empty]

theorem mkIcc_toSet (a b : ℝ) (hab : a ≤ b) :
    (BoundedInterval.mkIcc a b hab).toSet = Set.Icc a b := by
  ext x
  simp [BoundedInterval.mkIcc, BoundedInterval.toSet]

theorem mkIco_toSet (a b : ℝ) (hab : a ≤ b) :
    (BoundedInterval.mkIco a b hab).toSet = Set.Ico a b := by
  ext x
  simp [BoundedInterval.mkIco, BoundedInterval.toSet]

theorem mkIoc_toSet (a b : ℝ) (hab : a ≤ b) :
    (BoundedInterval.mkIoc a b hab).toSet = Set.Ioc a b := by
  ext x
  simp [BoundedInterval.mkIoc, BoundedInterval.toSet]

theorem S1_exists_large_M_left_right_void (S1 : ConcreteSine1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (M : ℝ) (hM1 : 1 ≤ M),
      (S1.prob {ω | S1.count ω (BoundedInterval.mkIcc (-M) 0 (by linarith)) = 0}).toReal +
        (S1.prob {ω | S1.count ω (BoundedInterval.mkIcc 0 M (by linarith)) = 0}).toReal < δ := by
  let A : ℕ → Set S1.Ω := fun n =>
    {ω | S1.count ω (BoundedInterval.mkIcc (-(n + 1 : ℝ)) 0 (by linarith)) = 0}
  let B : ℕ → Set S1.Ω := fun n =>
    {ω | S1.count ω (BoundedInterval.mkIcc 0 (n + 1 : ℝ) (by linarith)) = 0}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n => by
    have hm := S1.measurable_count (BoundedInterval.mkIcc (-(n + 1 : ℝ)) 0 (by linarith))
    have : A n = (fun ω => (S1.count ω (BoundedInterval.mkIcc (-(n + 1 : ℝ)) 0 (by linarith)) : ℝ)) ⁻¹' {0} := by
      ext ω; simp [A, ConcreteSine1.count]
    rw [this]
    exact hm (measurableSet_singleton 0)
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n => by
    have hm := S1.measurable_count (BoundedInterval.mkIcc 0 (n + 1 : ℝ) (by linarith))
    have : B n = (fun ω => (S1.count ω (BoundedInterval.mkIcc 0 (n + 1 : ℝ) (by linarith)) : ℝ)) ⁻¹' {0} := by
      ext ω; simp [B, ConcreteSine1.count]
    rw [this]
    exact hm (measurableSet_singleton 0)
  have hA_anti : Antitone A := by
    intro m n hmn ω hω
    simp only [A, Set.mem_setOf_eq, S1_count_eq_zero_iff_disjoint, mkIcc_toSet] at hω ⊢
    rw [← Set.subset_empty_iff, ← hω]
    refine Set.inter_subset_inter_right _ (Set.Icc_subset_Icc ?_ le_rfl)
    have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    linarith
  have hB_anti : Antitone B := by
    intro m n hmn ω hω
    simp only [B, Set.mem_setOf_eq, S1_count_eq_zero_iff_disjoint, mkIcc_toSet] at hω ⊢
    rw [← Set.subset_empty_iff, ← hω]
    refine Set.inter_subset_inter_right _ (Set.Icc_subset_Icc le_rfl ?_)
    have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    linarith
  have hbi : S1.prob {ω | ¬ ∀ M : ℝ, (S1.pts ω ∩ Set.Ioi M).Nonempty ∧ (S1.pts ω ∩ Set.Iic (-M)).Nonempty} = 0 :=
    ae_iff.mp S1.ae_biinfinite
  have hA_inter : S1.prob (⋂ n, A n) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) hbi
    simp only [Set.mem_setOf_eq]
    intro h_all
    obtain ⟨x, hx_pts, hx_le⟩ := (h_all 0).2
    simp only [neg_zero, Set.mem_Iic] at hx_le
    obtain ⟨n, hn⟩ := exists_nat_gt (-x)
    have hmem := Set.mem_iInter.mp hω n
    simp only [A, Set.mem_setOf_eq, S1_count_eq_zero_iff_disjoint, mkIcc_toSet] at hmem
    have hx_in : x ∈ S1.pts ω ∩ Set.Icc (-(n + 1 : ℝ)) 0 :=
      ⟨hx_pts, by linarith, hx_le⟩
    rw [hmem] at hx_in
    exact hx_in
  have hB_inter : S1.prob (⋂ n, B n) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) hbi
    simp only [Set.mem_setOf_eq]
    intro h_all
    obtain ⟨x, hx_pts, hx_gt⟩ := (h_all 0).1
    simp only [Set.mem_Ioi] at hx_gt
    obtain ⟨n, hn⟩ := exists_nat_gt x
    have hmem := Set.mem_iInter.mp hω n
    simp only [B, Set.mem_setOf_eq, S1_count_eq_zero_iff_disjoint, mkIcc_toSet] at hmem
    have hx_in : x ∈ S1.pts ω ∩ Set.Icc 0 (n + 1 : ℝ) :=
      ⟨hx_pts, le_of_lt hx_gt, by linarith⟩
    rw [hmem] at hx_in
    exact hx_in
  have htA := tendsto_measure_iInter_atTop (μ := S1.prob)
    (fun n => (hA_meas n).nullMeasurableSet) hA_anti ⟨0, measure_ne_top _ _⟩
  rw [hA_inter] at htA
  have htB := tendsto_measure_iInter_atTop (μ := S1.prob)
    (fun n => (hB_meas n).nullMeasurableSet) hB_anti ⟨0, measure_ne_top _ _⟩
  rw [hB_inter] at htB
  have htA_real : Filter.Tendsto (fun n => (S1.prob (A n)).toReal) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htA
  have htB_real : Filter.Tendsto (fun n => (S1.prob (B n)).toReal) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htB
  have hsum : Filter.Tendsto (fun n => (S1.prob (A n)).toReal + (S1.prob (B n)).toReal)
      Filter.atTop (nhds 0) := by
    simpa using htA_real.add htB_real
  have hev := hsum.eventually (gt_mem_nhds hδ)
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨(n : ℝ) + 1, by linarith [Nat.cast_nonneg (α := ℝ) n], ?_⟩
  simpa [A, B] using hn

theorem S1_exists_large_M_right_from (S1 : ConcreteSine1) (a b δ : ℝ)
    (hab : a ≤ b) (hδ : 0 < δ) :
    ∃ (M : ℝ) (hM : b - a + 2 ≤ M),
      (S1.prob {ω | S1.count ω (BoundedInterval.mkIcc b (a + M - 1) (by linarith)) = 0}).toReal < δ := by
  let B : ℕ → Set S1.Ω := fun n =>
    {ω | S1.count ω (BoundedInterval.mkIcc b (b + (n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n])) = 0}
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n => by
    have hm := S1.measurable_count (BoundedInterval.mkIcc b (b + (n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    have : B n = (fun ω => (S1.count ω (BoundedInterval.mkIcc b (b + (n : ℝ) + 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])) : ℝ)) ⁻¹' {0} := by
      ext ω; simp [B, ConcreteSine1.count]
    rw [this]
    exact hm (measurableSet_singleton 0)
  have hB_anti : Antitone B := by
    intro m n hmn ω hω
    simp only [B, Set.mem_setOf_eq, S1_count_eq_zero_iff_disjoint, mkIcc_toSet] at hω ⊢
    rw [← Set.subset_empty_iff, ← hω]
    refine Set.inter_subset_inter_right _ (Set.Icc_subset_Icc le_rfl ?_)
    have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    linarith
  have hbi : S1.prob {ω | ¬ ∀ M : ℝ, (S1.pts ω ∩ Set.Ioi M).Nonempty ∧ (S1.pts ω ∩ Set.Iic (-M)).Nonempty} = 0 :=
    ae_iff.mp S1.ae_biinfinite
  have hB_inter : S1.prob (⋂ n, B n) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) hbi
    simp only [Set.mem_setOf_eq]
    intro h_all
    obtain ⟨x, hx_pts, hx_gt⟩ := (h_all b).1
    simp only [Set.mem_Ioi] at hx_gt
    obtain ⟨n, hn⟩ := exists_nat_gt (x - b)
    have hmem := Set.mem_iInter.mp hω n
    simp only [B, Set.mem_setOf_eq, S1_count_eq_zero_iff_disjoint, mkIcc_toSet] at hmem
    have hx_in : x ∈ S1.pts ω ∩ Set.Icc b (b + (n : ℝ) + 1) :=
      ⟨hx_pts, le_of_lt hx_gt, by linarith⟩
    rw [hmem] at hx_in
    exact hx_in
  have htB := tendsto_measure_iInter_atTop (μ := S1.prob)
    (fun n => (hB_meas n).nullMeasurableSet) hB_anti ⟨0, measure_ne_top _ _⟩
  rw [hB_inter] at htB
  have htB_real : Filter.Tendsto (fun n => (S1.prob (B n)).toReal) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htB
  obtain ⟨n, hn⟩ := (htB_real.eventually (gt_mem_nhds hδ)).exists
  refine ⟨b - a + (n : ℝ) + 2, by linarith [Nat.cast_nonneg (α := ℝ) n], ?_⟩
  have hJeq : BoundedInterval.mkIcc b (a + (b - a + (n : ℝ) + 2) - 1) (by linarith [Nat.cast_nonneg (α := ℝ) n]) =
      BoundedInterval.mkIcc b (b + (n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n]) := by
    simp only [BoundedInterval.mkIcc]
    congr 1
    ring
  rw [hJeq]
  exact hn

/-! #### 3. Measurability of Finite-Volume `straddlingGap`, `windowGapCount`, `windowGapSum` -/

theorem measurableSet_unif_count_eq (L : ℕ) [NeZero L] (E rhoE : ℝ) (hrho : 0 < rhoE)
    (J : BoundedInterval) (m : ℕ) :
    MeasurableSet {V : Torus3 L → ℝ | unfoldedMinorCount L Finset.univ E rhoE J V = m} := by
  have hm := measurable_unfoldedMinorCount_real L Finset.univ E rhoE hrho J
  have : {V : Torus3 L → ℝ | unfoldedMinorCount L Finset.univ E rhoE J V = m} =
      (fun V => (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ)) ⁻¹' {(m : ℝ)} := by
    ext V; simp
  rw [this]
  exact hm (measurableSet_singleton _)

theorem unif_count_eq_zero_iff_image_disjoint (L : ℕ) [NeZero L]
    (E rhoE : ℝ) (J : BoundedInterval) (V : Torus3 L → ℝ) :
    unfoldedMinorCount L Finset.univ E rhoE J V = 0 ↔
      ∀ i : Torus3 L, unfoldedEigenvalues L E rhoE V i ∉ J.toSet := by
  classical
  rw [← card_unfoldedEigenvalues_eq_unfoldedMinorCount L V E rhoE J, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  simp

theorem aemeasurable_unif_straddlingGap (L : ℕ) [NeZero L]
    (lam E rhoE missingVal : ℝ) (hlam0 : 0 < lam) (hscale : HasValidComparisonScale L lam)
    (hrho : 0 < rhoE) :
    AEMeasurable (fun V : Torus3 L → ℝ =>
      straddlingGap (unfoldedEigenvalues L E rhoE V) missingVal)
      (uniformProductLaw L lam) := by
  classical
  -- Dyadic approximation on [-2^n, 2^n]: since unfoldedEigenvalues has finitely many values,
  -- for every V, for n large enough all eigenvalues lie in (-2^n, 2^n)!
  let leftVoid (n k : ℕ) (V : Torus3 L → ℝ) : Prop :=
    unfoldedMinorCount L Finset.univ E rhoE
      (BoundedInterval.mkIoc (-((k + 1 : ℝ) / (2 : ℝ) ^ n)) 0 (neg_nonpos.mpr (by positivity))) V = 0
  let rightVoid (n k : ℕ) (V : Torus3 L → ℝ) : Prop :=
    unfoldedMinorCount L Finset.univ E rhoE
      (BoundedInterval.mkIoc 0 ((k + 1 : ℝ) / (2 : ℝ) ^ n) (by positivity)) V = 0
  let hasLeft (n : ℕ) (V : Torus3 L → ℝ) : Prop :=
    unfoldedMinorCount L Finset.univ E rhoE
      (BoundedInterval.mkIoc (-(2 : ℝ) ^ n) 0 (neg_nonpos.mpr (by positivity))) V ≠ 0
  let hasRight (n : ℕ) (V : Torus3 L → ℝ) : Prop :=
    unfoldedMinorCount L Finset.univ E rhoE
      (BoundedInterval.mkIoc 0 ((2 : ℝ) ^ n) (by positivity)) V ≠ 0
  let approx (n : ℕ) (V : Torus3 L → ℝ) : ℝ :=
    if hasLeft n V ∧ hasRight n V then
      ((∑ k ∈ Finset.range (4 ^ n), if rightVoid n k V then (1 : ℝ) else 0) + 1) / (2 : ℝ) ^ n +
      ((∑ k ∈ Finset.range (4 ^ n), if leftVoid n k V then (1 : ℝ) else 0)) / (2 : ℝ) ^ n
    else
      missingVal
  have hmeas_approx : ∀ n : ℕ, Measurable (approx n) := by
    intro n
    have hL : MeasurableSet {V | hasLeft n V} :=
      (measurableSet_unif_count_eq L E rhoE hrho _ 0).compl
    have hR : MeasurableSet {V | hasRight n V} :=
      (measurableSet_unif_count_eq L E rhoE hrho _ 0).compl
    have hsumR : Measurable (fun V => ∑ k ∈ Finset.range (4 ^ n), if rightVoid n k V then (1 : ℝ) else 0) :=
      Finset.measurable_sum _ fun k _ =>
        Measurable.ite (measurableSet_unif_count_eq L E rhoE hrho _ 0) measurable_const measurable_const
    have hsumL : Measurable (fun V => ∑ k ∈ Finset.range (4 ^ n), if leftVoid n k V then (1 : ℝ) else 0) :=
      Finset.measurable_sum _ fun k _ =>
        Measurable.ite (measurableSet_unif_count_eq L E rhoE hrho _ 0) measurable_const measurable_const
    exact Measurable.ite (hL.inter hR)
      (((hsumR.add_const 1).div_const _).add (hsumL.div_const _))
      measurable_const
  refine aemeasurable_of_tendsto_metrizable_ae Filter.atTop
    (fun n => (hmeas_approx n).aemeasurable) ?_
  filter_upwards [ae_notMem_pts_unif L lam E rhoE hlam0 hscale hrho 0] with V hV0
  -- Proof of pointwise convergence approx n V → straddlingGap (unfoldedEigenvalues L E rhoE V) missingVal:
  let pts := unfoldedEigenvalues L E rhoE V
  let Lset : Finset ℝ := (Finset.univ.image pts).filter (fun x => x ≤ 0)
  let Rset : Finset ℝ := (Finset.univ.image pts).filter (fun x => 0 < x)
  have hsg : straddlingGap pts missingVal =
      if h : Lset.Nonempty ∧ Rset.Nonempty then Rset.min' h.2 - Lset.max' h.1 else missingVal := rfl
  by_cases hne : Lset.Nonempty ∧ Rset.Nonempty
  · rw [hsg, dif_pos hne]
    set u₀ := -Lset.max' hne.1
    set v₀ := Rset.min' hne.2
    have hu₀_pos : 0 < u₀ := by
      have hmem := Finset.max'_mem Lset hne.1
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hmem).1
      have hle : Lset.max' hne.1 ≤ 0 := (Finset.mem_filter.mp hmem).2
      have hne0 : Lset.max' hne.1 ≠ 0 := by
        rw [← hi]; exact hV0 i
      have : Lset.max' hne.1 < 0 := lt_of_le_of_ne hle hne0
      linarith
    have hv₀_pos : 0 < v₀ := (Finset.mem_filter.mp (Finset.min'_mem Rset hne.2)).2
    have htarget : Rset.min' hne.2 - Lset.max' hne.1 = v₀ + u₀ := by simp [u₀, v₀]; ring
    rw [htarget]
    -- Once 2^n > max u₀ v₀, hasLeft n V ∧ hasRight n V holds, and the two sums satisfy
    -- v₀ ≤ (sumR + 1)/2^n < v₀ + 1/2^n and u₀ - 1/2^n ≤ sumL/2^n < u₀!
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max u₀ v₀)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
    have h2n_gt_n : (n : ℝ) < (2 : ℝ) ^ n := by
      exact_mod_cast Nat.lt_two_pow_self (n := n)
    have h2n_gt_max : max u₀ v₀ < (2 : ℝ) ^ n := by
      have : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn1
      linarith
    have hu₀_lt_2n : u₀ < (2 : ℝ) ^ n := lt_of_le_of_lt (le_max_left _ _) h2n_gt_max
    have hv₀_lt_2n : v₀ < (2 : ℝ) ^ n := lt_of_le_of_lt (le_max_right _ _) h2n_gt_max
    have h_hasL : hasLeft n V := by
      intro h0
      have hdisj := (unif_count_eq_zero_iff_image_disjoint L E rhoE _ V).mp h0
      have hmem := Finset.max'_mem Lset hne.1
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hmem).1
      apply hdisj i
      rw [mkIoc_toSet, Set.mem_Ioc]
      have h1 : unfoldedEigenvalues L E rhoE V i = -u₀ := by simp [pts, u₀] at hi ⊢; linarith
      rw [h1]
      exact ⟨by linarith, by linarith⟩
    have h_hasR : hasRight n V := by
      intro h0
      have hdisj := (unif_count_eq_zero_iff_image_disjoint L E rhoE _ V).mp h0
      have hmem := Finset.min'_mem Rset hne.2
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hmem).1
      apply hdisj i
      rw [mkIoc_toSet, Set.mem_Ioc]
      have h1 : unfoldedEigenvalues L E rhoE V i = v₀ := hi
      rw [h1]
      exact ⟨hv₀_pos, le_of_lt hv₀_lt_2n⟩
    have happrox_eq : approx n V =
        ((∑ k ∈ Finset.range (4 ^ n), if rightVoid n k V then (1 : ℝ) else 0) + 1) / (2 : ℝ) ^ n +
        ((∑ k ∈ Finset.range (4 ^ n), if leftVoid n k V then (1 : ℝ) else 0)) / (2 : ℝ) ^ n := by
      dsimp only [approx]
      rw [if_pos ⟨h_hasL, h_hasR⟩]
    rw [happrox_eq]
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    -- Characterize rightVoid n k V ↔ (k + 1) / 2^n < v₀
    have hR_iff : ∀ k : ℕ, rightVoid n k V ↔ (k + 1 : ℝ) / (2 : ℝ) ^ n < v₀ := by
      intro k
      simp only [rightVoid, unif_count_eq_zero_iff_image_disjoint, mkIoc_toSet, Set.mem_Ioc]
      constructor
      · intro hall
        by_contra hge
        push_neg at hge
        have hmem := Finset.min'_mem Rset hne.2
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hmem).1
        apply hall i
        have h1 : unfoldedEigenvalues L E rhoE V i = v₀ := hi
        rw [h1]
        exact ⟨hv₀_pos, hge⟩
      · intro hlt i ⟨hpos_i, hle_i⟩
        have hi_mem : pts i ∈ Rset :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hpos_i⟩
        have hv_le : v₀ ≤ unfoldedEigenvalues L E rhoE V i := Finset.min'_le Rset (pts i) hi_mem
        linarith
    -- Note: for leftVoid, mkIoc (-((k + 1)/2^n)) 0 is (-((k+1)/2^n), 0], so void ↔ -u₀ ≤ -((k+1)/2^n) ↔ (k+1)/2^n ≤ u₀!
    have hL_iff : ∀ k : ℕ, leftVoid n k V ↔ (k + 1 : ℝ) / (2 : ℝ) ^ n ≤ u₀ := by
      intro k
      simp only [leftVoid, unif_count_eq_zero_iff_image_disjoint, mkIoc_toSet, Set.mem_Ioc]
      constructor
      · intro hall
        by_contra hgt
        push_neg at hgt
        have hmem := Finset.max'_mem Lset hne.1
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hmem).1
        apply hall i
        have h1 : unfoldedEigenvalues L E rhoE V i = -u₀ := by simp [pts, u₀] at hi ⊢; linarith
        rw [h1]
        exact ⟨by linarith, by linarith⟩
      · intro hle i ⟨hgt_i, hle_i⟩
        have hi_mem : pts i ∈ Lset :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hle_i⟩
        have hmax_ge : unfoldedEigenvalues L E rhoE V i ≤ Lset.max' hne.1 :=
          Finset.le_max' Lset (pts i) hi_mem
        have : unfoldedEigenvalues L E rhoE V i ≤ -u₀ := by simp [u₀]; exact hmax_ge
        linarith
    -- Evaluate finite step sums via ceil / floor!
    let mR : ℕ := ⌈v₀ * (2 : ℝ) ^ n⌉₊ - 1
    have hv_prod_pos : 0 < v₀ * (2 : ℝ) ^ n := mul_pos hv₀_pos h2n_pos
    have hceilR_pos : 1 ≤ ⌈v₀ * (2 : ℝ) ^ n⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hv_prod_pos).ne'
    have hmR_lt_4n : mR ≤ 4 ^ n := by
      have hv_prod_lt : v₀ * (2 : ℝ) ^ n < (4 : ℝ) ^ n := by
        have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
        rw [h4]
        exact mul_lt_mul_of_pos_right hv₀_lt_2n h2n_pos
      have hceil_le : ⌈v₀ * (2 : ℝ) ^ n⌉₊ ≤ 4 ^ n := by
        exact_mod_cast Nat.ceil_le.mpr (by exact_mod_cast le_of_lt hv_prod_lt)
      omega
    have hsumR_val : (∑ k ∈ Finset.range (4 ^ n), if rightVoid n k V then (1 : ℝ) else 0) = (mR : ℝ) := by
      have h_eq : ∀ k ∈ Finset.range (4 ^ n),
          (if rightVoid n k V then (1 : ℝ) else 0) = if k ∈ Finset.range mR then (1 : ℝ) else 0 := by
        intro k _
        refine if_ctx_congr ?_ (fun _ => rfl) (fun _ => rfl)
        rw [hR_iff k, Finset.mem_range, div_lt_iff₀ h2n_pos]
        constructor
        · intro hlt
          have hceil_gt : k + 1 < ⌈v₀ * (2 : ℝ) ^ n⌉₊ := by
            by_contra hge
            push_neg at hge
            have : (⌈v₀ * (2 : ℝ) ^ n⌉₊ : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast hge
            have hle := Nat.le_ceil (v₀ * (2 : ℝ) ^ n)
            linarith
          omega
        · intro hk
          have hk1 : k + 1 ≤ ⌈v₀ * (2 : ℝ) ^ n⌉₊ - 1 := hk
          have hcast : ((⌈v₀ * (2 : ℝ) ^ n⌉₊ - 1 : ℕ) : ℝ) = (⌈v₀ * (2 : ℝ) ^ n⌉₊ : ℝ) - 1 := by
            simpa using Nat.cast_sub (R := ℝ) hceilR_pos
          have : (k + 1 : ℝ) ≤ (⌈v₀ * (2 : ℝ) ^ n⌉₊ : ℝ) - 1 := by
            rw [← hcast]; exact_mod_cast hk1
          have hceil_lt := Nat.ceil_lt_add_one (le_of_lt hv_prod_pos)
          linarith
      rw [Finset.sum_congr rfl h_eq]
      have hsub : Finset.range mR ⊆ Finset.range (4 ^ n) := Finset.range_mono hmR_lt_4n
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
      simp
    -- For left sum: (k + 1) / 2^n ≤ u₀ ↔ k + 1 ≤ ⌊u₀ * 2^n⌋₊ ↔ k < ⌊u₀ * 2^n⌋₊!
    let mL : ℕ := ⌊u₀ * (2 : ℝ) ^ n⌋₊
    have hu_prod_pos : 0 < u₀ * (2 : ℝ) ^ n := mul_pos hu₀_pos h2n_pos
    have hmL_lt_4n : mL ≤ 4 ^ n := by
      have hu_prod_lt : u₀ * (2 : ℝ) ^ n < (4 : ℝ) ^ n := by
        have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
        rw [h4]
        exact mul_lt_mul_of_pos_right hu₀_lt_2n h2n_pos
      exact Nat.floor_le_of_le (by exact_mod_cast le_of_lt hu_prod_lt)
    have hsumL_val : (∑ k ∈ Finset.range (4 ^ n), if leftVoid n k V then (1 : ℝ) else 0) = (mL : ℝ) := by
      have h_eq : ∀ k ∈ Finset.range (4 ^ n),
          (if leftVoid n k V then (1 : ℝ) else 0) = if k ∈ Finset.range mL then (1 : ℝ) else 0 := by
        intro k _
        refine if_ctx_congr ?_ (fun _ => rfl) (fun _ => rfl)
        rw [hL_iff k, Finset.mem_range, div_le_iff₀ h2n_pos]
        constructor
        · intro hle
          have hk_le : k + 1 ≤ ⌊u₀ * (2 : ℝ) ^ n⌋₊ :=
            Nat.le_floor (by exact_mod_cast hle)
          omega
        · intro hk
          have hk_le : k + 1 ≤ ⌊u₀ * (2 : ℝ) ^ n⌋₊ := Nat.succ_le_of_lt hk
          have hk1 : (k + 1 : ℝ) ≤ (⌊u₀ * (2 : ℝ) ^ n⌋₊ : ℝ) := by exact_mod_cast hk_le
          exact le_trans hk1 (Nat.floor_le (le_of_lt hu_prod_pos))
      rw [Finset.sum_congr rfl h_eq]
      have hsub : Finset.range mL ⊆ Finset.range (4 ^ n) := Finset.range_mono hmL_lt_4n
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
      simp
    rw [hsumR_val, hsumL_val, Real.dist_eq]
    have hmR_cast : (mR : ℝ) + 1 = (⌈v₀ * (2 : ℝ) ^ n⌉₊ : ℝ) := by
      have hcast : ((⌈v₀ * (2 : ℝ) ^ n⌉₊ - 1 : ℕ) : ℝ) = (⌈v₀ * (2 : ℝ) ^ n⌉₊ : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) hceilR_pos
      dsimp [mR]; linarith
    have hR_bounds : v₀ ≤ ((mR : ℝ) + 1) / (2 : ℝ) ^ n ∧ ((mR : ℝ) + 1) / (2 : ℝ) ^ n < v₀ + 1 / (2 : ℝ) ^ n := by
      rw [hmR_cast]
      constructor
      · rw [le_div_iff₀ h2n_pos]; exact Nat.le_ceil _
      · rw [div_lt_iff₀ h2n_pos, add_mul, div_mul_cancel₀ _ (ne_of_gt h2n_pos)]
        exact Nat.ceil_lt_add_one (le_of_lt hv_prod_pos)
    have hL_bounds : u₀ - 1 / (2 : ℝ) ^ n < (mL : ℝ) / (2 : ℝ) ^ n ∧ (mL : ℝ) / (2 : ℝ) ^ n ≤ u₀ := by
      dsimp [mL]
      constructor
      · rw [lt_div_iff₀ h2n_pos, sub_mul, div_mul_cancel₀ _ (ne_of_gt h2n_pos)]
        linarith [Nat.lt_floor_add_one (u₀ * (2 : ℝ) ^ n)]
      · rw [div_le_iff₀ h2n_pos]
        exact Nat.floor_le (le_of_lt hu_prod_pos)
    have hR_bounds : v₀ ≤ ((mR : ℝ) + 1) / (2 : ℝ) ^ n ∧ ((mR : ℝ) + 1) / (2 : ℝ) ^ n < v₀ + 1 / (2 : ℝ) ^ n := by
      rw [hmR_cast]
      constructor
      · rw [le_div_iff₀ h2n_pos]; exact Nat.le_ceil _
      · rw [div_lt_iff₀ h2n_pos, add_mul, div_mul_cancel₀ _ (ne_of_gt h2n_pos)]
        exact Nat.ceil_lt_add_one (le_of_lt hv_prod_pos)
    have herr : |((mR : ℝ) + 1) / (2 : ℝ) ^ n + (mL : ℝ) / (2 : ℝ) ^ n - (v₀ + u₀)| ≤ 1 / (2 : ℝ) ^ n := by
      rw [abs_le]
      constructor <;> linarith
    have h1_lt : 1 / (2 : ℝ) ^ n < ε := by
      have hN2_le : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2
      have h2_div : 2 / ε < (2 : ℝ) ^ n := by linarith
      have : 1 / (2 : ℝ) ^ n < ε / 2 := by
        rw [div_lt_div_iff₀ h2n_pos (by norm_num)]
        have hε_pos := hε
        rw [div_lt_iff₀ hε_pos] at h2_div
        linarith
      linarith
    exact lt_of_le_of_lt herr h1_lt
  · -- Missing endpoint case: either Lset = ∅ or Rset = ∅, so hasLeft n V ∧ hasRight n V is false for ALL n!
    rw [hsg, dif_neg hne]
    have hall : ∀ n : ℕ, approx n V = missingVal := by
      intro n
      dsimp only [approx]
      refine if_neg fun ⟨hL, hR⟩ => hne ⟨?_, ?_⟩
      · by_contra hL_emp
        rw [Finset.not_nonempty_iff_eq_empty] at hL_emp
        apply hL
        rw [unif_count_eq_zero_iff_image_disjoint]
        intro i hi
        rw [mkIoc_toSet, Set.mem_Ioc] at hi
        have hmem : pts i ∈ Lset :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hi.2⟩
        rw [hL_emp] at hmem
        exact Finset.notMem_empty _ hmem
      · by_contra hR_emp
        rw [Finset.not_nonempty_iff_eq_empty] at hR_emp
        apply hR
        rw [unif_count_eq_zero_iff_image_disjoint]
        intro i hi
        rw [mkIoc_toSet, Set.mem_Ioc] at hi
        have hmem : pts i ∈ Rset :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hi.1⟩
        rw [hR_emp] at hmem
        exact Finset.notMem_empty _ hmem
    simp [hall, tendsto_const_nhds]

theorem unfoldedEigenvalues_injective_of_simple (L : ℕ) [NeZero L]
    (E : ℝ) {rhoE : ℝ} (hrho : 0 < rhoE) {V : Torus3 L → ℝ} (hsimple : HasSimpleSpectrum L V) :
    Function.Injective (unfoldedEigenvalues L E rhoE V) := by
  intro i j hij
  unfold unfoldedEigenvalues at hij
  have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hNrho : (torusSites L : ℝ) * rhoE ≠ 0 := by
    have : (0 : ℝ) < (torusSites L : ℝ) := by
      simp only [torusSites]; exact_mod_cast pow_pos hLpos 3
    positivity
  have hsub : andersonEigenvalues L V i - E = andersonEigenvalues L V j - E :=
    mul_left_cancel₀ hNrho hij
  exact hsimple (by linarith)

theorem aemeasurable_unif_windowGapCount (L : ℕ) [NeZero L]
    (lam E rhoE : ℝ) (J : BoundedInterval)
    (hlam0 : 0 < lam) (hscale : HasValidComparisonScale L lam) (hrho : 0 < rhoE) :
    AEMeasurable (fun V : Torus3 L → ℝ =>
      windowGapCount (unfoldedEigenvalues L E rhoE V) J)
      (uniformProductLaw L lam) := by
  classical
  -- On the full-measure event HasSimpleSpectrum L V ∧ J.b ∉ range (unfoldedEigenvalues V):
  -- windowGapCount = unfoldedMinorCount J - (if unfoldedMinorCount J ≥ 1 ∧ ∀ n, unfoldedMinorCount [J.b, J.b + n + 1] = 0 then 1 else 0)!
  let noRightOfJb (V : Torus3 L → ℝ) : Prop :=
    ∀ n : ℕ, unfoldedMinorCount L Finset.univ E rhoE
      (BoundedInterval.mkIcc J.b (J.b + (n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n])) V = 0
  let hasInJ (V : Torus3 L → ℝ) : Prop :=
    unfoldedMinorCount L Finset.univ E rhoE J V ≠ 0
  let countProxy (V : Torus3 L → ℝ) : ℝ :=
    (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) -
      if hasInJ V ∧ noRightOfJb V then (1 : ℝ) else 0
  have hmeas_proxy : Measurable countProxy := by
    have hm1 := measurable_unfoldedMinorCount_real L Finset.univ E rhoE hrho J
    have hset1 : MeasurableSet {V | hasInJ V} :=
      (measurableSet_unif_count_eq L E rhoE hrho J 0).compl
    have hset2 : MeasurableSet {V | noRightOfJb V} := by
      have : {V | noRightOfJb V} = ⋂ n : ℕ,
          {V | unfoldedMinorCount L Finset.univ E rhoE
            (BoundedInterval.mkIcc J.b (J.b + (n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n])) V = 0} := by
        ext V; simp [noRightOfJb]
      rw [this]
      exact MeasurableSet.iInter fun n => measurableSet_unif_count_eq L E rhoE hrho _ 0
    exact hm1.sub (Measurable.ite (hset1.inter hset2) measurable_const measurable_const)
  refine hmeas_proxy.aemeasurable.congr ?_
  filter_upwards [ae_hasSimpleSpectrum_uniformProductLaw L lam hlam0,
    ae_notMem_pts_unif L lam E rhoE hlam0 hscale hrho J.b] with V hsimple hJb
  let pts := unfoldedEigenvalues L E rhoE V
  have hinj := unfoldedEigenvalues_injective_of_simple L E hrho hsimple
  let S : Finset ℝ := Finset.univ.image pts
  let SJ : Finset ℝ := S.filter (fun x => x ∈ J.toSet)
  -- First, SJ.card = unfoldedMinorCount L Finset.univ E rhoE J V
  have hSJ_card : SJ.card = unfoldedMinorCount L Finset.univ E rhoE J V := by
    rw [← card_unfoldedEigenvalues_eq_unfoldedMinorCount L V E rhoE J]
    have : SJ = (Finset.univ.filter fun i : Torus3 L => pts i ∈ J.toSet).image pts := by
      ext x
      simp only [SJ, S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨i, rfl⟩, hi⟩; exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, hi⟩
    rw [this, Finset.card_image_of_injective _ hinj]
  -- Every point x ∈ J.toSet satisfies x < J.b (since x ≠ J.b by hJb!)
  have hx_lt_Jb : ∀ x ∈ SJ, x < J.b := by
    intro x hx
    obtain ⟨hxS, hxJ⟩ := Finset.mem_filter.mp hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxS
    have hle : pts i ≤ J.b := by
      simp only [BoundedInterval.toSet, Set.mem_setOf_eq] at hxJ
      have h2 := hxJ.2
      cases hr : J.rightClosed <;> simp [hr] at h2 <;> linarith
    exact lt_of_le_of_ne hle (hJb i)
  -- Also noRightOfJb V ↔ ∀ y ∈ S, y ≤ J.b
  have hnoR_iff : noRightOfJb V ↔ ∀ y ∈ S, y ≤ J.b := by
    constructor
    · intro hno y hy
      by_contra hgt
      push_neg at hgt
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨n, hn⟩ := exists_nat_gt (pts i - J.b)
      have h0 := hno n
      have hdisj := (unif_count_eq_zero_iff_image_disjoint L E rhoE _ V).mp h0
      apply hdisj i
      rw [mkIcc_toSet, Set.mem_Icc]
      exact ⟨le_of_lt hgt, by linarith⟩
    · intro hall n
      rw [unif_count_eq_zero_iff_image_disjoint]
      intro i hi
      rw [mkIcc_toSet, Set.mem_Icc] at hi
      have hle : pts i ≤ J.b := hall (pts i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      exact hJb i (le_antisymm hle hi.1)
  -- Evaluate windowGapCount pts J
  change countProxy V = ∑ x ∈ SJ, if (successorGap pts x).isSome then (1 : ℝ) else 0
  have hisSome_iff : ∀ x : ℝ, (successorGap pts x).isSome = true ↔ ∃ y ∈ S, x < y := by
    intro x
    unfold successorGap rightNeighbors
    by_cases hne : (S.filter (fun y => x < y)).Nonempty
    · simp only [S] at hne
      rw [dif_pos hne]
      simp only [Option.isSome_some, true_iff]
      obtain ⟨y, hy⟩ := hne
      exact ⟨y, (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩
    · simp only [S] at hne
      rw [dif_neg hne]
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨y, hyS, hxy⟩
      exact hne ⟨y, Finset.mem_filter.mpr ⟨hyS, hxy⟩⟩
  by_cases hcase : hasInJ V ∧ noRightOfJb V
  · -- Global maximum of S lies in SJ!
    have hSJ_ne : SJ.Nonempty := by
      rw [← Finset.card_pos, hSJ_card]
      exact Nat.pos_of_ne_zero hcase.1
    let xmax := SJ.max' hSJ_ne
    have hxmax_mem : xmax ∈ SJ := Finset.max'_mem SJ hSJ_ne
    have hall_le_Jb : ∀ y ∈ S, y ≤ J.b := hnoR_iff.mp hcase.2
    -- Every y ∈ S satisfies y ≤ xmax! Wait: what if there is y ∈ S with xmax < y ≤ J.b?
    -- Wait: if y ∈ S and xmax < y ≤ J.b, since xmax ∈ J.toSet (so J.a ≤ xmax < y < J.b), y MUST ALSO BE IN J.toSet!
    have hall_le_xmax : ∀ y ∈ S, y ≤ xmax := by
      intro y hyS
      by_contra hgt
      push_neg at hgt
      have hy_lt_Jb : y < J.b := by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyS
        exact lt_of_le_of_ne (hall_le_Jb (pts i) hyS) (hJb i)
      have hxmax_J := (Finset.mem_filter.mp hxmax_mem).2
      have hy_J : y ∈ J.toSet := by
        simp only [BoundedInterval.toSet, Set.mem_setOf_eq] at hxmax_J ⊢
        have hxl := hxmax_J.1
        constructor
        · cases hl : J.leftClosed <;> simp [hl] at hxl ⊢ <;> linarith
        · cases hr : J.rightClosed <;> simp [hr] <;> linarith
      have hy_SJ : y ∈ SJ := Finset.mem_filter.mpr ⟨hyS, hy_J⟩
      have := Finset.le_max' SJ y hy_SJ
      linarith
    -- Therefore xmax has isSome = false, and every x ∈ SJ.erase xmax has x < xmax ∈ S so isSome = true!
    have hsum_eq : (∑ x ∈ SJ, if (successorGap pts x).isSome then (1 : ℝ) else 0) = (SJ.card : ℝ) - 1 := by
      rw [← Finset.add_sum_erase SJ _ hxmax_mem]
      have h0 : (if (successorGap pts xmax).isSome then (1 : ℝ) else 0) = 0 := by
        rw [if_neg]
        rw [hisSome_iff]
        rintro ⟨y, hyS, hxy⟩
        linarith [hall_le_xmax y hyS]
      have h1 : ∀ x ∈ SJ.erase xmax, (if (successorGap pts x).isSome then (1 : ℝ) else 0) = 1 := by
        intro x hx
        rw [if_pos]
        rw [hisSome_iff]
        have hne_x : x ≠ xmax := (Finset.mem_erase.mp hx).1
        have hle_x : x ≤ xmax := Finset.le_max' SJ x (Finset.mem_erase.mp hx).2
        exact ⟨xmax, (Finset.mem_filter.mp hxmax_mem).1, lt_of_le_of_ne hle_x hne_x⟩
      rw [h0, zero_add, Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem hxmax_mem]
      have hpos : 1 ≤ SJ.card := Finset.card_pos.mpr hSJ_ne
      simpa using Nat.cast_sub (R := ℝ) hpos
    dsimp only [countProxy]
    rw [if_pos hcase, hsum_eq, hSJ_card]
  · -- Either SJ = ∅ or there is y ∈ S with J.b < y; in both cases EVERY x ∈ SJ has a successor!
    dsimp only [countProxy]
    rw [if_neg hcase, sub_zero]
    by_cases hJ0 : unfoldedMinorCount L Finset.univ E rhoE J V = 0
    · have hSJ_emp : SJ = ∅ := Finset.card_eq_zero.mp (hSJ_card.trans hJ0)
      rw [hSJ_emp, hJ0]
      simp
    · have hnotR : ¬ noRightOfJb V := fun hR => hcase ⟨hJ0, hR⟩
      rw [hnoR_iff] at hnotR
      push_neg at hnotR
      obtain ⟨y, hyS, hy_gt⟩ := hnotR
      have h1 : ∀ x ∈ SJ, (if (successorGap pts x).isSome then (1 : ℝ) else 0) = 1 := by
        intro x hx
        rw [if_pos]
        rw [hisSome_iff]
        exact ⟨y, hyS, lt_trans (hx_lt_Jb x hx) hy_gt⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hSJ_card]

theorem windowGapCount_ae_bounds (L : ℕ) [NeZero L]
    (lam E rhoE : ℝ) (J : BoundedInterval) (M : ℝ) (hM : 0 ≤ M)
    (hlam0 : 0 < lam) (hscale : HasValidComparisonScale L lam) (hrho : 0 < rhoE) :
    ∀ᵐ V ∂(uniformProductLaw L lam),
      0 ≤ windowGapCount (unfoldedEigenvalues L E rhoE V) J ∧
      windowGapCount (unfoldedEigenvalues L E rhoE V) J ≤
        (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) ∧
      (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) -
        windowGapCount (unfoldedEigenvalues L E rhoE V) J ≤
        if unfoldedMinorCount L Finset.univ E rhoE
            (BoundedInterval.mkIcc J.b (J.b + M) (by linarith)) V = 0
        then (1 : ℝ) else 0 := by
  classical
  filter_upwards [ae_hasSimpleSpectrum_uniformProductLaw L lam hlam0,
    ae_notMem_pts_unif L lam E rhoE hlam0 hscale hrho J.b] with V hsimple hJb
  let pts := unfoldedEigenvalues L E rhoE V
  have hinj := unfoldedEigenvalues_injective_of_simple L E hrho hsimple
  let S : Finset ℝ := Finset.univ.image pts
  let SJ : Finset ℝ := S.filter (fun x => x ∈ J.toSet)
  have hSJ_card : SJ.card = unfoldedMinorCount L Finset.univ E rhoE J V := by
    rw [← card_unfoldedEigenvalues_eq_unfoldedMinorCount L V E rhoE J]
    have : SJ = (Finset.univ.filter fun i : Torus3 L => pts i ∈ J.toSet).image pts := by
      ext x
      simp only [SJ, S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨i, rfl⟩, hi⟩; exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, hi⟩
    rw [this, Finset.card_image_of_injective _ hinj]
  have hwgc_eq : windowGapCount pts J = ∑ x ∈ SJ, if (successorGap pts x).isSome then (1 : ℝ) else 0 := rfl
  have h0 : 0 ≤ windowGapCount pts J := by
    rw [hwgc_eq]
    exact Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num
  have hle : windowGapCount pts J ≤ (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) := by
    rw [hwgc_eq, ← hSJ_card]
    calc
      (∑ x ∈ SJ, if (successorGap pts x).isSome then (1 : ℝ) else 0)
          ≤ ∑ _x ∈ SJ, (1 : ℝ) := Finset.sum_le_sum fun x _ => by split_ifs <;> norm_num
      _ = (SJ.card : ℝ) := by simp
  refine ⟨h0, hle, ?_⟩
  have hisSome_iff : ∀ x : ℝ, (successorGap pts x).isSome = true ↔ ∃ y ∈ S, x < y := by
    intro x
    unfold successorGap rightNeighbors
    by_cases hne : (S.filter (fun y => x < y)).Nonempty
    · simp only [S] at hne; rw [dif_pos hne]; simp only [Option.isSome_some, true_iff]
      obtain ⟨y, hy⟩ := hne
      exact ⟨y, (Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2⟩
    · simp only [S] at hne; rw [dif_neg hne]; simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨y, hyS, hxy⟩
      exact hne ⟨y, Finset.mem_filter.mpr ⟨hyS, hxy⟩⟩
  by_cases hvoid : unfoldedMinorCount L Finset.univ E rhoE
      (BoundedInterval.mkIcc J.b (J.b + M) (by linarith)) V = 0
  · rw [if_pos hvoid]
    -- At most one element of SJ (its maximum, if nonempty) can fail to have a successor in SJ!
    by_cases hSJ_ne : SJ.Nonempty
    · let xmax := SJ.max' hSJ_ne
      have hxmax_mem : xmax ∈ SJ := Finset.max'_mem SJ hSJ_ne
      have hsum_ge : (SJ.card : ℝ) - 1 ≤ windowGapCount pts J := by
        rw [hwgc_eq, ← Finset.add_sum_erase SJ _ hxmax_mem]
        have h1 : ∀ x ∈ SJ.erase xmax, (if (successorGap pts x).isSome then (1 : ℝ) else 0) = 1 := by
          intro x hx
          exact if_pos ((hisSome_iff x).mpr ⟨xmax, (Finset.mem_filter.mp hxmax_mem).1,
            lt_of_le_of_ne (Finset.le_max' SJ x (Finset.mem_erase.mp hx).2) (Finset.mem_erase.mp hx).1⟩)
        have hnonneg : 0 ≤ (if (successorGap pts xmax).isSome then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_erase_of_mem hxmax_mem]
        have hpos : 1 ≤ SJ.card := Finset.card_pos.mpr hSJ_ne
        have hcast : ((SJ.card - 1 : ℕ) : ℝ) = (SJ.card : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) hpos
        linarith
      rw [← hSJ_card]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hSJ_ne
      have hcard0 : unfoldedMinorCount L Finset.univ E rhoE J V = 0 := by
        rw [← hSJ_card, hSJ_ne]; simp
      rw [hwgc_eq, hSJ_ne, hcard0]
      simp
  · rw [if_neg hvoid]
    -- There exists i with pts i ∈ [J.b, J.b + M]; since pts i ≠ J.b, J.b < pts i, so every x ∈ SJ has x < J.b < pts i!
    have hnot_all := mt (unif_count_eq_zero_iff_image_disjoint L E rhoE
      (BoundedInterval.mkIcc J.b (J.b + M) (by linarith)) V).mpr hvoid
    push_neg at hnot_all
    obtain ⟨i₀, hi₀⟩ := hnot_all
    rw [mkIcc_toSet, Set.mem_Icc] at hi₀
    have hi₀_gt : J.b < pts i₀ := lt_of_le_of_ne hi₀.1 (hJb i₀).symm
    have h1 : ∀ x ∈ SJ, (if (successorGap pts x).isSome then (1 : ℝ) else 0) = 1 := by
      intro x hx
      refine if_pos ((hisSome_iff x).mpr ?_)
      obtain ⟨hxS, hxJ⟩ := Finset.mem_filter.mp hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxS
      have hle : pts i ≤ J.b := by
        simp only [BoundedInterval.toSet, Set.mem_setOf_eq] at hxJ
        have h2 := hxJ.2
        cases hr : J.rightClosed <;> simp [hr] at h2 <;> linarith
      exact ⟨pts i₀, Finset.mem_image_of_mem _ (Finset.mem_univ i₀),
        lt_trans (lt_of_le_of_ne hle (hJb i)) hi₀_gt⟩
    have hwgc_full : windowGapCount pts J = (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) := by
      rw [hwgc_eq, Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hSJ_card]
    linarith

theorem windowGapCount_tendsto_of_vague
    (P31 : Prop31Concrete) (S1 : ConcreteSine1)
    (lam E : ℝ) (J : BoundedInterval)
    (hlam0 : 0 < lam) (hlam : lam < P31.lam₀) (hE : E ∈ I3 P31.e₂)
    (hrho : 0 < P31.rho lam E)
    (hvague : VagueConvViaLaplace (concreteUnifLaplace lam E (P31.rho lam E)) S1.laplace) :
    TendstoAtTopReal
      (concreteUnifWindowGapCount lam E (P31.rho lam E) J)
      J.length := by
  intro ε hε
  obtain ⟨M, hM, hS1_tail⟩ := S1_exists_large_M_right_from S1 J.a J.b (ε / 4) J.hab (by linarith)
  have hM_sub_pos : 0 ≤ J.a + M - 1 - J.b := by linarith
  let Jtail := BoundedInterval.mkIcc J.b (J.b + (J.a + M - 1 - J.b)) (by linarith)
  have hJtail_eq : Jtail = BoundedInterval.mkIcc J.b (J.a + M - 1) (by linarith) := by
    simp only [Jtail, BoundedInterval.mkIcc]; congr 1; ring
  have hvoid_conv := void_prob_tendsto P31 S1 lam E hlam0 hlam hE hvague J.b (J.a + M - 1) (by linarith)
  obtain ⟨L₁, hL₁⟩ := hvoid_conv (ε / 4) (by linarith)
  have hmean_conv := mean_count_tendsto P31 S1 lam E hlam0 hlam hE hvague J
  obtain ⟨L₂, hL₂⟩ := hmean_conv (ε / 2) (by linarith)
  obtain ⟨L₃, hL₃⟩ := eventually_hasValidComparisonScale lam hlam0
  refine ⟨max 1 (max L₁ (max L₂ L₃)), fun L hL => ?_⟩
  have hL_pos : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hL0 : L ≠ 0 := by omega
  haveI : NeZero L := ⟨hL0⟩
  haveI : IsProbabilityMeasure (uniformProductLaw L lam) :=
    isProbabilityMeasure_uniformProductLaw L lam hlam0
  have hL1 : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL2 : L₂ ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  have hL3 : L₃ ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  have hscale : HasValidComparisonScale L lam := hL₃ L hL3
  let rhoE := P31.rho lam E
  -- Integrability of unfoldedMinorCount and windowGapCount
  have hInt_cnt : Integrable (fun V => (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ))
      (uniformProductLaw L lam) := by
    refine Integrable.of_bound (measurable_unfoldedMinorCount_real L Finset.univ E rhoE hrho J).aestronglyMeasurable
      ((Finset.univ : Finset (Torus3 L)).card : ℝ) (Filter.Eventually.of_forall fun V => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast unfoldedMinorCount_le_card L Finset.univ E rhoE J V
  have hae_bds := windowGapCount_ae_bounds L lam E rhoE J (J.a + M - 1 - J.b) hM_sub_pos hlam0 hscale hrho
  have hInt_wgc : Integrable (fun V => windowGapCount (unfoldedEigenvalues L E rhoE V) J)
      (uniformProductLaw L lam) := by
    refine Integrable.of_bound (aemeasurable_unif_windowGapCount L lam E rhoE J hlam0 hscale hrho).aestronglyMeasurable
      ((Finset.univ : Finset (Torus3 L)).card : ℝ) ?_
    filter_upwards [hae_bds] with V hV
    rw [Real.norm_eq_abs, abs_of_nonneg hV.1]
    exact le_trans hV.2.1 (by exact_mod_cast unfoldedMinorCount_le_card L Finset.univ E rhoE J V)
  have hmeas_void : MeasurableSet {V | unfoldedMinorCount L Finset.univ E rhoE
      (BoundedInterval.mkIcc J.b (J.a + M - 1) (by linarith)) V = 0} :=
    measurableSet_unif_count_eq L E rhoE hrho _ 0
  have hInt_ind : Integrable
      (fun V => if unfoldedMinorCount L Finset.univ E rhoE
          (BoundedInterval.mkIcc J.b (J.a + M - 1) (by linarith)) V = 0 then (1 : ℝ) else 0)
      (uniformProductLaw L lam) := by
    have : (fun V => if unfoldedMinorCount L Finset.univ E rhoE
        (BoundedInterval.mkIcc J.b (J.a + M - 1) (by linarith)) V = 0 then (1 : ℝ) else 0) =
        Set.indicator {V | unfoldedMinorCount L Finset.univ E rhoE
          (BoundedInterval.mkIcc J.b (J.a + M - 1) (by linarith)) V = 0} (fun _ => (1 : ℝ)) := by
      ext V; simp [Set.indicator]
    rw [this]
    exact (integrable_const (1 : ℝ)).indicator hmeas_void
  have hint_ind_eq : (∫ V, (if unfoldedMinorCount L Finset.univ E rhoE
        (BoundedInterval.mkIcc J.b (J.a + M - 1) (by linarith)) V = 0 then (1 : ℝ) else 0)
        ∂(uniformProductLaw L lam)) =
      (uniformProductLaw L lam {V | unfoldedMinorCount L Finset.univ E rhoE
        (BoundedInterval.mkIcc J.b (J.a + M - 1) (by linarith)) V = 0}).toReal := by
    have : (fun V => if unfoldedMinorCount L Finset.univ E rhoE
        (BoundedInterval.mkIcc J.b (J.a + M - 1) (by linarith)) V = 0 then (1 : ℝ) else 0) =
        Set.indicator {V | unfoldedMinorCount L Finset.univ E rhoE
          (BoundedInterval.mkIcc J.b (J.a + M - 1) (by linarith)) V = 0} (fun _ => (1 : ℝ)) := by
      ext V; simp [Set.indicator]
    rw [this, MeasureTheory.integral_indicator_const _ hmeas_void, smul_eq_mul, mul_one,
      Measure.real_def]
  have hdiff_nonneg : 0 ≤ (∫ V, (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) ∂(uniformProductLaw L lam)) -
      concreteUnifWindowGapCount lam E rhoE J L := by
    simp only [concreteUnifWindowGapCount, dif_neg hL0, concreteExpectedWindowGapCount]
    rw [← integral_sub hInt_cnt hInt_wgc]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hae_bds] with V hV
    exact sub_nonneg.mpr hV.2.1
  have hdiff_le : (∫ V, (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) ∂(uniformProductLaw L lam)) -
      concreteUnifWindowGapCount lam E rhoE J L ≤
      (uniformProductLaw L lam {V | unfoldedMinorCount L Finset.univ E rhoE
        (BoundedInterval.mkIcc J.b (J.a + M - 1) (by linarith)) V = 0}).toReal := by
    simp only [concreteUnifWindowGapCount, dif_neg hL0, concreteExpectedWindowGapCount]
    rw [← integral_sub hInt_cnt hInt_wgc, ← hint_ind_eq]
    refine integral_mono_ae (hInt_cnt.sub hInt_wgc) hInt_ind ?_
    filter_upwards [hae_bds] with V hV
    have h1 := hV.2.2
    have hJeq : BoundedInterval.mkIcc J.b (J.b + (J.a + M - 1 - J.b)) (by linarith) =
        BoundedInterval.mkIcc J.b (J.a + M - 1) (by linarith) := by
      simp only [BoundedInterval.mkIcc]; congr 1; ring
    rwa [hJeq] at h1
  have hvoid_L_lt : (uniformProductLaw L lam {V | unfoldedMinorCount L Finset.univ E rhoE
        (BoundedInterval.mkIcc J.b (J.a + M - 1) (by linarith)) V = 0}).toReal < ε / 2 := by
    have hv1 : |(uniformProductLaw L lam {V | unfoldedMinorCount L Finset.univ E rhoE
          (BoundedInterval.mkIcc J.b (J.a + M - 1) (by linarith)) V = 0}).toReal -
        (S1.prob {ω | S1.count ω (BoundedInterval.mkIcc J.b (J.a + M - 1) (by linarith)) = 0}).toReal| < ε / 4 := by
      simpa only [dif_neg hL0] using hL₁ L hL1
    have hv2 := (abs_lt.mp hv1).2
    linarith
  have hmean_L_lt : |(∫ V, (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) ∂(uniformProductLaw L lam)) - J.length| < ε / 2 := by
    have hm1 := hL₂ L hL2
    simpa only [dif_neg hL0] using hm1
  have hdiff_abs : |concreteUnifWindowGapCount lam E rhoE J L -
      (∫ V, (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) ∂(uniformProductLaw L lam))| < ε / 2 := by
    rw [abs_sub_comm, abs_of_nonneg hdiff_nonneg]
    exact lt_of_le_of_lt hdiff_le hvoid_L_lt
  calc
    |concreteUnifWindowGapCount lam E rhoE J L - J.length|
        ≤ |concreteUnifWindowGapCount lam E rhoE J L -
            (∫ V, (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) ∂(uniformProductLaw L lam))| +
          |(∫ V, (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) ∂(uniformProductLaw L lam)) - J.length| := by
          have : concreteUnifWindowGapCount lam E rhoE J L - J.length =
              (concreteUnifWindowGapCount lam E rhoE J L -
                (∫ V, (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) ∂(uniformProductLaw L lam))) +
              ((∫ V, (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) ∂(uniformProductLaw L lam)) - J.length) := by ring
          rw [this]
          exact abs_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring


end Anderson3DGOE.Concrete
