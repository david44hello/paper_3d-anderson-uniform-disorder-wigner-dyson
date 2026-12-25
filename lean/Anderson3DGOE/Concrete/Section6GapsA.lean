-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Concrete.Section6GapsBase
import Mathlib.Tactic

@[expose] public section

namespace Anderson3DGOE.Concrete

open scoped BigOperators ENNReal
open MeasureTheory

/-! #### 4b. Measurability and Convergence of Window Gap Sums (`Corollary 1.2(a)`) -/

theorem aemeasurable_unif_windowGapSum (L : ℕ) [NeZero L]
    (lam E rhoE : ℝ) (J : BoundedInterval) (φ : ℝ → ℝ) (hφ : IsBoundedCont φ)
    (hlam0 : 0 < lam) (hscale : HasValidComparisonScale L lam) (hrho : 0 < rhoE) :
    AEMeasurable (fun V : Torus3 L → ℝ =>
      windowGapSum (unfoldedEigenvalues L E rhoE V) J φ)
      (uniformProductLaw L lam) := by
  classical
  by_cases hlen0 : J.a = J.b
  · have hae0 : ∀ᵐ V ∂(uniformProductLaw L lam),
        windowGapSum (unfoldedEigenvalues L E rhoE V) J φ = 0 := by
      filter_upwards [ae_notMem_pts_unif L lam E rhoE hlam0 hscale hrho J.a] with V hJa
      unfold windowGapSum
      refine Finset.sum_eq_zero fun x hx => ?_
      obtain ⟨hxS, hxJ⟩ := Finset.mem_filter.mp hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxS
      have hle1 : J.a ≤ unfoldedEigenvalues L E rhoE V i := by
        simp only [BoundedInterval.toSet, Set.mem_setOf_eq] at hxJ
        have h1 := hxJ.1
        cases hl : J.leftClosed <;> simp [hl] at h1 <;> linarith
      have hle2 : unfoldedEigenvalues L E rhoE V i ≤ J.b := by
        simp only [BoundedInterval.toSet, Set.mem_setOf_eq] at hxJ
        have h2 := hxJ.2
        cases hr : J.rightClosed <;> simp [hr] at h2 <;> linarith
      rw [← hlen0] at hle2
      exact False.elim (hJa i (le_antisymm hle2 hle1))
    exact aemeasurable_const.congr (hae0.mono fun V h => h.symm)
  · have hhab_lt : J.a < J.b := lt_of_le_of_ne J.hab hlen0
    have hlen_pos : 0 < J.length := sub_pos.mpr hhab_lt
    let cell (n r : ℕ) : BoundedInterval :=
      BoundedInterval.mkIco
        (J.a + (r : ℝ) * (J.length / (2 : ℝ) ^ n))
        (J.a + ((r : ℝ) + 1) * (J.length / (2 : ℝ) ^ n))
        (by
          have : 0 ≤ J.length / (2 : ℝ) ^ n := by positivity
          linarith)
    let rightEdge (n r : ℕ) : ℝ := J.a + ((r : ℝ) + 1) * (J.length / (2 : ℝ) ^ n)
    let rightVoidAt (t : ℝ) (n k : ℕ) (V : Torus3 L → ℝ) : Prop :=
      unfoldedMinorCount L Finset.univ E rhoE
        (BoundedInterval.mkIoc t (t + ((k + 1 : ℝ) / (2 : ℝ) ^ n))
          (le_add_of_nonneg_right (by positivity))) V = 0
    let hasRightAt (t : ℝ) (n : ℕ) (V : Torus3 L → ℝ) : Prop :=
      unfoldedMinorCount L Finset.univ E rhoE
        (BoundedInterval.mkIoc t (t + (2 : ℝ) ^ n)
          (le_add_of_nonneg_right (by positivity))) V ≠ 0
    let gapApproxCell (n r : ℕ) (V : Torus3 L → ℝ) : ℝ :=
      let t := rightEdge n r
      if unfoldedMinorCount L Finset.univ E rhoE (cell n r) V = 1 ∧ hasRightAt t n V then
        φ (((∑ k ∈ Finset.range (4 ^ n), if rightVoidAt t n k V then (1 : ℝ) else 0) + 1) / (2 : ℝ) ^ n)
      else
        0
    let approxSum (n : ℕ) (V : Torus3 L → ℝ) : ℝ :=
      ∑ r ∈ Finset.range (2 ^ n), gapApproxCell n r V
    have hmeas_approx : ∀ n : ℕ, Measurable (approxSum n) := by
      intro n
      refine Finset.measurable_sum _ fun r _ => ?_
      have hc1 : MeasurableSet {V | unfoldedMinorCount L Finset.univ E rhoE (cell n r) V = 1} :=
        measurableSet_unif_count_eq L E rhoE hrho (cell n r) 1
      have hR : MeasurableSet {V | hasRightAt (rightEdge n r) n V} :=
        (measurableSet_unif_count_eq L E rhoE hrho _ 0).compl
      have hsum : Measurable (fun V =>
          ((∑ k ∈ Finset.range (4 ^ n), if rightVoidAt (rightEdge n r) n k V then (1 : ℝ) else 0) + 1) / (2 : ℝ) ^ n) :=
        ((Finset.measurable_sum _ fun k _ =>
          Measurable.ite (measurableSet_unif_count_eq L E rhoE hrho _ 0)
            measurable_const measurable_const).add_const 1).div_const _
      exact Measurable.ite (hc1.inter hR) (hφ.1.measurable.comp hsum) measurable_const
    have hae_dyadic : ∀ᵐ V ∂(uniformProductLaw L lam),
        ∀ (n r : ℕ), ∀ i : Torus3 L, unfoldedEigenvalues L E rhoE V i ≠ rightEdge n r := by
      rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro r
      exact ae_notMem_pts_unif L lam E rhoE hlam0 hscale hrho (rightEdge n r)
    refine aemeasurable_of_tendsto_metrizable_ae Filter.atTop
      (fun n => (hmeas_approx n).aemeasurable) ?_
    filter_upwards [ae_hasSimpleSpectrum_uniformProductLaw L lam hlam0,
      ae_notMem_pts_unif L lam E rhoE hlam0 hscale hrho J.a,
      ae_notMem_pts_unif L lam E rhoE hlam0 hscale hrho J.b,
      hae_dyadic] with V hsimple hJa hJb hdyad
    let pts := unfoldedEigenvalues L E rhoE V
    have hinj := unfoldedEigenvalues_injective_of_simple L E hrho hsimple
    let S : Finset ℝ := Finset.univ.image pts
    let SJ : Finset ℝ := S.filter (fun x => x ∈ J.toSet)
    -- Minimum separation δ_min > 0 among distinct points of S, and radius bound R_max
    let δ_min : ℝ :=
      if hne : S.offDiag.Nonempty then
        (S.offDiag.image fun p : ℝ × ℝ => |p.1 - p.2|).min' (hne.image _)
      else 1
    have hδ_pos : 0 < δ_min := by
      dsimp only [δ_min]
      split_ifs with hne
      · obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image (fun p : ℝ × ℝ => |p.1 - p.2|)))
        rw [← heq]
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2)
      · norm_num
    have hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ_min ≤ |x - y| := by
      intro x hx y hy hxy
      have hp : (x, y) ∈ S.offDiag := Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩
      have hne : S.offDiag.Nonempty := ⟨(x, y), hp⟩
      dsimp only [δ_min]
      rw [dif_pos hne]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)
    let R_max : ℝ :=
      if hne : S.Nonempty then (S.image fun y : ℝ => |y|).max' (hne.image _) + 1 else 1
    have hR_bound : ∀ y ∈ S, |y| < R_max := by
      intro y hy
      have hne : S.Nonempty := ⟨y, hy⟩
      dsimp only [R_max]
      rw [dif_pos hne]
      have hle := Finset.le_max' (S.image fun z : ℝ => |z|) |y| (Finset.mem_image_of_mem _ hy)
      linarith
    -- Every x ∈ SJ has J.a < x < J.b
    have hx_Ioo : ∀ x ∈ SJ, J.a < x ∧ x < J.b := by
      intro x hx
      obtain ⟨hxS, hxJ⟩ := Finset.mem_filter.mp hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxS
      simp only [BoundedInterval.toSet, Set.mem_setOf_eq] at hxJ
      have h1 : J.a ≤ pts i := by have := hxJ.1; cases hl : J.leftClosed <;> simp [hl] at this <;> linarith
      have h2 : pts i ≤ J.b := by have := hxJ.2; cases hr : J.rightClosed <;> simp [hr] at this <;> linarith
      exact ⟨lt_of_le_of_ne h1 (hJa i).symm, lt_of_le_of_ne h2 (hJb i)⟩
    -- Define cell index of x ∈ SJ at level n
    let cellIdx (n : ℕ) (x : ℝ) : ℕ := ⌊(x - J.a) / (J.length / (2 : ℝ) ^ n)⌋₊
    -- For each x ∈ SJ, show convergence of the corresponding cell term!
    have hterm_tendsto : ∀ x ∈ SJ, Filter.Tendsto
        (fun n => gapApproxCell n (cellIdx n x) V) Filter.atTop
        (nhds (match successorGap pts x with | some g => φ g | none => 0)) := by
      intro x hxSJ
      have hxS : x ∈ S := (Finset.mem_filter.mp hxSJ).1
      have ⟨hxa, hxb⟩ := hx_Ioo x hxSJ
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (J.length / δ_min)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (R_max + |J.a| + |J.b| + 1)
      -- Helper: for n ≥ N₁, J.length / 2^n < δ_min and x ∈ cell n (cellIdx n x) uniquely!
      have hcell_unique : ∀ n : ℕ, max N₁ N₂ ≤ n →
          let r := cellIdx n x
          r < 2 ^ n ∧
          unfoldedMinorCount L Finset.univ E rhoE (cell n r) V = 1 ∧
          x < rightEdge n r ∧ rightEdge n r ≤ x + J.length / (2 : ℝ) ^ n ∧
          J.length / (2 : ℝ) ^ n < δ_min := by
        intro n hn
        have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
        have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have h2n_gt_n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
        have hstep_lt : J.length / (2 : ℝ) ^ n < δ_min := by
          have h1 : J.length / δ_min < (2 : ℝ) ^ n := by
            have : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn1; linarith
          have h2 : J.length < (2 : ℝ) ^ n * δ_min := by
            have := (div_lt_iff₀ hδ_pos).mp h1; linarith
          exact (div_lt_iff₀ h2n_pos).mpr (by linarith)
        set step := J.length / (2 : ℝ) ^ n
        have hstep_pos : 0 < step := div_pos hlen_pos h2n_pos
        set r := cellIdx n x
        have hr_lt : r < 2 ^ n := by
          have hlt : (x - J.a) / step < (2 : ℝ) ^ n := by
            rw [div_lt_iff₀ hstep_pos]
            have hmul : (2 : ℝ) ^ n * step = J.length := by
              simp only [step]; field_simp
            have : x - J.a < J.length := by simp only [BoundedInterval.length]; linarith
            linarith
          have hfloor_lt : (r : ℝ) < (2 : ℝ) ^ n :=
            lt_of_le_of_lt (Nat.floor_le (div_nonneg (by linarith) (le_of_lt hstep_pos))) hlt
          exact_mod_cast hfloor_lt
        have hx_in_cell : x ∈ (cell n r).toSet := by
          rw [mkIco_toSet, Set.mem_Ico]
          have hfl1 : (r : ℝ) ≤ (x - J.a) / step :=
            Nat.floor_le (div_nonneg (by linarith) (le_of_lt hstep_pos))
          have hfl2 : (x - J.a) / step < (r : ℝ) + 1 := Nat.lt_floor_add_one _
          constructor
          · have := (le_div_iff₀ hstep_pos).mp hfl1; linarith
          · have := (div_lt_iff₀ hstep_pos).mp hfl2; linarith
        have hre_gt : x < rightEdge n r := by
          rw [mkIco_toSet, Set.mem_Ico] at hx_in_cell; exact hx_in_cell.2
        have hre_lt : rightEdge n r ≤ x + step := by
          rw [mkIco_toSet, Set.mem_Ico] at hx_in_cell
          have h1 : J.a + (r : ℝ) * step ≤ x := hx_in_cell.1
          have hre_eq : rightEdge n r = (J.a + (r : ℝ) * step) + step := by
            simp only [rightEdge, step]; ring
          rw [hre_eq]; linarith
        have hcnt1 : unfoldedMinorCount L Finset.univ E rhoE (cell n r) V = 1 := by
          rw [← card_unfoldedEigenvalues_eq_unfoldedMinorCount L V E rhoE (cell n r)]
          obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hxS
          rw [Finset.card_eq_one]
          refine ⟨i₀, ?_⟩
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hi_mem
            by_contra hne
            have hpts_ne : pts i ≠ pts i₀ := fun heq => hne (hinj heq)
            have hdist := hsep (pts i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
              x hxS (by rw [← hi₀]; exact hpts_ne)
            rw [mkIco_toSet, Set.mem_Ico] at hi_mem hx_in_cell
            have habs : |pts i - x| < step := by
              rw [abs_lt]; constructor <;> linarith
            linarith
          · rintro rfl
            change pts i ∈ (cell n r).toSet
            rwa [hi₀]
        exact ⟨hr_lt, hcnt1, hre_gt, hre_lt, hstep_lt⟩
      -- Case split on whether x has a right neighbor in S
      unfold successorGap
      by_cases hR : (rightNeighbors pts x).Nonempty
      · rw [dif_pos hR]
        set y := (rightNeighbors pts x).min' hR
        set g := y - x
        have hy_mem := Finset.min'_mem (rightNeighbors pts x) hR
        have hyS : y ∈ S := (Finset.mem_filter.mp hy_mem).1
        have hxy : x < y := (Finset.mem_filter.mp hy_mem).2
        have hg_ge : δ_min ≤ g := by
          have := hsep y hyS x hxS (ne_of_gt hxy)
          rwa [abs_of_pos (sub_pos.mpr hxy)] at this
        have harg_tendsto : Filter.Tendsto (fun n =>
            ((∑ k ∈ Finset.range (4 ^ n), if rightVoidAt (rightEdge n (cellIdx n x)) n k V then (1 : ℝ) else 0) + 1) / (2 : ℝ) ^ n)
            Filter.atTop (nhds g) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨N₃, hN₃⟩ := exists_nat_gt ((J.length + 1) / ε)
          refine ⟨max (max N₁ N₂) N₃, fun n hn => ?_⟩
          have hn12 : max N₁ N₂ ≤ n := le_trans (le_max_left _ _) hn
          have hn3 : N₃ ≤ n := le_trans (le_max_right _ _) hn
          have ⟨_, _, hre_gt, hre_lt, hstep_lt⟩ := hcell_unique n hn12
          set r := cellIdx n x
          set t := rightEdge n r
          have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have h2n_gt_n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
          have hd_pos : 0 < y - t := by
            have ht_le : t ≤ x + J.length / (2 : ℝ) ^ n := hre_lt
            have hg' : δ_min ≤ y - x := hg_ge
            linarith
          have hd_lt_2n : y - t < (2 : ℝ) ^ n := by
            have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn12
            have h1 : R_max + |J.a| + |J.b| + 1 < (2 : ℝ) ^ n := by
              have : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2; linarith
            have hy_lt : |y| < R_max := hR_bound y hyS
            have hy_ub : y < R_max := (abs_lt.mp hy_lt).2
            have ht_lb : J.a ≤ t := le_of_lt (lt_trans hxa hre_gt)
            have hJa_lb : -|J.a| ≤ J.a := neg_abs_le J.a
            have hJb_nn : 0 ≤ |J.b| := abs_nonneg J.b
            linarith
          -- Characterize rightVoidAt t n k V ↔ (k + 1) / 2^n < y - t
          have hrv_iff : ∀ k : ℕ, rightVoidAt t n k V ↔ (k + 1 : ℝ) / (2 : ℝ) ^ n < y - t := by
            intro k
            simp only [rightVoidAt, unif_count_eq_zero_iff_image_disjoint, mkIoc_toSet, Set.mem_Ioc]
            constructor
            · intro hall
              by_contra hge; push Not at hge
              obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hyS
              apply hall i
              change pts i ∈ (BoundedInterval.mkIoc t (t + ((k + 1 : ℝ) / (2 : ℝ) ^ n))
                (le_add_of_nonneg_right (by positivity))).toSet
              rw [mkIoc_toSet, Set.mem_Ioc, hi]; exact ⟨by linarith, by linarith⟩
            · intro hlt i ⟨hti, hle⟩
              have hi_gt_x : x < pts i := lt_trans hre_gt hti
              have hi_rn : pts i ∈ rightNeighbors pts x :=
                Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hi_gt_x⟩
              have hy_le : y ≤ pts i := Finset.min'_le _ _ hi_rn
              linarith
          let mR : ℕ := ⌈(y - t) * (2 : ℝ) ^ n⌉₊ - 1
          have hprod_pos : 0 < (y - t) * (2 : ℝ) ^ n := mul_pos hd_pos h2n_pos
          have hceil_pos : 1 ≤ ⌈(y - t) * (2 : ℝ) ^ n⌉₊ :=
            Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hprod_pos).ne'
          have hmR_le : mR ≤ 4 ^ n := by
            have hprod_lt : (y - t) * (2 : ℝ) ^ n < (4 : ℝ) ^ n := by
              have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
              rw [h4]; exact mul_lt_mul_of_pos_right hd_lt_2n h2n_pos
            have hc : ⌈(y - t) * (2 : ℝ) ^ n⌉₊ ≤ 4 ^ n := by
              exact_mod_cast Nat.ceil_le.mpr (by exact_mod_cast le_of_lt hprod_lt)
            omega
          have hsum_val : (∑ k ∈ Finset.range (4 ^ n), if rightVoidAt t n k V then (1 : ℝ) else 0) = (mR : ℝ) := by
            have hcongr : ∀ k ∈ Finset.range (4 ^ n),
                (if rightVoidAt t n k V then (1 : ℝ) else 0) = if k ∈ Finset.range mR then (1 : ℝ) else 0 := by
              intro k _
              refine if_ctx_congr ?_ (fun _ => rfl) (fun _ => rfl)
              rw [hrv_iff k, Finset.mem_range, div_lt_iff₀ h2n_pos]
              constructor
              · intro hlt
                have hc : k + 1 < ⌈(y - t) * (2 : ℝ) ^ n⌉₊ := by
                  by_contra hge; push Not at hge
                  have : (⌈(y - t) * (2 : ℝ) ^ n⌉₊ : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast hge
                  linarith [Nat.le_ceil ((y - t) * (2 : ℝ) ^ n)]
                omega
              · intro hk
                have hk1 : k + 1 ≤ ⌈(y - t) * (2 : ℝ) ^ n⌉₊ - 1 := hk
                have hcast : ((⌈(y - t) * (2 : ℝ) ^ n⌉₊ - 1 : ℕ) : ℝ) = (⌈(y - t) * (2 : ℝ) ^ n⌉₊ : ℝ) - 1 := by
                  simpa using Nat.cast_sub (R := ℝ) hceil_pos
                have : (k + 1 : ℝ) ≤ (⌈(y - t) * (2 : ℝ) ^ n⌉₊ : ℝ) - 1 := by
                  rw [← hcast]; exact_mod_cast hk1
                linarith [Nat.ceil_lt_add_one (le_of_lt hprod_pos)]
            rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_mem,
              Finset.inter_eq_right.mpr (Finset.range_mono hmR_le)]
            simp
          rw [hsum_val, Real.dist_eq]
          have hmR_cast : (mR : ℝ) + 1 = (⌈(y - t) * (2 : ℝ) ^ n⌉₊ : ℝ) := by
            have hcast : ((⌈(y - t) * (2 : ℝ) ^ n⌉₊ - 1 : ℕ) : ℝ) = (⌈(y - t) * (2 : ℝ) ^ n⌉₊ : ℝ) - 1 := by
              simpa using Nat.cast_sub (R := ℝ) hceil_pos
            dsimp [mR]; linarith
          rw [hmR_cast]
          have h1 : y - t ≤ (⌈(y - t) * (2 : ℝ) ^ n⌉₊ : ℝ) / (2 : ℝ) ^ n := by
            rw [le_div_iff₀ h2n_pos]; exact Nat.le_ceil _
          have h2 : (⌈(y - t) * (2 : ℝ) ^ n⌉₊ : ℝ) / (2 : ℝ) ^ n < (y - t) + 1 / (2 : ℝ) ^ n := by
            rw [div_lt_iff₀ h2n_pos, add_mul, div_mul_cancel₀ _ (ne_of_gt h2n_pos)]
            exact Nat.ceil_lt_add_one (le_of_lt hprod_pos)
          have herr : |(⌈(y - t) * (2 : ℝ) ^ n⌉₊ : ℝ) / (2 : ℝ) ^ n - g| ≤ (J.length + 1) / (2 : ℝ) ^ n := by
            rw [abs_le]
            have : (J.length + 1) / (2 : ℝ) ^ n = J.length / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n := by ring
            rw [this]
            constructor <;> linarith
          have hlt_eps : (J.length + 1) / (2 : ℝ) ^ n < ε := by
            have hN3_le : (N₃ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn3
            have hdiv : (J.length + 1) / ε < (2 : ℝ) ^ n := by linarith
            rw [div_lt_iff₀ h2n_pos]
            have := (div_lt_iff₀ hε).mp hdiv
            linarith
          exact lt_of_le_of_lt herr hlt_eps
        have hcomp := (hφ.1.tendsto g).comp harg_tendsto
        refine hcomp.congr' ?_
        rw [Filter.EventuallyEq, Filter.eventually_atTop]
        refine ⟨max N₁ N₂, fun n hn => ?_⟩
        have ⟨_, hcnt1, hre_gt, hre_lt, hstep_lt⟩ := hcell_unique n hn
        have hhasR : hasRightAt (rightEdge n (cellIdx n x)) n V := by
          intro h0
          have hdisj := (unif_count_eq_zero_iff_image_disjoint L E rhoE _ V).mp h0
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hyS
          apply hdisj i
          change pts i ∈ (BoundedInterval.mkIoc (rightEdge n (cellIdx n x)) (rightEdge n (cellIdx n x) + (2 : ℝ) ^ n) _).toSet
          rw [mkIoc_toSet, Set.mem_Ioc, hi]
          have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
          have h2n_gt_n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
          have h1 : R_max + |J.a| + |J.b| + 1 < (2 : ℝ) ^ n := by
            have : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2; linarith
          have hy_ub : y < R_max := (abs_lt.mp (hR_bound y hyS)).2
          have hJa_lb : -|J.a| ≤ J.a := neg_abs_le J.a
          have hg' : δ_min ≤ y - x := hg_ge
          have ht_gt_Ja : J.a < rightEdge n (cellIdx n x) := lt_trans hxa hre_gt
          have ht_le : rightEdge n (cellIdx n x) ≤ x + J.length / (2 : ℝ) ^ n := hre_lt
          have hJb_nn : 0 ≤ |J.b| := abs_nonneg J.b
          exact ⟨by linarith, by linarith⟩
        simp only [Function.comp_def, gapApproxCell]
        rw [if_pos ⟨hcnt1, hhasR⟩]
      · -- No right neighbor of x: hasRightAt is false for ALL n ≥ max N₁ N₂!
        rw [dif_neg hR]
        refine tendsto_const_nhds.congr' ?_
        rw [Filter.EventuallyEq, Filter.eventually_atTop]
        refine ⟨max N₁ N₂, fun n hn => ?_⟩
        have ⟨_, _, hre_gt, _, _⟩ := hcell_unique n hn
        have hnoR : ¬ hasRightAt (rightEdge n (cellIdx n x)) n V := by
          intro hhasR
          apply hhasR
          rw [unif_count_eq_zero_iff_image_disjoint]
          intro i hi
          rw [mkIoc_toSet, Set.mem_Ioc] at hi
          exact hR ⟨pts i, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), lt_trans hre_gt hi.1⟩⟩
        simp only [gapApproxCell]
        exact (if_neg fun h => hnoR h.2).symm
    -- Finally, for n large enough, approxSum n V = ∑ x ∈ SJ, gapApproxCell n (cellIdx n x) V!
    have hsum_tendsto := tendsto_finset_sum SJ hterm_tendsto
    refine hsum_tendsto.congr' ?_
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (J.length / δ_min)
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    refine ⟨N₁, fun n hn => ?_⟩
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have h2n_gt_n : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    have hstep_lt : J.length / (2 : ℝ) ^ n < δ_min := by
      have h1 : J.length / δ_min < (2 : ℝ) ^ n := by
        have : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
      have h2 : J.length < (2 : ℝ) ^ n * δ_min := by
        have := (div_lt_iff₀ hδ_pos).mp h1; linarith
      exact (div_lt_iff₀ h2n_pos).mpr (by linarith)
    set step := J.length / (2 : ℝ) ^ n
    have hstep_pos : 0 < step := div_pos hlen_pos h2n_pos
    have hcell_mem : ∀ x ∈ SJ, cellIdx n x < 2 ^ n ∧ x ∈ (cell n (cellIdx n x)).toSet := by
      intro x hx
      have ⟨hxa, hxb⟩ := hx_Ioo x hx
      have hlt : (x - J.a) / step < (2 : ℝ) ^ n := by
        rw [div_lt_iff₀ hstep_pos]
        have hmul : (2 : ℝ) ^ n * step = J.length := by simp only [step]; field_simp
        have : x - J.a < J.length := by simp only [BoundedInterval.length]; linarith
        linarith
      have hr_lt : cellIdx n x < 2 ^ n := by
        have hfl : (cellIdx n x : ℝ) < (2 : ℝ) ^ n :=
          lt_of_le_of_lt (Nat.floor_le (div_nonneg (by linarith) (le_of_lt hstep_pos))) hlt
        exact_mod_cast hfl
      refine ⟨hr_lt, ?_⟩
      rw [mkIco_toSet, Set.mem_Ico]
      have hfl1 : (cellIdx n x : ℝ) ≤ (x - J.a) / step :=
        Nat.floor_le (div_nonneg (by linarith) (le_of_lt hstep_pos))
      have hfl2 : (x - J.a) / step < (cellIdx n x : ℝ) + 1 := Nat.lt_floor_add_one _
      exact ⟨by have := (le_div_iff₀ hstep_pos).mp hfl1; linarith,
             by have := (div_lt_iff₀ hstep_pos).mp hfl2; linarith⟩
    have hcellIdx_inj : Set.InjOn (cellIdx n) (SJ : Set ℝ) := by
      intro x hx y hy heq
      by_contra hne
      have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
      have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
      have hdist := hsep x hxS y hyS hne
      have hxm := (hcell_mem x hx).2
      have hym := (hcell_mem y hy).2
      rw [heq] at hxm
      rw [mkIco_toSet, Set.mem_Ico] at hxm hym
      have habs : |x - y| < step := by rw [abs_lt]; constructor <;> linarith
      linarith
    have himg_sub : SJ.image (cellIdx n) ⊆ Finset.range (2 ^ n) := by
      intro r hr
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_range.mpr (hcell_mem x hx).1
    dsimp only [approxSum]
    rw [← Finset.sum_subset himg_sub]
    · rw [Finset.sum_image hcellIdx_inj]
    · intro r hr hr_not
      have hr_lt : r < 2 ^ n := Finset.mem_range.mp hr
      have hcnt0 : unfoldedMinorCount L Finset.univ E rhoE (cell n r) V = 0 := by
        rw [unif_count_eq_zero_iff_image_disjoint]
        intro i hi
        rw [mkIco_toSet, Set.mem_Ico] at hi
        have hmul : (2 : ℝ) ^ n * step = J.length := by simp only [step]; field_simp
        have hr1_le : ((r : ℝ) + 1) * step ≤ J.length := by
          have : (r : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast hr_lt
          have := mul_le_mul_of_nonneg_right this (le_of_lt hstep_pos)
          linarith
        have hJa_lt : J.a < pts i :=
          lt_of_le_of_ne (by nlinarith [Nat.cast_nonneg (α := ℝ) r]) (hJa i).symm
        have hJb_gt : pts i < J.b := by
          have : J.a + J.length = J.b := by simp [BoundedInterval.length]
          linarith
        have hi_SJ : pts i ∈ SJ := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
          simp only [BoundedInterval.toSet, Set.mem_setOf_eq]
          constructor
          · cases J.leftClosed <;> simp <;> linarith
          · cases J.rightClosed <;> simp <;> linarith
        have hr_eq : cellIdx n (pts i) = r := by
          dsimp only [cellIdx]
          exact Nat.floor_eq_iff (div_nonneg (by linarith) (le_of_lt hstep_pos)) |>.mpr
            ⟨(le_div_iff₀ hstep_pos).mpr (by linarith), (div_lt_iff₀ hstep_pos).mpr (by linarith)⟩
        exact hr_not (Finset.mem_image.mpr ⟨pts i, hi_SJ, hr_eq⟩)
      dsimp only [gapApproxCell]
      exact if_neg fun h => by omega

/-! #### 4c. Unified Deterministic Grid Approximation for Window Gap Sums -/

section WindowGrid

open Classical

private noncomputable def wVoidInd (S : Set ℝ) (a b : ℝ) : ℝ :=
  if S ∩ Set.Icc a b = ∅ then 1 else 0

private noncomputable def wOccVoid (S : Set ℝ) (c δ s : ℝ) : ℝ :=
  wVoidInd S (c + δ) (c + δ + s) - wVoidInd S c (c + δ + s)

private noncomputable def wBinInd (S : Set ℝ) (c δ s₁ s₂ : ℝ) : ℝ :=
  wOccVoid S c δ s₁ - wOccVoid S c δ s₂

private noncomputable def wSuccGap (S : Set ℝ) (x : ℝ) : Option ℝ :=
  if (S ∩ Set.Ioi x).Nonempty then some (sInf (S ∩ Set.Ioi x) - x) else none

private lemma wSuccGap_eq_finset {ι : Type*} [Fintype ι] (pts : ι → ℝ) (x : ℝ) :
    wSuccGap (Set.range pts) x = successorGap pts x := by
  classical
  let Rfin : Finset ℝ := rightNeighbors pts x
  have hRset : (Rfin : Set ℝ) = Set.range pts ∩ Set.Ioi x := by
    ext y; simp [Rfin, rightNeighbors]
  unfold wSuccGap successorGap
  have hiff : (Set.range pts ∩ Set.Ioi x).Nonempty ↔ Rfin.Nonempty := by
    rw [← hRset, Finset.coe_nonempty]
  by_cases hne : Rfin.Nonempty
  · rw [if_pos (hiff.mpr hne), dif_pos hne]
    congr 1
    have hsInf : sInf (Set.range pts ∩ Set.Ioi x) = Rfin.min' hne := by
      rw [← hRset]
      apply le_antisymm
      · exact csInf_le Rfin.finite_toSet.bddBelow (Finset.min'_mem Rfin hne)
      · exact le_csInf (Finset.coe_nonempty.mpr hne) fun y hy => Finset.min'_le Rfin y hy
    rw [hsInf]
  · rw [if_neg (fun h => hne (hiff.mp h)), dif_neg hne]

private lemma wOccVoid_eq_indicator (S : Set ℝ) (c δ s : ℝ) (hδ : 0 < δ) (hs : 0 ≤ s) :
    wOccVoid S c δ s =
      if (S ∩ Set.Ico c (c + δ)).Nonempty ∧ S ∩ Set.Icc (c + δ) (c + δ + s) = ∅ then (1 : ℝ) else 0 :=
  (adjacent_occ_void_indicator S c δ s hδ hs).symm

private lemma wBinInd_nonneg_and_sum_le_one (S : Set ℝ) (c δ η : ℝ) (Q : ℕ)
    (hδ : 0 < δ) (hη : 0 < η) :
    (∀ j ∈ Finset.range Q, 0 ≤ wBinInd S c δ ((j : ℝ) * η) (((j : ℝ) + 1) * η)) ∧
    (∑ j ∈ Finset.range Q, wBinInd S c δ ((j : ℝ) * η) (((j : ℝ) + 1) * η)) ≤ 1 := by
  have hanti : ∀ j : ℕ,
      wOccVoid S c δ (((j : ℝ) + 1) * η) ≤ wOccVoid S c δ ((j : ℝ) * η) := by
    intro j
    rw [wOccVoid_eq_indicator S c δ _ hδ (by positivity),
        wOccVoid_eq_indicator S c δ _ hδ (by positivity)]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h2
      refine ⟨h1.1, ?_⟩
      rw [← Set.subset_empty_iff, ← h1.2]
      exact Set.inter_subset_inter_right S (Set.Icc_subset_Icc le_rfl (by nlinarith))
    · norm_num
    · exact le_rfl
  constructor
  · intro j _
    unfold wBinInd; linarith [hanti j]
  · have htel : (∑ j ∈ Finset.range Q, wBinInd S c δ ((j : ℝ) * η) (((j : ℝ) + 1) * η)) =
        wOccVoid S c δ 0 - wOccVoid S c δ ((Q : ℝ) * η) := by
      induction Q with
      | zero => simp
      | succ q ih =>
          rw [Finset.sum_range_succ, ih]
          unfold wBinInd
          push_cast; ring
    rw [htel, wOccVoid_eq_indicator S c δ 0 hδ le_rfl,
        wOccVoid_eq_indicator S c δ ((Q : ℝ) * η) hδ (by positivity)]
    split_ifs <;> norm_num

set_option maxHeartbeats 800000 in
private lemma windowGapSum_grid_approx_err
    (S : Set ℝ) (hfin : ∀ a b : ℝ, (S ∩ Set.Icc a b).Finite)
    (J : BoundedInterval) (hJ : 0 < J.length) (hJa : J.a ∉ S) (hJb : J.b ∉ S)
    (φ : ℝ → ℝ) (B : ℝ) (hB0 : 0 ≤ B) (hφB : ∀ x, |φ x| ≤ B)
    (M₀ : ℝ) (hM₀ : J.length < M₀)
    (K Q : ℕ) (hK : 1 ≤ K) (hQ : 1 ≤ Q) (γ δ_uc : ℝ) (hγ : 0 ≤ γ)
    (hmesh : J.length / K + M₀ / Q < δ_uc)
    (huc : ∀ s ∈ Set.Icc 0 (M₀ + J.length), ∀ t ∈ Set.Icc 0 (M₀ + J.length),
      |s - t| < δ_uc → |φ s - φ t| ≤ γ)
    (hgrid : ∀ r : ℕ, r ≤ K → J.a + (r : ℝ) * (J.length / K) ∉ S) :
    let δ := J.length / K
    let η := M₀ / Q
    let c := fun r : ℕ => J.a + (r : ℝ) * δ
    let hSJ_fin : (S ∩ J.toSet).Finite := (hfin J.a J.b).subset fun x hx => by
      refine ⟨hx.1, ?_, ?_⟩
      · have h1 := hx.2.1; cases hl : J.leftClosed <;> simp [hl] at h1 <;> linarith
      · have h2 := hx.2.2; cases hr : J.rightClosed <;> simp [hr] at h2 <;> linarith
    |(∑ x ∈ hSJ_fin.toFinset, match wSuccGap S x with | some g => φ g | none => 0) -
      ∑ r ∈ Finset.range K, ∑ j ∈ Finset.range Q,
        φ ((j : ℝ) * η) * wBinInd S (c r) δ ((j : ℝ) * η) (((j : ℝ) + 1) * η)| ≤
      γ * (hSJ_fin.toFinset.card : ℝ) +
      (2 * B) * (∑ r ∈ Finset.range K,
        (fallingFactorial ((hfin (c r) (c (r + 1))).subset
          (fun x hx => ⟨hx.1, hx.2.1, le_of_lt hx.2.2⟩) : (S ∩ Set.Ico (c r) (c (r + 1))).Finite).toFinset.card 2 : ℝ)) +
      (2 * B) * wVoidInd S J.b (J.a + M₀) := by
  intro δ η c hSJ_fin
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : K ≠ 0))
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : Q ≠ 0))
  have hδ : 0 < δ := div_pos hJ hKpos
  have hM₀_pos : 0 < M₀ := lt_trans hJ hM₀
  have hη : 0 < η := div_pos hM₀_pos hQpos
  have hc_step : ∀ r : ℕ, c (r + 1) = c r + δ := fun r => by
    simp only [c]; push_cast; ring
  have hcK : c K = J.b := by
    simp only [c, δ, BoundedInterval.length]
    rw [mul_div_cancel₀ _ (ne_of_gt hKpos)]; ring
  let cellFin (r : ℕ) : Finset ℝ :=
    ((hfin (c r) (c (r + 1))).subset (fun x hx => ⟨hx.1, hx.2.1, le_of_lt hx.2.2⟩) :
      (S ∩ Set.Ico (c r) (c (r + 1))).Finite).toFinset
  -- Partition hSJ_fin.toFinset into disjoint cellFin r for r ∈ range K
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) cellFin := by
    intro r₁ _ r₂ _ hne
    change Disjoint (cellFin r₁) (cellFin r₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have h1 := ((Set.Finite.mem_toFinset _).mp hx₁).2
    have h2 := ((Set.Finite.mem_toFinset _).mp hx₂).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (r₁ : ℝ) + 1 ≤ (r₂ : ℝ) := by exact_mod_cast hlt
      have : c (r₁ + 1) ≤ c r₂ := by simp only [c]; push_cast; nlinarith
      linarith [h1.2, h2.1]
    · have : (r₂ : ℝ) + 1 ≤ (r₁ : ℝ) := by exact_mod_cast hgt
      have : c (r₂ + 1) ≤ c r₁ := by simp only [c]; push_cast; nlinarith
      linarith [h2.2, h1.1]
  have hbiUnion : (Finset.range K).biUnion cellFin = hSJ_fin.toFinset := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, Set.Finite.mem_toFinset, Set.mem_inter_iff,
      Set.mem_Ico, cellFin]
    constructor
    · rintro ⟨r, hr, hxS, hlo, hhi⟩
      refine ⟨hxS, ?_⟩
      have hcr1_le : c (r + 1) ≤ J.b := by
        rw [← hcK]; simp only [c]
        have : (r : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hr
        push_cast; nlinarith
      have hcr_ge : J.a ≤ c r := by simp only [c]; nlinarith [Nat.cast_nonneg (α := ℝ) r]
      have hxa : J.a < x := lt_of_le_of_ne (le_trans hcr_ge hlo) (fun heq => hJa (heq ▸ hxS))
      have hxb : x < J.b := lt_of_lt_of_le hhi hcr1_le
      simp only [BoundedInterval.toSet, Set.mem_setOf_eq]
      constructor
      · cases J.leftClosed <;> simp <;> linarith
      · cases J.rightClosed <;> simp <;> linarith
    · rintro ⟨hxS, hxJ⟩
      have hxa : J.a < x := by
        simp only [BoundedInterval.toSet, Set.mem_setOf_eq] at hxJ
        have h1 := hxJ.1
        have hle : J.a ≤ x := by cases hl : J.leftClosed <;> simp [hl] at h1 <;> linarith
        exact lt_of_le_of_ne hle (fun heq => hJa (heq ▸ hxS))
      have hxb : x < J.b := by
        simp only [BoundedInterval.toSet, Set.mem_setOf_eq] at hxJ
        have h2 := hxJ.2
        have hle : x ≤ J.b := by cases hr : J.rightClosed <;> simp [hr] at h2 <;> linarith
        exact lt_of_le_of_ne hle (fun heq => hJb (heq ▸ hxS))
      let r := ⌊(x - J.a) / δ⌋₊
      have hr_lt : r < K := by
        have h1 : (x - J.a) / δ < (K : ℝ) := by
          rw [div_lt_iff₀ hδ]
          have : (K : ℝ) * δ = J.length := mul_div_cancel₀ _ (ne_of_gt hKpos)
          simp only [BoundedInterval.length] at this ⊢; linarith
        have h2 : (r : ℝ) < (K : ℝ) := lt_of_le_of_lt (Nat.floor_le (div_nonneg (by linarith) (le_of_lt hδ))) h1
        exact_mod_cast h2
      refine ⟨r, hr_lt, hxS, ?_, ?_⟩
      · have h0 : (r : ℝ) * δ ≤ x - J.a :=
          (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (by linarith) (le_of_lt hδ)))
        show J.a + (r : ℝ) * δ ≤ x
        linarith
      · have h1 : x - J.a < ((r : ℝ) + 1) * δ :=
          (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((x - J.a) / δ))
        show x < J.a + ((r + 1 : ℕ) : ℝ) * δ
        rw [Nat.cast_add, Nat.cast_one]
        linarith
  have hsum_split : (∑ x ∈ hSJ_fin.toFinset, match wSuccGap S x with | some g => φ g | none => 0) =
      ∑ r ∈ Finset.range K, ∑ x ∈ cellFin r, match wSuccGap S x with | some g => φ g | none => 0 := by
    rw [← hbiUnion, Finset.sum_biUnion hdisj]
  have hcard_split : (hSJ_fin.toFinset.card : ℝ) = ∑ r ∈ Finset.range K, ((cellFin r).card : ℝ) := by
    rw [← hbiUnion, Finset.card_biUnion hdisj, Nat.cast_sum]
  -- Define per-cell error and tail indicator
  let cellDiff (r : ℕ) : ℝ :=
    (∑ x ∈ cellFin r, match wSuccGap S x with | some g => φ g | none => 0) -
    ∑ j ∈ Finset.range Q, φ ((j : ℝ) * η) * wBinInd S (c r) δ ((j : ℝ) * η) (((j : ℝ) + 1) * η)
  let isTailCell (r : ℕ) : Prop :=
    (cellFin r).card = 1 ∧ ∃ x ∈ cellFin r, S ∩ Set.Ioc x (x + M₀) = ∅
  -- At most ONE cell r ∈ range K satisfies isTailCell r!
  have htail_unique : ∀ r₁ ∈ Finset.range K, ∀ r₂ ∈ Finset.range K,
      isTailCell r₁ → isTailCell r₂ → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ ⟨_, x₁, hx₁, hv₁⟩ ⟨_, x₂, hx₂, hv₂⟩
    have hx₁_Icc : x₁ ∈ S ∩ Set.Icc J.a J.b := by
      have hm' := (Set.Finite.mem_toFinset _).mp hx₁
      have hcr1_le : c (r₁ + 1) ≤ J.b := by
        rw [← hcK]; simp only [c]; push_cast
        have : (r₁ : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast Finset.mem_range.mp hr₁
        nlinarith
      exact ⟨hm'.1, le_trans (by simp only [c]; nlinarith [Nat.cast_nonneg (α := ℝ) r₁]) hm'.2.1,
        le_of_lt (lt_of_lt_of_le hm'.2.2 hcr1_le)⟩
    have hx₂_Icc : x₂ ∈ S ∩ Set.Icc J.a J.b := by
      have hm' := (Set.Finite.mem_toFinset _).mp hx₂
      have hcr2_le : c (r₂ + 1) ≤ J.b := by
        rw [← hcK]; simp only [c]; push_cast
        have : (r₂ : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast Finset.mem_range.mp hr₂
        nlinarith
      exact ⟨hm'.1, le_trans (by simp only [c]; nlinarith [Nat.cast_nonneg (α := ℝ) r₂]) hm'.2.1,
        le_of_lt (lt_of_lt_of_le hm'.2.2 hcr2_le)⟩
    have hx_eq : x₁ = x₂ :=
      tail_gap_at_most_one S J.a J.b M₀ (sub_pos.mp hJ) hM₀ x₁ x₂ hx₁_Icc hx₂_Icc hv₁ hv₂
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hr₁ hr₂ hne) hx₁ (hx_eq ▸ hx₂)
  -- Per-cell error bound!
  have hcell_bound : ∀ r ∈ Finset.range K,
      |cellDiff r| ≤
        γ * ((cellFin r).card : ℝ) +
        (2 * B) * (fallingFactorial (cellFin r).card 2 : ℝ) +
        (2 * B) * (if isTailCell r then (1 : ℝ) else 0) := by
    intro r hr
    have hr_lt : r < K := Finset.mem_range.mp hr
    have ⟨hbin_nn, hbin_sum⟩ := wBinInd_nonneg_and_sum_le_one S (c r) δ η Q hδ hη
    have hgrid_le_B : |∑ j ∈ Finset.range Q, φ ((j : ℝ) * η) * wBinInd S (c r) δ ((j : ℝ) * η) (((j : ℝ) + 1) * η)| ≤ B := by
      calc |∑ j ∈ Finset.range Q, φ ((j : ℝ) * η) * wBinInd S (c r) δ ((j : ℝ) * η) (((j : ℝ) + 1) * η)|
          ≤ ∑ j ∈ Finset.range Q, |φ ((j : ℝ) * η) * wBinInd S (c r) δ ((j : ℝ) * η) (((j : ℝ) + 1) * η)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range Q, B * wBinInd S (c r) δ ((j : ℝ) * η) (((j : ℝ) + 1) * η) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [abs_mul, abs_of_nonneg (hbin_nn j hj)]
            exact mul_le_mul_of_nonneg_right (hφB _) (hbin_nn j hj)
        _ = B * ∑ j ∈ Finset.range Q, wBinInd S (c r) δ ((j : ℝ) * η) (((j : ℝ) + 1) * η) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ B * 1 := mul_le_mul_of_nonneg_left hbin_sum hB0
        _ = B := mul_one B
    rcases Nat.lt_trichotomy (cellFin r).card 1 with h0 | h1 | h2
    · -- card = 0
      have hc0 : (cellFin r).card = 0 := by omega
      have hemp : cellFin r = ∅ := Finset.card_eq_zero.mp hc0
      have hS_emp : ¬ (S ∩ Set.Ico (c r) (c r + δ)).Nonempty := by
        rintro ⟨x, hx⟩
        have hmem : x ∈ cellFin r := (Set.Finite.mem_toFinset _).mpr (by rw [hc_step]; exact hx)
        rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
      have hbin0 : ∀ j : ℕ, wBinInd S (c r) δ ((j : ℝ) * η) (((j : ℝ) + 1) * η) = 0 := fun j => by
        unfold wBinInd
        rw [wOccVoid_eq_indicator S (c r) δ _ hδ (by positivity),
            wOccVoid_eq_indicator S (c r) δ _ hδ (by positivity),
            if_neg (fun h => hS_emp h.1), if_neg (fun h => hS_emp h.1), sub_self]
      have hd0 : cellDiff r = 0 := by
        simp only [cellDiff, hemp, Finset.sum_empty, hbin0, mul_zero, Finset.sum_const_zero, sub_self]
      rw [hd0, abs_zero]
      have htail_nn : (0 : ℝ) ≤ if isTailCell r then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      positivity
    · -- card = 1
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp h1
      have hx_mem : x ∈ cellFin r := by rw [hx_eq]; exact Finset.mem_singleton_self x
      have hx_set := (Set.Finite.mem_toFinset _).mp hx_mem
      have hxS : x ∈ S := hx_set.1
      have hx_Ico : c r ≤ x ∧ x < c (r + 1) := hx_set.2
      by_cases htail : S ∩ Set.Ioc x (x + M₀) = ∅
      · -- Subcase A: tail cell!
        have hist : isTailCell r := ⟨h1, x, hx_mem, htail⟩
        rw [if_pos hist, mul_one]
        have hterm_le : |(match wSuccGap S x with | some g => φ g | none => 0)| ≤ B := by
          cases wSuccGap S x
          · simp [hB0]
          · exact hφB _
        have hdiff_le : |cellDiff r| ≤ 2 * B := by
          simp only [cellDiff, hx_eq, Finset.sum_singleton]
          calc |(match wSuccGap S x with | some g => φ g | none => 0) -
                ∑ j ∈ Finset.range Q, φ ((j : ℝ) * η) * wBinInd S (c r) δ ((j : ℝ) * η) (((j : ℝ) + 1) * η)|
              ≤ |(match wSuccGap S x with | some g => φ g | none => 0)| +
                |∑ j ∈ Finset.range Q, φ ((j : ℝ) * η) * wBinInd S (c r) δ ((j : ℝ) * η) (((j : ℝ) + 1) * η)| :=
                abs_sub _ _
            _ ≤ B + B := add_le_add hterm_le hgrid_le_B
            _ = 2 * B := by ring
        have h1_nn : 0 ≤ γ * ((cellFin r).card : ℝ) := by positivity
        have h2_nn : 0 ≤ (2 * B) * (fallingFactorial (cellFin r).card 2 : ℝ) := by positivity
        linarith
      · -- Subcase B: successor exists in (x, x + M₀]!
        have hRne : (S ∩ Set.Ioc x (x + M₀)).Nonempty := Set.nonempty_iff_ne_empty.mpr htail
        have hRne' : (S ∩ Set.Ioi x).Nonempty := hRne.mono fun y hy => ⟨hy.1, hy.2.1⟩
        have hRfin : (S ∩ Set.Ioc x (x + M₀)).Finite :=
          (hfin x (x + M₀)).subset fun y hy => ⟨hy.1, le_of_lt hy.2.1, hy.2.2⟩
        have hsInf_eq : sInf (S ∩ Set.Ioi x) = sInf (S ∩ Set.Ioc x (x + M₀)) := by
          apply le_antisymm
          · exact csInf_le_csInf ⟨x, fun y hy => le_of_lt hy.2⟩ hRne fun y hy => ⟨hy.1, hy.2.1⟩
          · apply le_csInf hRne'
            intro y hy
            by_cases hym : y ≤ x + M₀
            · exact csInf_le hRfin.bddBelow ⟨hy.1, hy.2, hym⟩
            · push Not at hym
              obtain ⟨z, hz⟩ := hRne
              exact le_trans (csInf_le hRfin.bddBelow hz) (le_trans hz.2.2 (le_of_lt hym))
        set y := sInf (S ∩ Set.Ioi x)
        have hy_mem : y ∈ S ∩ Set.Ioc x (x + M₀) := by
          rw [hsInf_eq]; exact hRfin.isClosed.csInf_mem hRne hRfin.bddBelow
        set g := y - x
        have hg_pos : 0 < g := sub_pos.mpr hy_mem.2.1
        have hg_le : g ≤ M₀ := by linarith [hy_mem.2.2]
        -- Since cellFin r = {x} and c (r+1) ∉ S, y > c (r+1)!
        have hy_gt_cr1 : c (r + 1) < y := by
          by_contra hle; push Not at hle
          have hne_cr1 : y ≠ c (r + 1) := by
            intro heq
            have hc_eq : c (r + 1) = J.a + ((r + 1 : ℕ) : ℝ) * (J.length / K) := rfl
            rw [hc_eq] at heq
            exact hgrid (r + 1) (by omega) (heq ▸ hy_mem.1)
          have hy_in_cell : y ∈ cellFin r := (Set.Finite.mem_toFinset _).mpr
            ⟨hy_mem.1, le_trans hx_Ico.1 (le_of_lt hy_mem.2.1), lt_of_le_of_ne hle hne_cr1⟩
          rw [hx_eq, Finset.mem_singleton] at hy_in_cell
          linarith [hy_mem.2.1]
        set Y := y - c (r + 1)
        have hY_pos : 0 < Y := sub_pos.mpr hy_gt_cr1
        have hY_le : Y ≤ M₀ := by linarith [hx_Ico.2, hy_mem.2.2]
        -- For every s ≥ 0, S ∩ [c(r+1), c(r+1)+s] = ∅ ↔ s < Y
        have hvoid_iff : ∀ s : ℝ, 0 ≤ s → (S ∩ Set.Icc (c (r + 1)) (c (r + 1) + s) = ∅ ↔ s < Y) := by
          intro s hs
          constructor
          · intro hemp
            by_contra hge; push Not at hge
            have : y ∈ S ∩ Set.Icc (c (r + 1)) (c (r + 1) + s) :=
              ⟨hy_mem.1, le_of_lt hy_gt_cr1, by linarith⟩
            rw [hemp] at this; exact this
          · intro hlt
            ext z
            simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
            intro hzS hz1 hz2
            have hz_gt_x : x < z := lt_of_lt_of_le hx_Ico.2 hz1
            have hy_le_z : y ≤ z := csInf_le ⟨x, fun w hw => le_of_lt hw.2⟩ ⟨hzS, hz_gt_x⟩
            linarith
        have hcell_ne : (S ∩ Set.Ico (c r) (c r + δ)).Nonempty :=
          ⟨x, hxS, hx_Ico.1, by rw [← hc_step]; exact hx_Ico.2⟩
        have hbin_eq : ∀ j : ℕ, wBinInd S (c r) δ ((j : ℝ) * η) (((j : ℝ) + 1) * η) =
            if (j : ℝ) * η < Y ∧ Y ≤ ((j : ℝ) + 1) * η then (1 : ℝ) else 0 := by
          intro j
          rw [interval_indicator_eq_survival_diff _ _ Y (by nlinarith)]
          unfold wBinInd
          rw [wOccVoid_eq_indicator S (c r) δ _ hδ (by positivity),
              wOccVoid_eq_indicator S (c r) δ _ hδ (by positivity)]
          simp only [hcell_ne, true_and]
          have hv1 := hvoid_iff ((j : ℝ) * η) (by positivity)
          have hv2 := hvoid_iff (((j : ℝ) + 1) * η) (by positivity)
          simp only [← hc_step, hv1, hv2]
        let j₀ : ℕ := ⌈Y / η⌉₊ - 1
        have hceil_pos : 1 ≤ ⌈Y / η⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hY_pos hη)).ne'
        have hj₀_lt : j₀ < Q := by
          have hle : Y / η ≤ (Q : ℝ) := by
            rw [div_le_iff₀ hη]
            have : (Q : ℝ) * η = M₀ := mul_div_cancel₀ M₀ (ne_of_gt hQpos)
            linarith
          have hc : ⌈Y / η⌉₊ ≤ Q := Nat.ceil_le.mpr hle
          omega
        have hj₀_cast : (j₀ : ℝ) + 1 = (⌈Y / η⌉₊ : ℝ) := by
          have : ((⌈Y / η⌉₊ - 1 : ℕ) : ℝ) = (⌈Y / η⌉₊ : ℝ) - 1 := by
            simpa using Nat.cast_sub (R := ℝ) hceil_pos
          dsimp [j₀]; linarith
        have hY_in : (j₀ : ℝ) * η < Y ∧ Y ≤ ((j₀ : ℝ) + 1) * η := by
          constructor
          · have hlt := Nat.ceil_lt_add_one (le_of_lt (div_pos hY_pos hη))
            exact (lt_div_iff₀ hη).mp (by linarith)
          · rw [hj₀_cast]; exact (div_le_iff₀ hη).mp (Nat.le_ceil (Y / η))
        have hsum_j : (∑ j ∈ Finset.range Q, φ ((j : ℝ) * η) * wBinInd S (c r) δ ((j : ℝ) * η) (((j : ℝ) + 1) * η)) =
            φ ((j₀ : ℝ) * η) := by
          rw [Finset.sum_eq_single j₀]
          · rw [hbin_eq j₀, if_pos hY_in, mul_one]
          · intro j _ hjne
            rw [hbin_eq j, if_neg, mul_zero]
            rintro ⟨hj1, hj2⟩
            rcases lt_or_gt_of_ne hjne with hlt | hgt
            · have : (j : ℝ) + 1 ≤ (j₀ : ℝ) := by exact_mod_cast hlt
              have := mul_le_mul_of_nonneg_right this (le_of_lt hη)
              linarith [hY_in.1]
            · have : (j₀ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
              have := mul_le_mul_of_nonneg_right this (le_of_lt hη)
              linarith [hY_in.2]
          · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr hj₀_lt))
        have hsucc_eq : wSuccGap S x = some g := by
          unfold wSuccGap; rw [if_pos hRne']
        have hdiff_eq : cellDiff r = φ g - φ ((j₀ : ℝ) * η) := by
          simp only [cellDiff, hx_eq, Finset.sum_singleton, hsucc_eq, hsum_j]
        rw [hdiff_eq]
        have hg_mem : g ∈ Set.Icc 0 (M₀ + J.length) := ⟨le_of_lt hg_pos, by linarith⟩
        have hsj_mem : (j₀ : ℝ) * η ∈ Set.Icc 0 (M₀ + J.length) :=
          ⟨by positivity, by linarith [hY_in.1, hY_le]⟩
        have hdist : |g - (j₀ : ℝ) * η| < δ_uc := by
          have hnn : 0 ≤ g - (j₀ : ℝ) * η := by linarith [hY_in.1, hx_Ico.2]
          rw [abs_of_nonneg hnn]
          have h1 : g - Y = c (r + 1) - x := by simp only [g, Y]; ring
          have h2 : c (r + 1) - x ≤ δ := by rw [hc_step]; linarith [hx_Ico.1]
          linarith [hY_in.2]
        have herr : |φ g - φ ((j₀ : ℝ) * η)| ≤ γ := huc g hg_mem _ hsj_mem hdist
        have hcard1 : ((cellFin r).card : ℝ) = 1 := by exact_mod_cast h1
        have hff_nn : 0 ≤ (2 * B) * (fallingFactorial (cellFin r).card 2 : ℝ) := by positivity
        have htail_nn : (0 : ℝ) ≤ (2 * B) * (if isTailCell r then (1 : ℝ) else 0) := by
          have : (0 : ℝ) ≤ if isTailCell r then (1 : ℝ) else 0 := by split_ifs <;> norm_num
          positivity
        rw [hcard1, mul_one]
        linarith
    · -- card ≥ 2
      have h2' : 2 ≤ (cellFin r).card := by omega
      have hcell_le : |∑ x ∈ cellFin r, (match wSuccGap S x with | some g => φ g | none => 0)| ≤
          B * ((cellFin r).card : ℝ) := by
        calc |∑ x ∈ cellFin r, (match wSuccGap S x with | some g => φ g | none => 0)|
            ≤ ∑ x ∈ cellFin r, |(match wSuccGap S x with | some g => φ g | none => 0)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _x ∈ cellFin r, B := Finset.sum_le_sum fun x _ => by
              cases wSuccGap S x
              · simp [hB0]
              · exact hφB _
          _ = B * ((cellFin r).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hdiff_le : |cellDiff r| ≤ (2 * B) * ((cellFin r).card : ℝ) := by
        have hc1 : (1 : ℝ) ≤ ((cellFin r).card : ℝ) := by exact_mod_cast (by omega : 1 ≤ (cellFin r).card)
        calc |cellDiff r|
            ≤ |∑ x ∈ cellFin r, (match wSuccGap S x with | some g => φ g | none => 0)| +
              |∑ j ∈ Finset.range Q, φ ((j : ℝ) * η) * wBinInd S (c r) δ ((j : ℝ) * η) (((j : ℝ) + 1) * η)| :=
              abs_sub _ _
          _ ≤ B * ((cellFin r).card : ℝ) + B := add_le_add hcell_le hgrid_le_B
          _ ≤ (2 * B) * ((cellFin r).card : ℝ) := by nlinarith
      have hff_ge : ((cellFin r).card : ℝ) ≤ (fallingFactorial (cellFin r).card 2 : ℝ) := by
        exact_mod_cast nat_le_fallingFactorial_two h2'
      have h1_nn : 0 ≤ γ * ((cellFin r).card : ℝ) := by positivity
      have htail_nn : (0 : ℝ) ≤ (2 * B) * (if isTailCell r then (1 : ℝ) else 0) := by
        have : (0 : ℝ) ≤ if isTailCell r then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        positivity
      nlinarith
  -- Sum the tail indicators: at most ONE r ∈ range K has isTailCell r, and when it exists, wVoidInd S J.b (J.a + M₀) = 1!
  have htail_sum_le : (∑ r ∈ Finset.range K, if isTailCell r then (1 : ℝ) else 0) ≤ wVoidInd S J.b (J.a + M₀) := by
    by_cases hex : ∃ r₀ ∈ Finset.range K, isTailCell r₀
    · obtain ⟨r₀, hr₀, htc⟩ := hex
      have hsum1 : (∑ r ∈ Finset.range K, if isTailCell r then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single r₀]
        · exact if_pos htc
        · intro r hr hne
          exact if_neg fun htr => hne (htail_unique r hr r₀ hr₀ htr htc)
        · intro hnot; exact False.elim (hnot hr₀)
      obtain ⟨_, x₀, hx₀, hv₀⟩ := htc
      have hm' := (Set.Finite.mem_toFinset _).mp hx₀
      have hcr_le : c (r₀ + 1) ≤ J.b := by
        rw [← hcK]; simp only [c]; push_cast
        have : (r₀ : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast Finset.mem_range.mp hr₀
        nlinarith
      have hx₀_Icc : x₀ ∈ Set.Icc J.a J.b :=
        ⟨le_trans (by simp only [c]; nlinarith [Nat.cast_nonneg (α := ℝ) r₀]) hm'.2.1,
         le_of_lt (lt_of_lt_of_le hm'.2.2 hcr_le)⟩
      have hIoc_emp := tail_gap_implies_right_void S J.a J.b M₀ hM₀ x₀ hx₀_Icc hv₀
      have hIcc_emp : S ∩ Set.Icc J.b (J.a + M₀) = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
        intro hzS hz1 hz2
        have hzne : z ≠ J.b := fun heq => hJb (heq ▸ hzS)
        have hmem : z ∈ S ∩ Set.Ioc J.b (J.a + M₀) := ⟨hzS, lt_of_le_of_ne hz1 hzne.symm, hz2⟩
        rw [hIoc_emp] at hmem; exact hmem
      rw [hsum1]
      unfold wVoidInd; rw [if_pos hIcc_emp]
    · push Not at hex
      have hsum0 : (∑ r ∈ Finset.range K, if isTailCell r then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun r hr => if_neg (hex r hr)
      rw [hsum0]
      unfold wVoidInd; split_ifs <;> norm_num
  -- Combine all K cells!
  rw [hsum_split, ← Finset.sum_sub_distrib, hcard_split]
  calc |∑ r ∈ Finset.range K, cellDiff r|
      ≤ ∑ r ∈ Finset.range K, |cellDiff r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.range K,
          (γ * ((cellFin r).card : ℝ) +
           (2 * B) * (fallingFactorial (cellFin r).card 2 : ℝ) +
           (2 * B) * (if isTailCell r then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum hcell_bound
    _ = γ * (∑ r ∈ Finset.range K, ((cellFin r).card : ℝ)) +
        (2 * B) * (∑ r ∈ Finset.range K, (fallingFactorial (cellFin r).card 2 : ℝ)) +
        (2 * B) * (∑ r ∈ Finset.range K, if isTailCell r then (1 : ℝ) else 0) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ γ * (∑ r ∈ Finset.range K, ((cellFin r).card : ℝ)) +
        (2 * B) * (∑ r ∈ Finset.range K, (fallingFactorial (cellFin r).card 2 : ℝ)) +
        (2 * B) * wVoidInd S J.b (J.a + M₀) := by
        nlinarith

end WindowGrid

set_option maxHeartbeats 800000 in
theorem windowGapSum_tendsto_of_vague
    (P31 : Prop31Concrete) (S1 : ConcreteSine1)
    (lam E : ℝ) (J : BoundedInterval) (φ : ℝ → ℝ)
    (hlam0 : 0 < lam) (hlam : lam < P31.lam₀) (hE : E ∈ I3 P31.e₂)
    (hrho : 0 < P31.rho lam E)
    (hvague : VagueConvViaLaplace (concreteUnifLaplace lam E (P31.rho lam E)) S1.laplace)
    (hJ : 0 < J.length) (hφ : IsBoundedCont φ) :
    TendstoAtTopReal
      (concreteUnifWindowGapSum lam E (P31.rho lam E) J φ)
      (∫ ω, S1.windowGapSum J φ ω ∂S1.prob) := by
  classical
  set rhoE := P31.rho lam E
  obtain ⟨B₀, hφB₀⟩ := hφ.2
  let B : ℝ := max 0 B₀
  have hB0 : 0 ≤ B := le_max_left _ _
  have hφB : ∀ x, |φ x| ≤ B := fun x => le_trans (hφB₀ x) (le_max_right _ _)
  have hB1_pos : 0 < B + 1 := by linarith
  have hB1_ne : B + 1 ≠ 0 := ne_of_gt hB1_pos
  intro ε hε
  -- Step 1: Choose M ≥ J.length + 2 so M₀ := M - 1 > J.length and S1 void prob on [J.b, J.a + M₀] < ε / (48 (B + 1))
  obtain ⟨M, hM, hS1_tail⟩ :=
    S1_exists_large_M_right_from S1 J.a J.b (ε / (48 * (B + 1))) J.hab (by positivity)
  set M₀ := M - 1
  have hM₀_gt : J.length < M₀ := by simp only [BoundedInterval.length, M₀]; linarith
  have hM₀_pos : 0 < M₀ := lt_trans hJ hM₀_gt
  have hJb_le_M₀ : J.b ≤ J.a + M₀ := by simp only [BoundedInterval.length] at hM₀_gt; linarith
  have hS1_tail_M₀ : (S1.prob {ω | S1.count ω (BoundedInterval.mkIcc J.b (J.a + M₀) hJb_le_M₀) = 0}).toReal <
      ε / (48 * (B + 1)) := by
    have hJeq : BoundedInterval.mkIcc J.b (J.a + M₀) hJb_le_M₀ =
        BoundedInterval.mkIcc J.b (J.a + M - 1) (by linarith) := by
      simp only [BoundedInterval.mkIcc, M₀]; congr 1; ring
    simpa only [hJeq] using hS1_tail
  -- Step 2: Uniform continuity of φ on [0, M₀ + J.length] with target γ := ε / (12 * (J.length + 1))
  set γ : ℝ := ε / (12 * (J.length + 1))
  have hγ_pos : 0 < γ := by positivity
  have huc_on : UniformContinuousOn φ (Set.Icc 0 (M₀ + J.length)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ.1.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc_on
  obtain ⟨δ_uc, hδ_uc_pos, huc_raw⟩ := huc_on γ hγ_pos
  have huc : ∀ s ∈ Set.Icc 0 (M₀ + J.length), ∀ t ∈ Set.Icc 0 (M₀ + J.length),
      |s - t| < δ_uc → |φ s - φ t| ≤ γ := fun s hs t ht hst =>
    le_of_lt (by simpa only [Real.dist_eq] using huc_raw s hs t ht (by simpa only [Real.dist_eq] using hst))
  -- Choose K ≥ 1 and Q ≥ 1
  let C_max : ℝ := max (4 / (lam * rhoE)) S1.C_S1 + 1
  have hC_pos : 0 < C_max := by positivity
  have hC_unif : 4 / (lam * rhoE) ≤ C_max := by dsimp [C_max]; linarith [le_max_left (4 / (lam * rhoE)) S1.C_S1]
  have hC_S1 : S1.C_S1 ≤ C_max := by dsimp [C_max]; linarith [le_max_right (4 / (lam * rhoE)) S1.C_S1]
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (2 * J.length / δ_uc)
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt (24 * (B + 1) * C_max ^ 2 * J.length ^ 2 / ε)
  let K : ℕ := max 1 (max K₁ K₂)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : K ≠ 0))
  obtain ⟨Q₁, hQ₁⟩ := exists_nat_gt (2 * M₀ / δ_uc)
  let Q : ℕ := max 1 Q₁
  have hQ1 : 1 ≤ Q := le_max_left _ _
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : Q ≠ 0))
  set δ := J.length / K
  set η := M₀ / Q
  have hδ_pos : 0 < δ := div_pos hJ hKpos
  have hη_pos : 0 < η := div_pos hM₀_pos hQpos
  have hmesh : δ + η < δ_uc := by
    have hK_gt : 2 * J.length / δ_uc < (K : ℝ) :=
      lt_of_lt_of_le hK₁ (by exact_mod_cast le_trans (le_max_left K₁ K₂) (le_max_right 1 _))
    have hQ_gt : 2 * M₀ / δ_uc < (Q : ℝ) :=
      lt_of_lt_of_le hQ₁ (by exact_mod_cast le_max_right 1 Q₁)
    have h1 : δ < δ_uc / 2 := by
      have := (div_lt_iff₀ hδ_uc_pos).mp hK_gt
      rw [div_lt_iff₀ hKpos]; linarith
    have h2 : η < δ_uc / 2 := by
      have := (div_lt_iff₀ hδ_uc_pos).mp hQ_gt
      rw [div_lt_iff₀ hQpos]; linarith
    linarith
  have h2B_K : (2 * B) * ((K : ℝ) * (C_max * δ) ^ 2) < ε / 12 := by
    have hK_gt : 24 * (B + 1) * C_max ^ 2 * J.length ^ 2 / ε < (K : ℝ) :=
      lt_of_lt_of_le hK₂ (by exact_mod_cast le_trans (le_max_right K₁ K₂) (le_max_right 1 _))
    have hK_mul : 24 * (B + 1) * C_max ^ 2 * J.length ^ 2 < (K : ℝ) * ε :=
      (div_lt_iff₀ hε).mp hK_gt
    have heq : (K : ℝ) * (C_max * δ) ^ 2 = C_max ^ 2 * J.length ^ 2 / (K : ℝ) := by
      simp only [δ]; field_simp
    rw [heq]
    have hnn : 0 ≤ C_max ^ 2 * J.length ^ 2 / (K : ℝ) := by positivity
    calc (2 * B) * (C_max ^ 2 * J.length ^ 2 / (K : ℝ))
        ≤ (2 * (B + 1)) * (C_max ^ 2 * J.length ^ 2 / (K : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hnn
      _ = (2 * (B + 1) * C_max ^ 2 * J.length ^ 2) / (K : ℝ) := by ring
      _ < ((K : ℝ) * ε / 12) / (K : ℝ) := div_lt_div_of_pos_right (by linarith) hKpos
      _ = ε / 12 := by field_simp
  let c (r : ℕ) : ℝ := J.a + (r : ℝ) * δ
  let cellI (r : ℕ) : BoundedInterval := BoundedInterval.mkIco (c r) (c (r + 1)) (by
    simp only [c]; push_cast; linarith)
  have hcellI_len : ∀ r : ℕ, (cellI r).length = δ := fun r => by
    simp only [cellI, BoundedInterval.mkIco, BoundedInterval.length, c]; push_cast; ring
  -- Void probability helpers
  let pS1 (a b : ℝ) (hab : a ≤ b) : ℝ :=
    (S1.prob {ω | S1.count ω (BoundedInterval.mkIcc a b hab) = 0}).toReal
  let pUnif (a b : ℝ) (hab : a ≤ b) (L : ℕ) : ℝ :=
    if hL : L = 0 then 0 else
      haveI : NeZero L := ⟨hL⟩
      (uniformProductLaw L lam {V | unfoldedMinorCount L Finset.univ E rhoE
        (BoundedInterval.mkIcc a b hab) V = 0}).toReal
  have hp_conv : ∀ (a b : ℝ) (hab : a ≤ b), TendstoAtTopReal (pUnif a b hab) (pS1 a b hab) :=
    fun a b hab => void_prob_tendsto P31 S1 lam E hlam0 hlam hE hvague a b hab
  let occExpS1 (r : ℕ) (s : ℝ) (hs : 0 ≤ s) : ℝ :=
    pS1 (c r + δ) (c r + δ + s) (by linarith) - pS1 (c r) (c r + δ + s) (by linarith)
  let occExpUnif (r : ℕ) (s : ℝ) (hs : 0 ≤ s) (L : ℕ) : ℝ :=
    pUnif (c r + δ) (c r + δ + s) (by linarith) L - pUnif (c r) (c r + δ + s) (by linarith) L
  let binExpS1 (r j : ℕ) : ℝ :=
    occExpS1 r ((j : ℝ) * η) (by positivity) - occExpS1 r (((j : ℝ) + 1) * η) (by positivity)
  let binExpUnif (r j L : ℕ) : ℝ :=
    occExpUnif r ((j : ℝ) * η) (by positivity) L - occExpUnif r (((j : ℝ) + 1) * η) (by positivity) L
  let gridExpS1 : ℝ :=
    ∑ r ∈ Finset.range K, ∑ j ∈ Finset.range Q, φ ((j : ℝ) * η) * binExpS1 r j
  let gridExpUnif (L : ℕ) : ℝ :=
    ∑ r ∈ Finset.range K, ∑ j ∈ Finset.range Q, φ ((j : ℝ) * η) * binExpUnif r j L
  have hgrid_conv : TendstoAtTopReal gridExpUnif gridExpS1 := by
    refine tendstoAtTopReal_finset_sum (Finset.range K) _ _ fun r _ => ?_
    refine tendstoAtTopReal_finset_sum (Finset.range Q) _ _ fun j _ => ?_
    refine tendstoAtTopReal_const_mul _ ?_
    exact tendstoAtTopReal_sub
      (tendstoAtTopReal_sub (hp_conv _ _ _) (hp_conv _ _ _))
      (tendstoAtTopReal_sub (hp_conv _ _ _) (hp_conv _ _ _))
  -- Step 3: S1 approximation error |𝔼_{S1}[windowGapSum] - gridExpS1| < ε / 3
  have hInt_void_S1 : ∀ (a b : ℝ) (hab : a ≤ b),
      Integrable (fun ω => wVoidInd (S1.pts ω) a b) S1.prob ∧
      (∫ ω, wVoidInd (S1.pts ω) a b ∂S1.prob) = pS1 a b hab := by
    intro a b hab
    have hset : MeasurableSet {ω | S1.count ω (BoundedInterval.mkIcc a b hab) = 0} := by
      have hm := S1.measurable_count (BoundedInterval.mkIcc a b hab)
      have : {ω | S1.count ω (BoundedInterval.mkIcc a b hab) = 0} =
          (fun ω => (S1.count ω (BoundedInterval.mkIcc a b hab) : ℝ)) ⁻¹' {0} := by
        ext ω; simp [ConcreteSine1.count]
      rw [this]; exact hm (measurableSet_singleton 0)
    have hfun : (fun ω => wVoidInd (S1.pts ω) a b) =
        Set.indicator {ω | S1.count ω (BoundedInterval.mkIcc a b hab) = 0} (fun _ => (1 : ℝ)) := by
      ext ω
      simp only [wVoidInd, Set.indicator, Set.mem_setOf_eq, S1_count_eq_zero_iff_disjoint, mkIcc_toSet]
    rw [hfun]
    refine ⟨(integrable_const (1 : ℝ)).indicator hset, ?_⟩
    rw [integral_indicator_const _ hset, smul_eq_mul, mul_one, Measure.real_def]
  have hInt_bin_S1 : ∀ r j : ℕ,
      Integrable (fun ω => wBinInd (S1.pts ω) (c r) δ ((j : ℝ) * η) (((j : ℝ) + 1) * η)) S1.prob ∧
      (∫ ω, wBinInd (S1.pts ω) (c r) δ ((j : ℝ) * η) (((j : ℝ) + 1) * η) ∂S1.prob) = binExpS1 r j := by
    intro r j
    have h1 := hInt_void_S1 (c r + δ) (c r + δ + (j : ℝ) * η) (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (le_of_lt hη_pos)])
    have h2 := hInt_void_S1 (c r) (c r + δ + (j : ℝ) * η) (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (le_of_lt hη_pos)])
    have h3 := hInt_void_S1 (c r + δ) (c r + δ + ((j : ℝ) + 1) * η)
      (by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1) (le_of_lt hη_pos)])
    have h4 := hInt_void_S1 (c r) (c r + δ + ((j : ℝ) + 1) * η)
      (by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1) (le_of_lt hη_pos)])
    have h12 : Integrable (fun ω => wVoidInd (S1.pts ω) (c r + δ) (c r + δ + (j : ℝ) * η) -
        wVoidInd (S1.pts ω) (c r) (c r + δ + (j : ℝ) * η)) S1.prob := h1.1.sub h2.1
    have h34 : Integrable (fun ω => wVoidInd (S1.pts ω) (c r + δ) (c r + δ + ((j : ℝ) + 1) * η) -
        wVoidInd (S1.pts ω) (c r) (c r + δ + ((j : ℝ) + 1) * η)) S1.prob := h3.1.sub h4.1
    refine ⟨h12.sub h34, ?_⟩
    show (∫ ω, ((wVoidInd (S1.pts ω) (c r + δ) (c r + δ + (j : ℝ) * η) -
      wVoidInd (S1.pts ω) (c r) (c r + δ + (j : ℝ) * η)) -
      (wVoidInd (S1.pts ω) (c r + δ) (c r + δ + ((j : ℝ) + 1) * η) -
      wVoidInd (S1.pts ω) (c r) (c r + δ + ((j : ℝ) + 1) * η))) ∂S1.prob) = binExpS1 r j
    rw [integral_sub h12 h34, integral_sub h1.1 h2.1, integral_sub h3.1 h4.1,
      h1.2, h2.2, h3.2, h4.2]
  have hInt_grid_S1 : Integrable
      (fun ω => ∑ r ∈ Finset.range K, ∑ j ∈ Finset.range Q,
        φ ((j : ℝ) * η) * wBinInd (S1.pts ω) (c r) δ ((j : ℝ) * η) (((j : ℝ) + 1) * η)) S1.prob :=
    integrable_finset_sum _ fun r _ => integrable_finset_sum _ fun j _ => (hInt_bin_S1 r j).1.const_mul _
  have hEq_grid_S1 : (∫ ω, (∑ r ∈ Finset.range K, ∑ j ∈ Finset.range Q,
        φ ((j : ℝ) * η) * wBinInd (S1.pts ω) (c r) δ ((j : ℝ) * η) (((j : ℝ) + 1) * η)) ∂S1.prob) = gridExpS1 := by
    rw [integral_finset_sum _ fun r _ => integrable_finset_sum _ fun j _ => (hInt_bin_S1 r j).1.const_mul _]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_finset_sum _ fun j _ => (hInt_bin_S1 r j).1.const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, (hInt_bin_S1 r j).2]
  have hInt_wgs_S1 : Integrable (S1.windowGapSum J φ) S1.prob := S1.integrable_windowGapSum J φ hφ
  have hInt_cnt_S1 : Integrable (fun ω => (S1.count ω J : ℝ)) S1.prob := by
    have h1 := (S1.factorial_bound J 1 le_rfl).1
    have heq : (fun ω => (fallingFactorial (S1.pts_finite ω J).toFinset.card 1 : ℝ)) =
        fun ω => (S1.count ω J : ℝ) := by
      ext ω; simp [ConcreteSine1.count, fallingFactorial]
    rwa [heq] at h1
  have hS1_err : |(∫ ω, S1.windowGapSum J φ ω ∂S1.prob) - gridExpS1| < ε / 3 := by
    rw [← hEq_grid_S1, ← integral_sub hInt_wgs_S1 hInt_grid_S1]
    have hInt_ff2_S1 : ∀ r ∈ Finset.range K,
        Integrable (fun ω => (fallingFactorial (S1.count ω (cellI r)) 2 : ℝ)) S1.prob := fun r _ =>
      (S1.factorial_bound (cellI r) 2 (by norm_num)).1
    have hInt_tail_S1 := hInt_void_S1 J.b (J.a + M₀) hJb_le_M₀
    have hInt_ff2_sum_S1 : Integrable (fun ω => ∑ r ∈ Finset.range K, (fallingFactorial (S1.count ω (cellI r)) 2 : ℝ)) S1.prob :=
      integrable_finset_sum _ hInt_ff2_S1
    have hInt_t1_S1 : Integrable (fun ω => γ * (S1.count ω J : ℝ)) S1.prob := hInt_cnt_S1.const_mul γ
    have hInt_t2_S1 : Integrable (fun ω => (2 * B) * (∑ r ∈ Finset.range K, (fallingFactorial (S1.count ω (cellI r)) 2 : ℝ))) S1.prob :=
      hInt_ff2_sum_S1.const_mul (2 * B)
    have hInt_t12_S1 : Integrable (fun ω => γ * (S1.count ω J : ℝ) +
        (2 * B) * (∑ r ∈ Finset.range K, (fallingFactorial (S1.count ω (cellI r)) 2 : ℝ))) S1.prob :=
      hInt_t1_S1.add hInt_t2_S1
    have hInt_t3_S1 : Integrable (fun ω => (2 * B) * wVoidInd (S1.pts ω) J.b (J.a + M₀)) S1.prob :=
      hInt_tail_S1.1.const_mul (2 * B)
    have hrhs_int : Integrable (fun ω =>
        γ * (S1.count ω J : ℝ) +
        (2 * B) * (∑ r ∈ Finset.range K, (fallingFactorial (S1.count ω (cellI r)) 2 : ℝ)) +
        (2 * B) * wVoidInd (S1.pts ω) J.b (J.a + M₀)) S1.prob :=
      hInt_t12_S1.add hInt_t3_S1
    have hle1 := abs_integral_le_integral_abs (μ := S1.prob)
      (f := fun ω => S1.windowGapSum J φ ω -
        ∑ r ∈ Finset.range K, ∑ j ∈ Finset.range Q,
          φ ((j : ℝ) * η) * wBinInd (S1.pts ω) (c r) δ ((j : ℝ) * η) (((j : ℝ) + 1) * η))
    have hae_grid_S1 : ∀ᵐ ω ∂S1.prob, ∀ r : ℕ, r ≤ K → c r ∉ S1.pts ω := by
      rw [ae_all_iff]; intro r; by_cases hr : r ≤ K
      · exact (ae_notMem_pts_S1 S1 (c r)).mono fun ω h _ => h
      · exact Filter.Eventually.of_forall fun _ h => False.elim (hr h)
    have hle2 : (∫ ω, |S1.windowGapSum J φ ω -
          ∑ r ∈ Finset.range K, ∑ j ∈ Finset.range Q,
            φ ((j : ℝ) * η) * wBinInd (S1.pts ω) (c r) δ ((j : ℝ) * η) (((j : ℝ) + 1) * η)| ∂S1.prob) ≤
        ∫ ω, (γ * (S1.count ω J : ℝ) +
          (2 * B) * (∑ r ∈ Finset.range K, (fallingFactorial (S1.count ω (cellI r)) 2 : ℝ)) +
          (2 * B) * wVoidInd (S1.pts ω) J.b (J.a + M₀)) ∂S1.prob := by
      refine integral_mono_ae (hInt_wgs_S1.sub hInt_grid_S1).abs hrhs_int ?_
      filter_upwards [ae_notMem_pts_S1 S1 J.a, ae_notMem_pts_S1 S1 J.b, hae_grid_S1] with ω hJa hJb hgr
      have hfin : ∀ a b : ℝ, (S1.pts ω ∩ Set.Icc a b).Finite := fun a b => by
        by_cases hab : a ≤ b
        · simpa only [mkIcc_toSet] using S1.pts_finite ω (BoundedInterval.mkIcc a b hab)
        · simp [Set.Icc_eq_empty hab]
      have hbd := windowGapSum_grid_approx_err (S1.pts ω) hfin J hJ hJa hJb φ B hB0 hφB M₀ hM₀_gt K Q hK1 hQ1
        γ δ_uc (le_of_lt hγ_pos) hmesh huc hgr
      have hsucc_eq : ∀ x : ℝ, wSuccGap (S1.pts ω) x = S1.successorGap ω x := fun x => by
        unfold wSuccGap ConcreteSine1.successorGap; split_ifs <;> rfl
      have hfinJ_eq : ∀ (h1 : (S1.pts ω ∩ J.toSet).Finite), h1.toFinset = (S1.pts_finite ω J).toFinset :=
        fun h1 => by ext x; simp
      have hfinCell_eq : ∀ (r : ℕ) (h1 : (S1.pts ω ∩ Set.Ico (c r) (c (r + 1))).Finite),
          h1.toFinset.card = S1.count ω (cellI r) := fun r h1 => by
        unfold ConcreteSine1.count
        exact congrArg Finset.card (by ext x; simp [cellI, mkIco_toSet])
      have hbd' := hbd
      dsimp only at hbd'
      simp_rw [hsucc_eq, hfinJ_eq, hfinCell_eq] at hbd'
      exact hbd'
    have hrhs_le : (∫ ω, (γ * (S1.count ω J : ℝ) +
          (2 * B) * (∑ r ∈ Finset.range K, (fallingFactorial (S1.count ω (cellI r)) 2 : ℝ)) +
          (2 * B) * wVoidInd (S1.pts ω) J.b (J.a + M₀)) ∂S1.prob) < ε / 3 := by
      rw [integral_add hInt_t12_S1 hInt_t3_S1, integral_add hInt_t1_S1 hInt_t2_S1,
          integral_const_mul, integral_const_mul, integral_const_mul,
          integral_finset_sum _ hInt_ff2_S1, hInt_tail_S1.2]
      have h1 : γ * (∫ ω, (S1.count ω J : ℝ) ∂S1.prob) < ε / 12 := by
        rw [show (∫ ω, (S1.count ω J : ℝ) ∂S1.prob) = J.length from S1.unit_intensity J]
        have hlt : J.length < J.length + 1 := by linarith
        calc γ * J.length < γ * (J.length + 1) := mul_lt_mul_of_pos_left hlt hγ_pos
          _ = ε / 12 := by simp only [γ]; field_simp
      have h2 : (2 * B) * (∑ r ∈ Finset.range K, ∫ ω, (fallingFactorial (S1.count ω (cellI r)) 2 : ℝ) ∂S1.prob) < ε / 12 := by
        have hsum_le : (∑ r ∈ Finset.range K, ∫ ω, (fallingFactorial (S1.count ω (cellI r)) 2 : ℝ) ∂S1.prob) ≤
            (K : ℝ) * (C_max * δ) ^ 2 := by
          calc (∑ r ∈ Finset.range K, ∫ ω, (fallingFactorial (S1.count ω (cellI r)) 2 : ℝ) ∂S1.prob)
              ≤ ∑ _r ∈ Finset.range K, (C_max * δ) ^ 2 := by
                refine Finset.sum_le_sum fun r _ => ?_
                have hfb := (S1.factorial_bound (cellI r) 2 (by norm_num)).2
                rw [hcellI_len r] at hfb
                exact le_trans hfb (pow_le_pow_left₀ (mul_nonneg (le_of_lt S1.hC_S1_pos) (le_of_lt hδ_pos))
                  (mul_le_mul_of_nonneg_right hC_S1 (le_of_lt hδ_pos)) 2)
            _ = (K : ℝ) * (C_max * δ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsum_le (by positivity)) h2B_K
      have h3 : (2 * B) * pS1 J.b (J.a + M₀) hJb_le_M₀ < ε / 24 := by
        have hnn : 0 ≤ pS1 J.b (J.a + M₀) hJb_le_M₀ := ENNReal.toReal_nonneg
        calc (2 * B) * pS1 J.b (J.a + M₀) hJb_le_M₀
            ≤ (2 * (B + 1)) * pS1 J.b (J.a + M₀) hJb_le_M₀ :=
              mul_le_mul_of_nonneg_right (by linarith) hnn
          _ < (2 * (B + 1)) * (ε / (48 * (B + 1))) := mul_lt_mul_of_pos_left hS1_tail_M₀ (by positivity)
          _ = ε / 24 := by field_simp [hB1_ne]; ring
      linarith
    linarith
  -- Step 4: Pick L₀ large enough for valid scale, mean count ≤ J.length + 1, tail prob, and grid convergence
  obtain ⟨L_scale, hL_scale⟩ := eventually_hasValidComparisonScale lam hlam0
  obtain ⟨L_mean, hL_mean⟩ := mean_count_tendsto P31 S1 lam E hlam0 hlam hE hvague J 1 zero_lt_one
  obtain ⟨L_tail, hL_tail⟩ := hp_conv J.b (J.a + M₀) hJb_le_M₀ (ε / (48 * (B + 1))) (by positivity)
  obtain ⟨L_grid, hL_grid⟩ := hgrid_conv (ε / 3) (by linarith)
  refine ⟨max 1 (max L_scale (max L_mean (max L_tail L_grid))), fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hL0 : L ≠ 0 := by omega
  haveI : NeZero L := ⟨hL0⟩
  haveI : IsProbabilityMeasure (uniformProductLaw L lam) :=
    isProbabilityMeasure_uniformProductLaw L lam hlam0
  have hscale : HasValidComparisonScale L lam :=
    hL_scale L (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL)
  have hmean_err := hL_mean L (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL)
  have htail_err := hL_tail L (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL)
  have hgrid_err := hL_grid L (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL)
  -- Finite-volume integrability and expectation identities
  have hInt_void_U : ∀ (a b : ℝ) (hab : a ≤ b),
      Integrable (fun V => wVoidInd (Set.range (unfoldedEigenvalues L E rhoE V)) a b) (uniformProductLaw L lam) ∧
      (∫ V, wVoidInd (Set.range (unfoldedEigenvalues L E rhoE V)) a b ∂(uniformProductLaw L lam)) = pUnif a b hab L := by
    intro a b hab
    have hset : MeasurableSet {V | unfoldedMinorCount L Finset.univ E rhoE (BoundedInterval.mkIcc a b hab) V = 0} :=
      measurableSet_unif_count_eq L E rhoE hrho _ 0
    have hfun : (fun V => wVoidInd (Set.range (unfoldedEigenvalues L E rhoE V)) a b) =
        Set.indicator {V | unfoldedMinorCount L Finset.univ E rhoE (BoundedInterval.mkIcc a b hab) V = 0} (fun _ => (1 : ℝ)) := by
      ext V
      have hiff : Set.range (unfoldedEigenvalues L E rhoE V) ∩ Set.Icc a b = ∅ ↔
          unfoldedMinorCount L Finset.univ E rhoE (BoundedInterval.mkIcc a b hab) V = 0 := by
        rw [unif_count_eq_zero_iff_image_disjoint, mkIcc_toSet]
        constructor
        · intro hemp i hi
          have : unfoldedEigenvalues L E rhoE V i ∈ Set.range (unfoldedEigenvalues L E rhoE V) ∩ Set.Icc a b := ⟨⟨i, rfl⟩, hi⟩
          rw [hemp] at this; exact this
        · intro hall; ext x
          simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false, not_and]
          rintro ⟨i, rfl⟩ hi; exact hall i hi
      simp only [wVoidInd, Set.indicator, Set.mem_setOf_eq, hiff]
    rw [hfun]
    refine ⟨(integrable_const (1 : ℝ)).indicator hset, ?_⟩
    rw [integral_indicator_const _ hset, smul_eq_mul, mul_one, Measure.real_def]
    simp only [pUnif, dif_neg hL0]
  have hInt_bin_U : ∀ r j : ℕ,
      Integrable (fun V => wBinInd (Set.range (unfoldedEigenvalues L E rhoE V)) (c r) δ ((j : ℝ) * η) (((j : ℝ) + 1) * η))
        (uniformProductLaw L lam) ∧
      (∫ V, wBinInd (Set.range (unfoldedEigenvalues L E rhoE V)) (c r) δ ((j : ℝ) * η) (((j : ℝ) + 1) * η)
        ∂(uniformProductLaw L lam)) = binExpUnif r j L := by
    intro r j
    have h1 := hInt_void_U (c r + δ) (c r + δ + (j : ℝ) * η) (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (le_of_lt hη_pos)])
    have h2 := hInt_void_U (c r) (c r + δ + (j : ℝ) * η) (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (le_of_lt hη_pos)])
    have h3 := hInt_void_U (c r + δ) (c r + δ + ((j : ℝ) + 1) * η)
      (by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1) (le_of_lt hη_pos)])
    have h4 := hInt_void_U (c r) (c r + δ + ((j : ℝ) + 1) * η)
      (by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1) (le_of_lt hη_pos)])
    have h12 : Integrable (fun V => wVoidInd (Set.range (unfoldedEigenvalues L E rhoE V)) (c r + δ) (c r + δ + (j : ℝ) * η) -
        wVoidInd (Set.range (unfoldedEigenvalues L E rhoE V)) (c r) (c r + δ + (j : ℝ) * η)) (uniformProductLaw L lam) :=
      h1.1.sub h2.1
    have h34 : Integrable (fun V => wVoidInd (Set.range (unfoldedEigenvalues L E rhoE V)) (c r + δ) (c r + δ + ((j : ℝ) + 1) * η) -
        wVoidInd (Set.range (unfoldedEigenvalues L E rhoE V)) (c r) (c r + δ + ((j : ℝ) + 1) * η)) (uniformProductLaw L lam) :=
      h3.1.sub h4.1
    refine ⟨h12.sub h34, ?_⟩
    show (∫ V, ((wVoidInd (Set.range (unfoldedEigenvalues L E rhoE V)) (c r + δ) (c r + δ + (j : ℝ) * η) -
      wVoidInd (Set.range (unfoldedEigenvalues L E rhoE V)) (c r) (c r + δ + (j : ℝ) * η)) -
      (wVoidInd (Set.range (unfoldedEigenvalues L E rhoE V)) (c r + δ) (c r + δ + ((j : ℝ) + 1) * η) -
      wVoidInd (Set.range (unfoldedEigenvalues L E rhoE V)) (c r) (c r + δ + ((j : ℝ) + 1) * η)))
      ∂(uniformProductLaw L lam)) = binExpUnif r j L
    rw [integral_sub h12 h34, integral_sub h1.1 h2.1, integral_sub h3.1 h4.1,
      h1.2, h2.2, h3.2, h4.2]
  have hInt_grid_U : Integrable
      (fun V => ∑ r ∈ Finset.range K, ∑ j ∈ Finset.range Q,
        φ ((j : ℝ) * η) * wBinInd (Set.range (unfoldedEigenvalues L E rhoE V)) (c r) δ ((j : ℝ) * η) (((j : ℝ) + 1) * η))
      (uniformProductLaw L lam) :=
    integrable_finset_sum _ fun r _ => integrable_finset_sum _ fun j _ => (hInt_bin_U r j).1.const_mul _
  have hEq_grid_U : (∫ V, (∑ r ∈ Finset.range K, ∑ j ∈ Finset.range Q,
        φ ((j : ℝ) * η) * wBinInd (Set.range (unfoldedEigenvalues L E rhoE V)) (c r) δ ((j : ℝ) * η) (((j : ℝ) + 1) * η))
      ∂(uniformProductLaw L lam)) = gridExpUnif L := by
    rw [integral_finset_sum _ fun r _ => integrable_finset_sum _ fun j _ => (hInt_bin_U r j).1.const_mul _]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_finset_sum _ fun j _ => (hInt_bin_U r j).1.const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, (hInt_bin_U r j).2]
  have hInt_wgs_U : Integrable
      (fun V => windowGapSum (unfoldedEigenvalues L E rhoE V) J φ) (uniformProductLaw L lam) := by
    refine Integrable.of_bound
      (aemeasurable_unif_windowGapSum L lam E rhoE J φ hφ hlam0 hscale hrho).aestronglyMeasurable
      (B * ((Finset.univ : Finset (Torus3 L)).card : ℝ)) (Filter.Eventually.of_forall fun V => ?_)
    rw [Real.norm_eq_abs]
    unfold windowGapSum
    calc |∑ x ∈ (Finset.univ.image (unfoldedEigenvalues L E rhoE V)).filter (fun x => x ∈ J.toSet),
            (match successorGap (unfoldedEigenvalues L E rhoE V) x with | some g => φ g | none => 0)|
        ≤ ∑ x ∈ (Finset.univ.image (unfoldedEigenvalues L E rhoE V)).filter (fun x => x ∈ J.toSet),
            |(match successorGap (unfoldedEigenvalues L E rhoE V) x with | some g => φ g | none => 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ (Finset.univ.image (unfoldedEigenvalues L E rhoE V)).filter (fun x => x ∈ J.toSet), B :=
          Finset.sum_le_sum fun x _ => by cases successorGap (unfoldedEigenvalues L E rhoE V) x <;> simp [hB0, hφB]
      _ = B * (((Finset.univ.image (unfoldedEigenvalues L E rhoE V)).filter (fun x => x ∈ J.toSet)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ B * ((Finset.univ : Finset (Torus3 L)).card : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ hB0
          exact_mod_cast le_trans (Finset.card_filter_le _ _) Finset.card_image_le
  have hInt_cnt_U : Integrable
      (fun V => (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ)) (uniformProductLaw L lam) := by
    refine Integrable.of_bound
      (measurable_unfoldedMinorCount_real L Finset.univ E rhoE hrho J).aestronglyMeasurable
      ((Finset.univ : Finset (Torus3 L)).card : ℝ) (Filter.Eventually.of_forall fun V => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast unfoldedMinorCount_le_card L Finset.univ E rhoE J V
  have hInt_ff2_U : ∀ r ∈ Finset.range K,
      Integrable (fun V => (fallingFactorial (unfoldedMinorCount L Finset.univ E rhoE (cellI r) V) 2 : ℝ))
        (uniformProductLaw L lam) := fun r _ => by
    have hmeas : Measurable (fun V => (fallingFactorial (unfoldedMinorCount L Finset.univ E rhoE (cellI r) V) 2 : ℝ)) := by
      have hm := measurable_unfoldedMinorCount_real L Finset.univ E rhoE hrho (cellI r)
      have hnat : Measurable (fun V => unfoldedMinorCount L Finset.univ E rhoE (cellI r) V) := by
        intro s _
        have : (fun V => unfoldedMinorCount L Finset.univ E rhoE (cellI r) V) ⁻¹' s =
            (fun V => (unfoldedMinorCount L Finset.univ E rhoE (cellI r) V : ℝ)) ⁻¹' ((Nat.cast : ℕ → ℝ) '' s) := by
          ext V; simp only [Set.mem_preimage, Set.mem_image, Nat.cast_inj, exists_eq_right]
        rw [this]; exact hm ((Set.to_countable s).image _).measurableSet
      exact (Measurable.of_discrete (f := fun m : ℕ => (fallingFactorial m 2 : ℝ))).comp hnat
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (((Finset.univ : Finset (Torus3 L)).card : ℝ) ^ 2) (Filter.Eventually.of_forall fun V => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    have hle1 : (fallingFactorial (unfoldedMinorCount L Finset.univ E rhoE (cellI r) V) 2 : ℝ) ≤
        ((unfoldedMinorCount L Finset.univ E rhoE (cellI r) V : ℝ)) ^ 2 := by
      exact_mod_cast Nat.descFactorial_le_pow _ 2
    exact le_trans hle1 (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast unfoldedMinorCount_le_card L Finset.univ E rhoE (cellI r) V) 2)
  have hU_err : |concreteUnifWindowGapSum lam E rhoE J φ L - gridExpUnif L| < ε / 3 := by
    simp only [concreteUnifWindowGapSum, dif_neg hL0, concreteExpectedWindowGapSum]
    rw [← hEq_grid_U, ← integral_sub hInt_wgs_U hInt_grid_U]
    have hInt_tail_U := hInt_void_U J.b (J.a + M₀) hJb_le_M₀
    have hInt_ff2_sum_U : Integrable (fun V => ∑ r ∈ Finset.range K,
        (fallingFactorial (unfoldedMinorCount L Finset.univ E rhoE (cellI r) V) 2 : ℝ)) (uniformProductLaw L lam) :=
      integrable_finset_sum _ hInt_ff2_U
    have hInt_t1_U : Integrable (fun V => γ * (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ)) (uniformProductLaw L lam) :=
      hInt_cnt_U.const_mul γ
    have hInt_t2_U : Integrable (fun V => (2 * B) * (∑ r ∈ Finset.range K,
        (fallingFactorial (unfoldedMinorCount L Finset.univ E rhoE (cellI r) V) 2 : ℝ))) (uniformProductLaw L lam) :=
      hInt_ff2_sum_U.const_mul (2 * B)
    have hInt_t12_U : Integrable (fun V => γ * (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) +
        (2 * B) * (∑ r ∈ Finset.range K, (fallingFactorial (unfoldedMinorCount L Finset.univ E rhoE (cellI r) V) 2 : ℝ)))
        (uniformProductLaw L lam) := hInt_t1_U.add hInt_t2_U
    have hInt_t3_U : Integrable (fun V => (2 * B) * wVoidInd (Set.range (unfoldedEigenvalues L E rhoE V)) J.b (J.a + M₀))
        (uniformProductLaw L lam) := hInt_tail_U.1.const_mul (2 * B)
    have hrhs_int : Integrable (fun V =>
        γ * (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) +
        (2 * B) * (∑ r ∈ Finset.range K, (fallingFactorial (unfoldedMinorCount L Finset.univ E rhoE (cellI r) V) 2 : ℝ)) +
        (2 * B) * wVoidInd (Set.range (unfoldedEigenvalues L E rhoE V)) J.b (J.a + M₀))
        (uniformProductLaw L lam) := hInt_t12_U.add hInt_t3_U
    have hle1 := abs_integral_le_integral_abs (μ := uniformProductLaw L lam)
      (f := fun V => windowGapSum (unfoldedEigenvalues L E rhoE V) J φ -
        ∑ r ∈ Finset.range K, ∑ j ∈ Finset.range Q,
          φ ((j : ℝ) * η) * wBinInd (Set.range (unfoldedEigenvalues L E rhoE V)) (c r) δ ((j : ℝ) * η) (((j : ℝ) + 1) * η))
    have hae_grid_U : ∀ᵐ V ∂(uniformProductLaw L lam), ∀ r : ℕ, r ≤ K → c r ∉ Set.range (unfoldedEigenvalues L E rhoE V) := by
      rw [ae_all_iff]; intro r; by_cases hr : r ≤ K
      · exact (ae_notMem_pts_unif L lam E rhoE hlam0 hscale hrho (c r)).mono fun V hV _ ⟨i, hi⟩ => hV i hi
      · exact Filter.Eventually.of_forall fun _ h => False.elim (hr h)
    have hle2 : (∫ V, |windowGapSum (unfoldedEigenvalues L E rhoE V) J φ -
          ∑ r ∈ Finset.range K, ∑ j ∈ Finset.range Q,
            φ ((j : ℝ) * η) * wBinInd (Set.range (unfoldedEigenvalues L E rhoE V)) (c r) δ ((j : ℝ) * η) (((j : ℝ) + 1) * η)|
          ∂(uniformProductLaw L lam)) ≤
        ∫ V, (γ * (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) +
          (2 * B) * (∑ r ∈ Finset.range K, (fallingFactorial (unfoldedMinorCount L Finset.univ E rhoE (cellI r) V) 2 : ℝ)) +
          (2 * B) * wVoidInd (Set.range (unfoldedEigenvalues L E rhoE V)) J.b (J.a + M₀))
          ∂(uniformProductLaw L lam) := by
      refine integral_mono_ae (hInt_wgs_U.sub hInt_grid_U).abs hrhs_int ?_
      filter_upwards [ae_hasSimpleSpectrum_uniformProductLaw L lam hlam0,
        ae_notMem_pts_unif L lam E rhoE hlam0 hscale hrho J.a,
        ae_notMem_pts_unif L lam E rhoE hlam0 hscale hrho J.b,
        hae_grid_U] with V hsimple hJa hJb hgr
      let pts := unfoldedEigenvalues L E rhoE V
      have hinj := unfoldedEigenvalues_injective_of_simple L E hrho hsimple
      have hJa' : J.a ∉ Set.range pts := fun ⟨i, hi⟩ => hJa i hi
      have hJb' : J.b ∉ Set.range pts := fun ⟨i, hi⟩ => hJb i hi
      have hfin : ∀ a b : ℝ, (Set.range pts ∩ Set.Icc a b).Finite :=
        fun a b => (Set.finite_range _).subset Set.inter_subset_left
      have hbd := windowGapSum_grid_approx_err (Set.range pts) hfin J hJ hJa' hJb' φ B hB0 hφB M₀ hM₀_gt K Q hK1 hQ1
        γ δ_uc (le_of_lt hγ_pos) hmesh huc hgr
      -- Match finset of Set.range pts ∩ I with Finset.univ.image pts filter and unfoldedMinorCount!
      have hcard_eq : ∀ (I : BoundedInterval) (hI : (Set.range pts ∩ I.toSet).Finite),
          hI.toFinset.card = unfoldedMinorCount L Finset.univ E rhoE I V := fun I hI => by
        rw [← card_unfoldedEigenvalues_eq_unfoldedMinorCount L V E rhoE I]
        have hset : hI.toFinset = (Finset.univ.filter fun i : Torus3 L => pts i ∈ I.toSet).image pts := by
          ext x; simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_range,
            Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨i, rfl⟩, hi⟩; exact ⟨i, hi, rfl⟩
          · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, hi⟩
        rw [hset, Finset.card_image_of_injective _ hinj]
      have hJ_finset : ∀ (hI : (Set.range pts ∩ J.toSet).Finite),
          hI.toFinset = (Finset.univ.image pts).filter (fun x => x ∈ J.toSet) := fun hI => by
        ext x; simp
      have hcell_card : ∀ (r : ℕ) (hI : (Set.range pts ∩ Set.Ico (c r) (c (r + 1))).Finite),
          hI.toFinset.card = unfoldedMinorCount L Finset.univ E rhoE (cellI r) V := fun r hI => by
        have hI' : (Set.range pts ∩ (cellI r).toSet).Finite := by
          simpa only [cellI, mkIco_toSet] using hI
        have : hI.toFinset = hI'.toFinset := by ext x; simp [cellI, mkIco_toSet]
        rw [this, hcard_eq (cellI r) hI']
      have hJ_card : ((Finset.univ.image pts).filter (fun x => x ∈ J.toSet)).card =
          unfoldedMinorCount L Finset.univ E rhoE J V := by
        rw [← card_unfoldedEigenvalues_eq_unfoldedMinorCount L V E rhoE J]
        have hset : (Finset.univ.image pts).filter (fun x => x ∈ J.toSet) =
            (Finset.univ.filter fun i : Torus3 L => pts i ∈ J.toSet).image pts := by
          ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨i, rfl⟩, hi⟩; exact ⟨i, hi, rfl⟩
          · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, hi⟩
        rw [hset, Finset.card_image_of_injective _ hinj]
      have hbd' := hbd
      dsimp only at hbd'
      simp_rw [hJ_finset, wSuccGap_eq_finset, hJ_card, hcell_card] at hbd'
      exact hbd'
    have hrhs_le : (∫ V, (γ * (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) +
          (2 * B) * (∑ r ∈ Finset.range K, (fallingFactorial (unfoldedMinorCount L Finset.univ E rhoE (cellI r) V) 2 : ℝ)) +
          (2 * B) * wVoidInd (Set.range (unfoldedEigenvalues L E rhoE V)) J.b (J.a + M₀))
          ∂(uniformProductLaw L lam)) < ε / 3 := by
      rw [integral_add hInt_t12_U hInt_t3_U, integral_add hInt_t1_U hInt_t2_U,
          integral_const_mul, integral_const_mul, integral_const_mul,
          integral_finset_sum _ hInt_ff2_U, hInt_tail_U.2]
      have h1 : γ * (∫ V, (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) ∂(uniformProductLaw L lam)) < ε / 12 := by
        have hm1 : |(∫ V, (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) ∂(uniformProductLaw L lam)) - J.length| < 1 := by
          simpa only [dif_neg hL0] using hmean_err
        have hm_lt : (∫ V, (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) ∂(uniformProductLaw L lam)) < J.length + 1 := by
          linarith [(abs_lt.mp hm1).2]
        calc γ * (∫ V, (unfoldedMinorCount L Finset.univ E rhoE J V : ℝ) ∂(uniformProductLaw L lam))
            < γ * (J.length + 1) := mul_lt_mul_of_pos_left hm_lt hγ_pos
          _ = ε / 12 := by simp only [γ]; field_simp
      have h2 : (2 * B) * (∑ r ∈ Finset.range K,
          ∫ V, (fallingFactorial (unfoldedMinorCount L Finset.univ E rhoE (cellI r) V) 2 : ℝ) ∂(uniformProductLaw L lam)) < ε / 12 := by
        set J_cut := residualIndexSeq lam L
        have hJ_cut : IsResidualScale (torusSites L) lam J_cut := isResidualScale_residualIndexSeq hlam0 L hscale
        have hunif_eq : uniformProductLaw L lam = comparisonProductLaw L (.mixed ∅) lam J_cut := by
          unfold uniformProductLaw comparisonProductLaw; congr 1
        have hsum_le : (∑ r ∈ Finset.range K,
            ∫ V, (fallingFactorial (unfoldedMinorCount L Finset.univ E rhoE (cellI r) V) 2 : ℝ) ∂(uniformProductLaw L lam)) ≤
            (K : ℝ) * (C_max * δ) ^ 2 := by
          calc (∑ r ∈ Finset.range K,
                ∫ V, (fallingFactorial (unfoldedMinorCount L Finset.univ E rhoE (cellI r) V) 2 : ℝ) ∂(uniformProductLaw L lam))
              ≤ ∑ _r ∈ Finset.range K, (C_max * δ) ^ 2 := by
                refine Finset.sum_le_sum fun r _ => ?_
                have h61 := (concrete_lem_6_1_factorial_counts L (.mixed ∅) lam E rhoE J_cut
                  hlam0 hscale hJ_cut trivial hrho (cellI r) 2 Finset.univ).2
                rw [← hunif_eq, hcellI_len r] at h61
                exact le_trans h61 (pow_le_pow_left₀ (by positivity)
                  (mul_le_mul_of_nonneg_right hC_unif (le_of_lt hδ_pos)) 2)
            _ = (K : ℝ) * (C_max * δ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsum_le (by positivity)) h2B_K
      have h3 : (2 * B) * pUnif J.b (J.a + M₀) hJb_le_M₀ L < ε / 12 := by
        set pU : ℝ := pUnif J.b (J.a + M₀) hJb_le_M₀ L
        have htail_U_lt : pU < ε / (24 * (B + 1)) := by
          have hdiff : pU - pS1 J.b (J.a + M₀) hJb_le_M₀ < ε / (48 * (B + 1)) := (abs_lt.mp htail_err).2
          have hps : pS1 J.b (J.a + M₀) hJb_le_M₀ < ε / (48 * (B + 1)) := hS1_tail_M₀
          have heq : ε / (48 * (B + 1)) + ε / (48 * (B + 1)) = ε / (24 * (B + 1)) := by
            field_simp [hB1_ne]; ring
          linarith
        have hnn : 0 ≤ pU := by
          dsimp only [pU, pUnif]; rw [dif_neg hL0]; exact ENNReal.toReal_nonneg
        calc (2 * B) * pU
            ≤ (2 * (B + 1)) * pU := mul_le_mul_of_nonneg_right (by linarith) hnn
          _ < (2 * (B + 1)) * (ε / (24 * (B + 1))) := mul_lt_mul_of_pos_left htail_U_lt (by positivity)
          _ = ε / 12 := by field_simp [hB1_ne]; ring
      linarith
    linarith
  -- Step 5: Triangle inequality!
  have htri : concreteUnifWindowGapSum lam E rhoE J φ L - (∫ ω, S1.windowGapSum J φ ω ∂S1.prob) =
      (concreteUnifWindowGapSum lam E rhoE J φ L - gridExpUnif L) +
      ((gridExpUnif L - gridExpS1) + (gridExpS1 - (∫ ω, S1.windowGapSum J φ ω ∂S1.prob))) := by ring
  rw [htri]
  have h1 := abs_add_le (concreteUnifWindowGapSum lam E rhoE J φ L - gridExpUnif L)
    ((gridExpUnif L - gridExpS1) + (gridExpS1 - (∫ ω, S1.windowGapSum J φ ω ∂S1.prob)))
  have h2 := abs_add_le (gridExpUnif L - gridExpS1)
    (gridExpS1 - (∫ ω, S1.windowGapSum J φ ω ∂S1.prob))
  rw [abs_sub_comm] at hS1_err
  linarith

end Anderson3DGOE.Concrete
