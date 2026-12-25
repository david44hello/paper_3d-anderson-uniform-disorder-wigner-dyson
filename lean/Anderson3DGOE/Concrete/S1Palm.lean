-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Defs.ConcreteModel
public import Anderson3DGOE.Concrete.StageInterfaces
public import Anderson3DGOE.Concrete.GapHelpers
public import Anderson3DGOE.Concrete.GapVoidAndPalm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

namespace Anderson3DGOE.Concrete

open scoped BigOperators ENNReal
open MeasureTheory

/-- Concrete window gap sum of `S1` over a bounded interval `J`. -/
noncomputable def ConcreteSine1.windowGapSum (S1 : ConcreteSine1)
    (J : BoundedInterval) (φ : ℝ → ℝ) (ω : S1.Ω) : ℝ :=
  ∑ x ∈ (S1.pts_finite ω J).toFinset,
    match S1.successorGap ω x with
    | some g => φ g
    | none => 0

private lemma mkIco_toSet (a b : ℝ) (hab : a ≤ b) :
    (BoundedInterval.mkIco a b hab).toSet = Set.Ico a b := by
  ext x
  simp [BoundedInterval.mkIco, BoundedInterval.toSet]

private lemma mkIcc_toSet (a b : ℝ) (hab : a ≤ b) :
    (BoundedInterval.mkIcc a b hab).toSet = Set.Icc a b := by
  ext x
  simp [BoundedInterval.mkIcc, BoundedInterval.toSet]

private lemma mkIoc_toSet (a b : ℝ) (hab : a ≤ b) :
    (BoundedInterval.mkIoc a b hab).toSet = Set.Ioc a b := by
  ext x
  simp [BoundedInterval.mkIoc, BoundedInterval.toSet]

private lemma mkIoo_toSet (a b : ℝ) (hab : a ≤ b) :
    (BoundedInterval.mkIoo a b hab).toSet = Set.Ioo a b := by
  ext x
  simp [BoundedInterval.mkIoo, BoundedInterval.toSet]

private lemma toSet_subset_Icc (J : BoundedInterval) :
    J.toSet ⊆ Set.Icc J.a J.b := by
  intro x hx
  simp only [BoundedInterval.toSet, Set.mem_setOf_eq] at hx
  refine ⟨?_, ?_⟩
  · cases hL : J.leftClosed <;> simp [hL] at hx <;> linarith
  · cases hR : J.rightClosed <;> simp [hR] at hx <;> linarith

private lemma Ioo_subset_toSet (J : BoundedInterval) :
    Set.Ioo J.a J.b ⊆ J.toSet := by
  intro x hx
  simp only [Set.mem_Ioo] at hx
  simp only [BoundedInterval.toSet, Set.mem_setOf_eq]
  refine ⟨?_, ?_⟩
  · cases hL : J.leftClosed <;> simp [hL] <;> linarith
  · cases hR : J.rightClosed <;> simp [hR] <;> linarith

private lemma pts_inter_toSet_eq_inter_Ico_of_notMem (S1 : ConcreteSine1) (J : BoundedInterval)
    (ω : S1.Ω) (ha : J.a ∉ S1.pts ω) (hb : J.b ∉ S1.pts ω) :
    S1.pts ω ∩ J.toSet = S1.pts ω ∩ Set.Ico J.a J.b := by
  ext x
  constructor
  · rintro ⟨hxpts, hxJ⟩
    have hIcc := toSet_subset_Icc J hxJ
    refine ⟨hxpts, hIcc.1, lt_of_le_of_ne hIcc.2 ?_⟩
    rintro rfl
    exact hb hxpts
  · rintro ⟨hxpts, hax, hxb⟩
    refine ⟨hxpts, Ioo_subset_toSet J ⟨lt_of_le_of_ne hax ?_, hxb⟩⟩
    rintro rfl
    exact ha hxpts

private lemma windowGapSum_congr_pts_inter (S1 : ConcreteSine1)
    (J₁ J₂ : BoundedInterval) (φ : ℝ → ℝ) (ω : S1.Ω)
    (heq : S1.pts ω ∩ J₁.toSet = S1.pts ω ∩ J₂.toSet) :
    S1.windowGapSum J₁ φ ω = S1.windowGapSum J₂ φ ω := by
  unfold ConcreteSine1.windowGapSum
  have hfin : (S1.pts_finite ω J₁).toFinset = (S1.pts_finite ω J₂).toFinset := by
    ext x
    simp only [Set.Finite.mem_toFinset]
    rw [heq]
  rw [hfin]

private noncomputable def gapTerm (S1 : ConcreteSine1) (φ : ℝ → ℝ) (ω : S1.Ω) (x : ℝ) : ℝ :=
  match S1.successorGap ω x with
  | some g => φ g
  | none => 0

private lemma windowGapSum_abs_le (S1 : ConcreteSine1) (J : BoundedInterval) (φ : ℝ → ℝ)
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ x, |φ x| ≤ B) (ω : S1.Ω) :
    |S1.windowGapSum J φ ω| ≤ B * (S1.count ω J : ℝ) := by
  have hrew : S1.windowGapSum J φ ω =
      ∑ x ∈ (S1.pts_finite ω J).toFinset, gapTerm S1 φ ω x := rfl
  rw [hrew]
  unfold ConcreteSine1.count
  have h1 :
      |∑ x ∈ (S1.pts_finite ω J).toFinset, gapTerm S1 φ ω x| ≤
        ∑ x ∈ (S1.pts_finite ω J).toFinset, |gapTerm S1 φ ω x| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 :
      (∑ x ∈ (S1.pts_finite ω J).toFinset, |gapTerm S1 φ ω x|) ≤
      ∑ _x ∈ (S1.pts_finite ω J).toFinset, B := by
    refine Finset.sum_le_sum fun x _ => ?_
    unfold gapTerm
    cases S1.successorGap ω x with
    | none => simpa using hB0
    | some g => exact hB g
  have h3 : (∑ _x ∈ (S1.pts_finite ω J).toFinset, B) =
      B * ((S1.pts_finite ω J).toFinset.card : ℝ) := by
    simp [mul_comm]
  linarith

private lemma integrable_count_real (S1 : ConcreteSine1) (J : BoundedInterval) :
    Integrable (fun ω : S1.Ω => (S1.count ω J : ℝ)) S1.prob := by
  have h1 := (S1.factorial_bound J 1 le_rfl).1
  simpa [ConcreteSine1.count, fallingFactorial] using h1

private lemma measurableSet_count_eq (S1 : ConcreteSine1) (J : BoundedInterval) (m : ℕ) :
    MeasurableSet {ω : S1.Ω | S1.count ω J = m} := by
  have h : {ω : S1.Ω | S1.count ω J = m} =
      (fun ω : S1.Ω => (S1.count ω J : ℝ)) ⁻¹' ({(m : ℝ)} : Set ℝ) := by
    ext ω
    simp [ConcreteSine1.count]
  rw [h]
  exact S1.measurable_count J (MeasurableSingletonClass.measurableSet_singleton (m : ℝ))

private noncomputable def rightApproxAt (S1 : ConcreteSine1) (u : ℝ) (n : ℕ) (ω : S1.Ω) : ℝ :=
  ∑ k ∈ Finset.range (n * 2 ^ n),
    if S1.count ω (BoundedInterval.mkIoc u (u + ((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ))
      (by have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) := by positivity
          linarith)) = 0
    then (1 : ℝ) / (2 ^ n : ℝ) else 0

private lemma measurable_rightApproxAt (S1 : ConcreteSine1) (u : ℝ) (n : ℕ) :
    Measurable (rightApproxAt S1 u n) := by
  unfold rightApproxAt
  refine Finset.measurable_sum _ fun k _ => ?_
  have hset := measurableSet_count_eq S1
    (BoundedInterval.mkIoc u (u + ((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ))
      (by have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) := by positivity
          linarith)) 0
  exact Measurable.ite hset measurable_const measurable_const

private lemma csInf_mem_pts_inter_Ioi (S1 : ConcreteSine1) (ω : S1.Ω) (u : ℝ)
    (hne : (S1.pts ω ∩ Set.Ioi u).Nonempty) :
    sInf (S1.pts ω ∩ Set.Ioi u) ∈ S1.pts ω ∩ Set.Ioi u := by
  rcases hne with ⟨y₀, hy₀S, hy₀u⟩
  have hy₀u' : u < y₀ := hy₀u
  have hne₀ : (S1.pts ω ∩ Set.Ioi u).Nonempty := ⟨y₀, hy₀S, hy₀u'⟩
  have hfin : (S1.pts ω ∩ Set.Ioc u y₀).Finite := by
    have h1 := S1.pts_finite ω (BoundedInterval.mkIoc u y₀ (le_of_lt hy₀u'))
    rw [mkIoc_toSet u y₀ (le_of_lt hy₀u')] at h1
    exact h1
  have hne' : (S1.pts ω ∩ Set.Ioc u y₀).Nonempty := ⟨y₀, hy₀S, hy₀u', le_rfl⟩
  have hclosed_fin : IsClosed (S1.pts ω ∩ Set.Ioc u y₀) := hfin.isClosed
  have hmem_sub : sInf (S1.pts ω ∩ Set.Ioc u y₀) ∈ S1.pts ω ∩ Set.Ioc u y₀ :=
    hclosed_fin.csInf_mem hne' ⟨u, fun z hz => le_of_lt hz.2.1⟩
  have heq : sInf (S1.pts ω ∩ Set.Ioi u) = sInf (S1.pts ω ∩ Set.Ioc u y₀) := by
    apply le_antisymm
    · refine le_csInf hne' fun z hz => csInf_le ⟨u, fun w hw => le_of_lt hw.2⟩ ⟨hz.1, hz.2.1⟩
    · refine le_csInf hne₀ fun z hz => ?_
      by_cases hzy : z ≤ y₀
      · exact csInf_le ⟨u, fun w hw => le_of_lt hw.2.1⟩ ⟨hz.1, hz.2, hzy⟩
      · exact le_trans (csInf_le ⟨u, fun w hw => le_of_lt hw.2.1⟩ ⟨hy₀S, hy₀u', le_rfl⟩)
          (le_of_not_ge hzy)
  rw [heq]
  exact ⟨hmem_sub.1, hmem_sub.2.1⟩

private lemma csSup_mem_pts_inter_Iic (S1 : ConcreteSine1) (ω : S1.Ω) (u : ℝ)
    (hne : (S1.pts ω ∩ Set.Iic u).Nonempty) :
    sSup (S1.pts ω ∩ Set.Iic u) ∈ S1.pts ω ∩ Set.Iic u := by
  rcases hne with ⟨x₀, hx₀S, hx₀u⟩
  have hx₀u' : x₀ ≤ u := hx₀u
  have hne₀ : (S1.pts ω ∩ Set.Iic u).Nonempty := ⟨x₀, hx₀S, hx₀u'⟩
  have hfin : (S1.pts ω ∩ Set.Icc x₀ u).Finite := by
    have h1 := S1.pts_finite ω (BoundedInterval.mkIcc x₀ u hx₀u')
    rw [mkIcc_toSet x₀ u hx₀u'] at h1
    exact h1
  have hne' : (S1.pts ω ∩ Set.Icc x₀ u).Nonempty := ⟨x₀, hx₀S, le_rfl, hx₀u'⟩
  have hclosed_fin : IsClosed (S1.pts ω ∩ Set.Icc x₀ u) := hfin.isClosed
  have hmem_sub : sSup (S1.pts ω ∩ Set.Icc x₀ u) ∈ S1.pts ω ∩ Set.Icc x₀ u :=
    hclosed_fin.csSup_mem hne' ⟨u, fun z hz => hz.2.2⟩
  have heq : sSup (S1.pts ω ∩ Set.Iic u) = sSup (S1.pts ω ∩ Set.Icc x₀ u) := by
    apply le_antisymm
    · refine csSup_le hne₀ fun z hz => ?_
      by_cases hxz : x₀ ≤ z
      · exact le_csSup ⟨u, fun w hw => hw.2.2⟩ ⟨hz.1, hxz, hz.2⟩
      · exact le_trans (le_of_not_ge hxz)
          (le_csSup ⟨u, fun w hw => hw.2.2⟩ ⟨hx₀S, le_rfl, hx₀u'⟩)
    · refine csSup_le hne' fun z hz => le_csSup ⟨u, fun w hw => hw.2⟩ ⟨hz.1, hz.2.2⟩
  rw [heq]
  exact ⟨hmem_sub.1, hmem_sub.2.2⟩

private lemma rightApproxAt_bound (S1 : ConcreteSine1) (ω : S1.Ω) (u r₀ : ℝ) (n : ℕ)
    (hr₀_mem : r₀ ∈ S1.pts ω) (hur₀ : u < r₀)
    (hmin : ∀ z ∈ S1.pts ω ∩ Set.Ioi u, r₀ ≤ z)
    (hn_big : r₀ - u + 1 < (n : ℝ)) :
    |rightApproxAt S1 u n ω - (r₀ - u)| ≤ 2 / (2 ^ n : ℝ) := by
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have h2n_ge : (n : ℝ) ≤ (2 ^ n : ℝ) := by
    exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := n))
  set m : ℕ := ⌊(r₀ - u) * (2 ^ n : ℝ)⌋₊
  have hm_le : (m : ℝ) ≤ (r₀ - u) * (2 ^ n : ℝ) :=
    Nat.floor_le (mul_nonneg (by linarith) h2n_pos.le)
  have hm_gt : (r₀ - u) * (2 ^ n : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm_lt : m < n * 2 ^ n := by
    have h1 : (m : ℝ) < (n : ℝ) * (2 ^ n : ℝ) := by nlinarith
    exact_mod_cast h1
  let mkR (k : ℕ) : BoundedInterval :=
    BoundedInterval.mkIoc u (u + ((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ))
      (by have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) := by positivity
          linarith)
  have hzero_iff : ∀ k : ℕ, S1.count ω (mkR k) = 0 ↔
      u + ((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) < r₀ := by
    intro k
    unfold ConcreteSine1.count
    rw [Finset.card_eq_zero, Set.Finite.toFinset_eq_empty]
    constructor
    · intro hempty
      by_contra hge
      push_neg at hge
      have hmem : r₀ ∈ S1.pts ω ∩ (mkR k).toSet := by
        rw [mkIoc_toSet]
        exact ⟨hr₀_mem, hur₀, hge⟩
      rw [hempty] at hmem
      exact hmem
    · intro hlt
      ext z
      rw [mkIoc_toSet]
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false, not_and]
      intro hzS hzu hzk
      have hge : r₀ ≤ z := hmin z ⟨hzS, hzu⟩
      linarith
  set S_k := (Finset.range (n * 2 ^ n)).filter fun k => S1.count ω (mkR k) = 0
  have hsub1 : Finset.range (m - 1) ⊆ S_k := by
    intro k hk
    have hkm : k < m - 1 := Finset.mem_range.mp hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (hzero_iff k).mpr ?_⟩
    have h1 : ((k + 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : k + 1 < m)
    have h2 : ((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) < r₀ - u :=
      (div_lt_iff₀ h2n_pos).mpr (lt_of_lt_of_le h1 hm_le)
    linarith
  have hsub2 : S_k ⊆ Finset.range m := by
    intro k hk
    have h0 := (hzero_iff k).mp (Finset.mem_filter.mp hk).2
    have h1 : ((k + 1 : ℕ) : ℝ) < (r₀ - u) * (2 ^ n : ℝ) :=
      (div_lt_iff₀ h2n_pos).mp (by linarith)
    have h2 : k + 1 ≤ m := Nat.le_floor (le_of_lt h1)
    exact Finset.mem_range.mpr (by omega)
  have hcard_lo : m - 1 ≤ S_k.card := by
    simpa [Finset.card_range] using Finset.card_le_card hsub1
  have hcard_hi : S_k.card ≤ m := by
    simpa [Finset.card_range] using Finset.card_le_card hsub2
  have hsum_eq : rightApproxAt S1 u n ω = (S_k.card : ℝ) / (2 ^ n : ℝ) := by
    unfold rightApproxAt
    change (∑ k ∈ Finset.range (n * 2 ^ n),
        if S1.count ω (mkR k) = 0 then (1 : ℝ) / (2 ^ n : ℝ) else 0) = _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hcard_lo' : (m : ℝ) - 1 ≤ (S_k.card : ℝ) := by
    by_cases hm0 : m = 0
    · rw [hm0, Nat.cast_zero]
      have hnn : (0 : ℝ) ≤ (S_k.card : ℝ) := Nat.cast_nonneg _
      linarith
    · have hsub_c : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.pos_of_ne_zero hm0)]; simp
      have hle : ((m - 1 : ℕ) : ℝ) ≤ (S_k.card : ℝ) := by exact_mod_cast hcard_lo
      linarith
  have hcard_hi' : (S_k.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcard_hi
  rw [hsum_eq]
  have hrew : (S_k.card : ℝ) / (2 ^ n : ℝ) - (r₀ - u) =
      ((S_k.card : ℝ) - (r₀ - u) * (2 ^ n : ℝ)) / (2 ^ n : ℝ) := by
    field_simp [ne_of_gt h2n_pos]
  rw [hrew, abs_le]
  constructor
  · rw [← neg_div, div_le_div_iff_of_pos_right h2n_pos]; linarith
  · rw [div_le_div_iff_of_pos_right h2n_pos]; linarith

private lemma sInf_image_sub_const {S : Set ℝ} (hbdd : BddBelow S) (hne : S.Nonempty) (t : ℝ) :
    sInf ((fun z : ℝ => z - t) '' S) = sInf S - t := by
  have hbdd' : BddBelow ((fun z : ℝ => z - t) '' S) := by
    rcases hbdd with ⟨m, hm⟩
    refine ⟨m - t, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    linarith [hm hz]
  apply le_antisymm
  · have hle : ∀ z ∈ S, sInf ((fun w : ℝ => w - t) '' S) + t ≤ z := by
      intro z hz
      have h1 : sInf ((fun w : ℝ => w - t) '' S) ≤ z - t :=
        csInf_le hbdd' ⟨z, hz, rfl⟩
      linarith
    have h2 : sInf ((fun w : ℝ => w - t) '' S) + t ≤ sInf S :=
      le_csInf hne hle
    linarith
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    have h1 : sInf S ≤ z := csInf_le hbdd hz
    linarith

set_option maxHeartbeats 800000 in
private lemma aemeasurable_windowGapSum_of_continuous (S1 : ConcreteSine1)
    (J : BoundedInterval) (φ : ℝ → ℝ) (hφ : Continuous φ) :
    AEMeasurable (S1.windowGapSum J φ) S1.prob := by
  by_cases hab_eq : J.a = J.b
  · have hae0 : S1.windowGapSum J φ =ᵐ[S1.prob] fun _ => (0 : ℝ) := by
      filter_upwards [ae_notMem_pts_S1 S1 J.a] with ω ha
      unfold ConcreteSine1.windowGapSum
      have hempty : (S1.pts_finite ω J).toFinset = ∅ := by
        ext x
        simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Finset.notMem_empty, iff_false,
          not_and]
        intro hxS hxJ
        have hIcc := toSet_subset_Icc J hxJ
        have hxa : x = J.a := by linarith [hIcc.1, hIcc.2, hab_eq]
        rw [hxa] at hxS
        exact ha hxS
      rw [hempty]
      simp
    exact aemeasurable_const.congr hae0.symm
  · have hab_lt : J.a < J.b := lt_of_le_of_ne J.hab hab_eq
    let δ (n : ℕ) : ℝ := (J.b - J.a) / (2 ^ n : ℝ)
    have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n => div_pos (sub_pos.mpr hab_lt) (by positivity)
    let cell (n r : ℕ) : BoundedInterval :=
      BoundedInterval.mkIco (J.a + (r : ℝ) * δ n) (J.a + (r : ℝ) * δ n + δ n)
        (by linarith [hδ_pos n])
    let F (n : ℕ) (ω : S1.Ω) : ℝ :=
      ∑ r ∈ Finset.range (2 ^ n),
        if S1.count ω (cell n r) = 1 then
          φ (rightApproxAt S1 (J.a + (r : ℝ) * δ n + δ n) n ω)
        else 0
    have hF_meas : ∀ n : ℕ, Measurable (F n) := by
      intro n
      refine Finset.measurable_sum _ fun r _ => ?_
      exact Measurable.ite (measurableSet_count_eq S1 (cell n r) 1)
        (hφ.measurable.comp (measurable_rightApproxAt S1 (J.a + (r : ℝ) * δ n + δ n) n))
        measurable_const
    have hae_conv : ∀ᵐ ω ∂S1.prob,
        Filter.Tendsto (fun n => F n ω) Filter.atTop (nhds (S1.windowGapSum J φ ω)) := by
      filter_upwards [S1.ae_biinfinite, ae_notMem_pts_S1 S1 J.a, ae_notMem_pts_S1 S1 J.b] with
        ω hbi ha hb
      let P : Finset ℝ := (S1.pts_finite ω J).toFinset
      have hP_mem : ∀ x, x ∈ P ↔ x ∈ S1.pts ω ∧ J.a < x ∧ x < J.b := by
        intro x
        rw [Set.Finite.mem_toFinset, pts_inter_toSet_eq_inter_Ico_of_notMem S1 J ω ha hb]
        simp only [Set.mem_inter_iff, Set.mem_Ico]
        constructor
        · rintro ⟨hxS, hax, hxb⟩
          refine ⟨hxS, lt_of_le_of_ne hax ?_, hxb⟩
          rintro rfl; exact ha hxS
        · rintro ⟨hxS, hax, hxb⟩
          exact ⟨hxS, le_of_lt hax, hxb⟩
      by_cases hP_empty : P = ∅
      · have hsum0 : S1.windowGapSum J φ ω = 0 := by
          unfold ConcreteSine1.windowGapSum
          change ∑ x ∈ P, _ = 0
          rw [hP_empty]; simp
        have hF0 : ∀ n : ℕ, F n ω = 0 := by
          intro n
          dsimp only [F]
          refine Finset.sum_eq_zero fun r hr => ?_
          have hr_lt : (r : ℝ) < (2 ^ n : ℝ) := by exact_mod_cast (Finset.mem_range.mp hr)
          have hcnt0 : S1.count ω (cell n r) = 0 := by
            unfold ConcreteSine1.count
            rw [Finset.card_eq_zero, Set.Finite.toFinset_eq_empty]
            ext z
            rw [mkIco_toSet]
            simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_empty_iff_false, iff_false, not_and]
            intro hzS h1 h2
            have hcell_hi : J.a + (r : ℝ) * δ n + δ n ≤ J.b := by
              have hle1 : (r : ℝ) + 1 ≤ (2 ^ n : ℝ) := by
                have : r + 1 ≤ 2 ^ n := Finset.mem_range.mp hr
                exact_mod_cast this
              have : ((r : ℝ) + 1) * δ n ≤ (2 ^ n : ℝ) * δ n :=
                mul_le_mul_of_nonneg_right hle1 (le_of_lt (hδ_pos n))
              have h2nδ : (2 ^ n : ℝ) * δ n = J.b - J.a := by
                dsimp only [δ]; field_simp
              linarith
            have hcell_lo : J.a ≤ J.a + (r : ℝ) * δ n := by
              have : 0 ≤ (r : ℝ) * δ n := mul_nonneg (Nat.cast_nonneg r) (le_of_lt (hδ_pos n))
              linarith
            have hzP : z ∈ P := (hP_mem z).mpr
              ⟨hzS, lt_of_le_of_ne (le_trans hcell_lo h1) (fun h => ha (h ▸ hzS)),
               lt_of_lt_of_le h2 hcell_hi⟩
            rw [hP_empty] at hzP
            exact Finset.notMem_empty z hzP
          rw [if_neg (by omega)]
        rw [hsum0]
        simp_rw [hF0]
        exact tendsto_const_nhds
      · have hP_ne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hP_empty
        let succPt (x : ℝ) : ℝ := sInf (S1.pts ω ∩ Set.Ioi x)
        have hsucc_mem : ∀ x : ℝ, succPt x ∈ S1.pts ω ∧ x < succPt x := by
          intro x
          have hm := csInf_mem_pts_inter_Ioi S1 ω x (hbi x).1
          exact ⟨hm.1, hm.2⟩
        have hsucc_min : ∀ x z : ℝ, z ∈ S1.pts ω ∩ Set.Ioi x → succPt x ≤ z := by
          intro x z hz
          exact csInf_le ⟨x, fun w hw => le_of_lt hw.2⟩ hz
        have hgap_eq : ∀ x ∈ P, S1.successorGap ω x = some (succPt x - x) := by
          intro x _
          unfold ConcreteSine1.successorGap
          rw [dif_pos (hbi x).1]
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hcard_pos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hP_ne.card_pos
        have hεP : 0 < ε / (P.card : ℝ) := div_pos hε hcard_pos
        have hex_η : ∀ x ∈ P, ∃ η : ℝ, 0 < η ∧
            ∀ y : ℝ, |y - (succPt x - x)| < η → |φ y - φ (succPt x - x)| < ε / (P.card : ℝ) := by
          intro x _
          have hc := Metric.continuousAt_iff.mp (hφ.continuousAt (x := succPt x - x)) _ hεP
          rcases hc with ⟨η, hη, hηc⟩
          refine ⟨η, hη, fun y hy => ?_⟩
          simpa [Real.dist_eq] using hηc hy
        choose ηf hηf_pos hηf_cont using
          fun (x : {x // x ∈ P}) => hex_η x.1 x.2
        let η_min : ℝ := P.attach.inf' hP_ne.attach (fun x => min (ηf x) (succPt x.1 - x.1))
        have hη_min_pos : 0 < η_min := by
          rw [Finset.lt_inf'_iff]
          intro x _
          exact lt_min (hηf_pos x) (sub_pos.mpr (hsucc_mem x.1).2)
        let M_max : ℝ := P.attach.sup' hP_ne.attach (fun x => succPt x.1 - J.a + 2)
        obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((J.b - J.a + 4) / η_min)
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt M_max
        refine ⟨max N₁ N₂, fun n hn => ?_⟩
        have hn1 : (J.b - J.a + 4) / η_min < (n : ℝ) :=
          lt_of_lt_of_le hN₁ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
        have hn2 : M_max < (n : ℝ) :=
          lt_of_lt_of_le hN₂ (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
        have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
        have h2n_ge : (n : ℝ) ≤ (2 ^ n : ℝ) := by
          exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := n))
        have hmesh_lt : δ n + 2 / (2 ^ n : ℝ) < η_min := by
          have hsum_eq : δ n + 2 / (2 ^ n : ℝ) = (J.b - J.a + 2) / (2 ^ n : ℝ) := by
            dsimp only [δ]; ring
          rw [hsum_eq, div_lt_iff₀ h2n_pos]
          have h1 := (div_lt_iff₀ hη_min_pos).mp hn1
          nlinarith
        have hδ_lt_gap : ∀ x ∈ P, δ n < succPt x - x := by
          intro x hx
          have hle : η_min ≤ min (ηf ⟨x, hx⟩) (succPt x - x) :=
            Finset.inf'_le _ (Finset.mem_attach P ⟨x, hx⟩)
          have : δ n < η_min := by linarith [show (0 : ℝ) < 2 / (2 ^ n : ℝ) from by positivity]
          exact lt_of_lt_of_le this (le_trans hle (min_le_right _ _))
        let rx (x : ℝ) : ℕ := ⌊(x - J.a) / δ n⌋₊
        have hrx_mem : ∀ x ∈ P, rx x ∈ Finset.range (2 ^ n) ∧ x ∈ (cell n (rx x)).toSet := by
          intro x hx
          obtain ⟨_, hax, hxb⟩ := (hP_mem x).mp hx
          have hdiv_nn : 0 ≤ (x - J.a) / δ n := div_nonneg (by linarith) (le_of_lt (hδ_pos n))
          have hdiv_lt : (x - J.a) / δ n < (2 ^ n : ℝ) := by
            dsimp only [δ]
            rw [div_div_eq_mul_div, div_lt_iff₀ (sub_pos.mpr hab_lt)]
            nlinarith
          have hfl_le : (rx x : ℝ) ≤ (x - J.a) / δ n := Nat.floor_le hdiv_nn
          have hfl_gt : (x - J.a) / δ n < (rx x : ℝ) + 1 := Nat.lt_floor_add_one _
          have hr_lt : rx x < 2 ^ n := by
            have : (rx x : ℝ) < (2 ^ n : ℝ) := lt_of_le_of_lt hfl_le hdiv_lt
            exact_mod_cast this
          refine ⟨Finset.mem_range.mpr hr_lt, ?_⟩
          rw [mkIco_toSet]
          refine ⟨?_, ?_⟩
          · have := (le_div_iff₀ (hδ_pos n)).mp hfl_le; linarith
          · have := (div_lt_iff₀ (hδ_pos n)).mp hfl_gt; linarith
        have hcell_sub_P : ∀ r ∈ Finset.range (2 ^ n),
            (S1.pts_finite ω (cell n r)).toFinset ⊆ P := by
          intro r hr z hz
          rw [Set.Finite.mem_toFinset, mkIco_toSet] at hz
          obtain ⟨hzS, hz1, hz2⟩ := hz
          have hr_le : (r : ℝ) + 1 ≤ (2 ^ n : ℝ) := by
            have : r + 1 ≤ 2 ^ n := Finset.mem_range.mp hr
            exact_mod_cast this
          have hhi : J.a + (r : ℝ) * δ n + δ n ≤ J.b := by
            have : ((r : ℝ) + 1) * δ n ≤ (2 ^ n : ℝ) * δ n :=
              mul_le_mul_of_nonneg_right hr_le (le_of_lt (hδ_pos n))
            have h2nδ : (2 ^ n : ℝ) * δ n = J.b - J.a := by dsimp only [δ]; field_simp
            linarith
          have hlo : J.a ≤ J.a + (r : ℝ) * δ n := by
            have : 0 ≤ (r : ℝ) * δ n := mul_nonneg (Nat.cast_nonneg r) (le_of_lt (hδ_pos n))
            linarith
          exact (hP_mem z).mpr
            ⟨hzS, lt_of_le_of_ne (le_trans hlo hz1) (fun h => ha (h ▸ hzS)),
             lt_of_lt_of_le hz2 hhi⟩
        have hcell_at_most_one : ∀ r ∈ Finset.range (2 ^ n), S1.count ω (cell n r) ≤ 1 := by
          intro r hr
          by_contra hgt1
          push_neg at hgt1
          unfold ConcreteSine1.count at hgt1
          obtain ⟨z₁, hz₁, z₂, hz₂, hne12⟩ := Finset.one_lt_card.mp hgt1
          have hz₁P := hcell_sub_P r hr hz₁
          have hz₂P := hcell_sub_P r hr hz₂
          rw [Set.Finite.mem_toFinset, mkIco_toSet] at hz₁ hz₂
          rcases lt_or_gt_of_ne hne12 with hlt | hgt
          · have hge : succPt z₁ ≤ z₂ := hsucc_min z₁ z₂ ⟨hz₂.1, hlt⟩
            have hgap := hδ_lt_gap z₁ hz₁P
            linarith [hz₁.2.1, hz₂.2.2]
          · have hge : succPt z₂ ≤ z₁ := hsucc_min z₂ z₁ ⟨hz₁.1, hgt⟩
            have hgap := hδ_lt_gap z₂ hz₂P
            linarith [hz₂.2.1, hz₁.2.2]
        have hrx_inj : ∀ x₁ ∈ P, ∀ x₂ ∈ P, rx x₁ = rx x₂ → x₁ = x₂ := by
          intro x₁ hx₁ x₂ hx₂ heq
          have hm1 : x₁ ∈ (S1.pts_finite ω (cell n (rx x₁))).toFinset := by
            rw [Set.Finite.mem_toFinset]
            exact ⟨((hP_mem x₁).mp hx₁).1, (hrx_mem x₁ hx₁).2⟩
          have hm2 : x₂ ∈ (S1.pts_finite ω (cell n (rx x₁))).toFinset := by
            rw [Set.Finite.mem_toFinset, heq]
            exact ⟨((hP_mem x₂).mp hx₂).1, (hrx_mem x₂ hx₂).2⟩
          have hle1 : (S1.pts_finite ω (cell n (rx x₁))).toFinset.card ≤ 1 :=
            hcell_at_most_one (rx x₁) (hrx_mem x₁ hx₁).1
          exact Finset.card_le_one.mp hle1 x₁ hm1 x₂ hm2
        have hrx_cnt1 : ∀ x ∈ P, S1.count ω (cell n (rx x)) = 1 := by
          intro x hx
          have hle := hcell_at_most_one (rx x) (hrx_mem x hx).1
          have hm : x ∈ (S1.pts_finite ω (cell n (rx x))).toFinset := by
            rw [Set.Finite.mem_toFinset]
            exact ⟨((hP_mem x).mp hx).1, (hrx_mem x hx).2⟩
          have hge : 1 ≤ S1.count ω (cell n (rx x)) :=
            Finset.card_pos.mpr ⟨x, hm⟩
          omega
        have hF_eq_P : F n ω = ∑ x ∈ P,
            φ (rightApproxAt S1 (J.a + (rx x : ℝ) * δ n + δ n) n ω) := by
          dsimp only [F]
          rw [← Finset.sum_filter]
          symm
          refine Finset.sum_bij (fun x _ => rx x) ?_ ?_ ?_ ?_
          · intro x hx
            exact Finset.mem_filter.mpr ⟨(hrx_mem x hx).1, hrx_cnt1 x hx⟩
          · intro x₁ hx₁ x₂ hx₂ heq
            exact hrx_inj x₁ hx₁ x₂ hx₂ heq
          · intro r hr
            obtain ⟨hr_range, hcnt1⟩ := Finset.mem_filter.mp hr
            have hpos : 0 < (S1.pts_finite ω (cell n r)).toFinset.card := by
              change 0 < S1.count ω (cell n r); omega
            obtain ⟨x, hx_cell⟩ := Finset.card_pos.mp hpos
            have hxP := hcell_sub_P r hr_range hx_cell
            refine ⟨x, hxP, ?_⟩
            rw [Set.Finite.mem_toFinset, mkIco_toSet] at hx_cell
            have h1 : (r : ℝ) ≤ (x - J.a) / δ n :=
              (le_div_iff₀ (hδ_pos n)).mpr (by linarith [hx_cell.2.1])
            have h2 : (x - J.a) / δ n < (r : ℝ) + 1 :=
              (div_lt_iff₀ (hδ_pos n)).mpr (by linarith [hx_cell.2.2])
            exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg r) h1)).mpr ⟨h1, h2⟩
          · intro x _; rfl
        have hW_eq_P : S1.windowGapSum J φ ω = ∑ x ∈ P, φ (succPt x - x) := by
          unfold ConcreteSine1.windowGapSum
          change ∑ x ∈ P, _ = _
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [hgap_eq x hx]
        rw [Real.dist_eq, hF_eq_P, hW_eq_P, ← Finset.sum_sub_distrib]
        calc
          |∑ x ∈ P, (φ (rightApproxAt S1 (J.a + (rx x : ℝ) * δ n + δ n) n ω) - φ (succPt x - x))|
            ≤ ∑ x ∈ P, |φ (rightApproxAt S1 (J.a + (rx x : ℝ) * δ n + δ n) n ω) - φ (succPt x - x)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ < ∑ _x ∈ P, (ε / (P.card : ℝ)) := by
              refine Finset.sum_lt_sum_of_nonempty hP_ne fun x hx => ?_
              let u := J.a + (rx x : ℝ) * δ n + δ n
              have hx_cell := (hrx_mem x hx).2
              rw [mkIco_toSet] at hx_cell
              have hxu : x < u := hx_cell.2
              have hux_le : u - x ≤ δ n := by
                dsimp only [u]; linarith [hx_cell.1]
              have hur₀ : u < succPt x := by
                have := hδ_lt_gap x hx
                linarith
              have hmin_u : ∀ z ∈ S1.pts ω ∩ Set.Ioi u, succPt x ≤ z := by
                intro z hz
                exact hsucc_min x z ⟨hz.1, lt_trans hxu hz.2⟩
              have hn_big : succPt x - u + 1 < (n : ℝ) := by
                have hleM : succPt x - J.a + 2 ≤ M_max :=
                  Finset.le_sup' (fun y : {y // y ∈ P} => succPt y.1 - J.a + 2)
                    (Finset.mem_attach P ⟨x, hx⟩)
                have hax : J.a < x := ((hP_mem x).mp hx).2.1
                linarith
              have happ := rightApproxAt_bound S1 ω u (succPt x) n
                (hsucc_mem x).1 hur₀ hmin_u hn_big
              have herr : |rightApproxAt S1 u n ω - (succPt x - x)| < ηf ⟨x, hx⟩ := by
                have htri : |rightApproxAt S1 u n ω - (succPt x - x)| ≤
                    |rightApproxAt S1 u n ω - (succPt x - u)| + (u - x) := by
                  have hrew : rightApproxAt S1 u n ω - (succPt x - x) =
                      (rightApproxAt S1 u n ω - (succPt x - u)) + (x - u) := by ring
                  rw [hrew]
                  have habs_xu : |x - u| = u - x := by
                    rw [abs_of_neg (sub_neg.mpr hxu)]; ring
                  have htri0 := abs_add_le (rightApproxAt S1 u n ω - (succPt x - u)) (x - u)
                  rw [habs_xu] at htri0
                  exact htri0
                have hη_le : η_min ≤ ηf ⟨x, hx⟩ :=
                  le_trans (Finset.inf'_le _ (Finset.mem_attach P ⟨x, hx⟩)) (min_le_left _ _)
                linarith
              exact hηf_cont ⟨x, hx⟩ _ herr
          _ = ε := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hcard_pos)]
    exact aemeasurable_of_tendsto_metrizable_ae Filter.atTop
      (fun n => (hF_meas n).aemeasurable) hae_conv

private lemma aemeasurable_windowGapSum (S1 : ConcreteSine1)
    (J : BoundedInterval) (φ : ℝ → ℝ) (hφ : IsBoundedCont φ) :
    AEMeasurable (S1.windowGapSum J φ) S1.prob :=
  aemeasurable_windowGapSum_of_continuous S1 J φ hφ.1

theorem ConcreteSine1.integrable_windowGapSum (S1 : ConcreteSine1)
    (J : BoundedInterval) (φ : ℝ → ℝ) (hφ : IsBoundedCont φ) :
    Integrable (S1.windowGapSum J φ) S1.prob := by
  rcases hφ.2 with ⟨B₀, hB₀⟩
  let B : ℝ := max 0 B₀
  have hB0 : 0 ≤ B := le_max_left 0 B₀
  have hB : ∀ x, |φ x| ≤ B := fun x => (hB₀ x).trans (le_max_right 0 B₀)
  have hint_dom : Integrable (fun ω => B * (S1.count ω J : ℝ)) S1.prob :=
    (integrable_count_real S1 J).const_mul B
  refine Integrable.mono' hint_dom (aemeasurable_windowGapSum S1 J φ hφ).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  exact windowGapSum_abs_le S1 J φ B hB0 hB ω

private lemma successorGap_shift (S1 : ConcreteSine1) (t : ℝ) (ω : S1.Ω) (x : ℝ) :
    S1.successorGap (S1.shift t ω) (x - t) = S1.successorGap ω x := by
  unfold ConcreteSine1.successorGap
  have himg : S1.pts (S1.shift t ω) ∩ Set.Ioi (x - t) =
      (fun z : ℝ => z - t) '' (S1.pts ω ∩ Set.Ioi x) := by
    rw [S1.shift_pts t ω]
    ext y
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hzt⟩
      exact ⟨z, ⟨hz, by linarith⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hxz⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, by linarith⟩
  have hne : (S1.pts (S1.shift t ω) ∩ Set.Ioi (x - t)).Nonempty ↔
      (S1.pts ω ∩ Set.Ioi x).Nonempty := by
    rw [himg]
    exact Set.image_nonempty
  by_cases h : (S1.pts ω ∩ Set.Ioi x).Nonempty
  · have h' : (S1.pts (S1.shift t ω) ∩ Set.Ioi (x - t)).Nonempty := hne.mpr h
    simp only [h, h', ↓reduceDIte, Option.some.injEq]
    rw [himg]
    have hbdd : BddBelow (S1.pts ω ∩ Set.Ioi x) := ⟨x, fun z hz => le_of_lt hz.2⟩
    rw [sInf_image_sub_const hbdd h t]
    ring
  · have h' : ¬(S1.pts (S1.shift t ω) ∩ Set.Ioi (x - t)).Nonempty := fun hc => h (hne.mp hc)
    simp only [h, h', ↓reduceDIte]

private lemma windowGapSum_mkIco_shift (S1 : ConcreteSine1) (t h : ℝ) (hh : 0 ≤ h)
    (φ : ℝ → ℝ) (ω : S1.Ω) :
    S1.windowGapSum (BoundedInterval.mkIco t (t + h) (by linarith)) φ ω =
      S1.windowGapSum (BoundedInterval.mkIco 0 h hh) φ (S1.shift t ω) := by
  unfold ConcreteSine1.windowGapSum
  symm
  refine Finset.sum_bij (fun y _ => y + t) ?_ ?_ ?_ ?_
  · intro y hy
    rw [Set.Finite.mem_toFinset] at hy ⊢
    rw [mkIco_toSet] at hy ⊢
    rw [S1.shift_pts t ω] at hy
    rcases hy with ⟨⟨z, hz, rfl⟩, h0, hh'⟩
    exact ⟨by simpa using hz, by linarith, by linarith⟩
  · intro y₁ _ y₂ _ h12
    linarith
  · intro x hx
    rw [Set.Finite.mem_toFinset, mkIco_toSet] at hx
    refine ⟨x - t, ?_, by ring⟩
    rw [Set.Finite.mem_toFinset, mkIco_toSet, S1.shift_pts t ω]
    exact ⟨⟨x, hx.1, rfl⟩, by linarith [hx.2.1], by linarith [hx.2.2]⟩
  · intro y _
    have hkey := successorGap_shift S1 t ω (y + t)
    have hyt : y + t - t = y := by ring
    rw [hyt] at hkey
    rw [hkey]

private lemma windowGapSum_mkIco_add (S1 : ConcreteSine1) (a b c : ℝ)
    (hab : a ≤ b) (hbc : b ≤ c) (φ : ℝ → ℝ) (ω : S1.Ω) :
    S1.windowGapSum (BoundedInterval.mkIco a c (le_trans hab hbc)) φ ω =
      S1.windowGapSum (BoundedInterval.mkIco a b hab) φ ω +
        S1.windowGapSum (BoundedInterval.mkIco b c hbc) φ ω := by
  unfold ConcreteSine1.windowGapSum
  have hunion : (S1.pts_finite ω (BoundedInterval.mkIco a c (le_trans hab hbc))).toFinset =
      (S1.pts_finite ω (BoundedInterval.mkIco a b hab)).toFinset ∪
        (S1.pts_finite ω (BoundedInterval.mkIco b c hbc)).toFinset := by
    ext x
    simp only [Set.Finite.mem_toFinset, Finset.mem_union, mkIco_toSet, Set.mem_inter_iff,
      Set.mem_Ico]
    constructor
    · rintro ⟨hx, hax, hxc⟩
      by_cases hxb : x < b
      · exact Or.inl ⟨hx, hax, hxb⟩
      · exact Or.inr ⟨hx, le_of_not_gt hxb, hxc⟩
    · rintro (⟨hx, hax, hxb⟩ | ⟨hx, hbx, hxc⟩)
      · exact ⟨hx, hax, lt_of_lt_of_le hxb hbc⟩
      · exact ⟨hx, le_trans hab hbx, hxc⟩
  have hdisj : Disjoint
      (S1.pts_finite ω (BoundedInterval.mkIco a b hab)).toFinset
      (S1.pts_finite ω (BoundedInterval.mkIco b c hbc)).toFinset := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Set.Finite.mem_toFinset, mkIco_toSet] at hx1 hx2
    linarith [hx1.2.2, hx2.2.1]
  rw [hunion, Finset.sum_union hdisj]

private lemma integral_comp_shift (S1 : ConcreteSine1) (t : ℝ)
    {g : S1.Ω → ℝ} (hg : AEMeasurable g S1.prob) :
    (∫ ω, g (S1.shift t ω) ∂S1.prob) = ∫ ω, g ω ∂S1.prob := by
  have hmp := S1.shift_measurePreserving t
  have hsm : AEStronglyMeasurable g (S1.prob.map (S1.shift t)) := by
    rw [hmp.map_eq]
    exact hg.aestronglyMeasurable
  have h1 := integral_map hmp.measurable.aemeasurable hsm
  rw [hmp.map_eq] at h1
  exact h1.symm

private lemma lintegral_comp_shift (S1 : ConcreteSine1) (t : ℝ)
    {g : S1.Ω → ℝ≥0∞} (hg : AEMeasurable g S1.prob) :
    (∫⁻ ω, g (S1.shift t ω) ∂S1.prob) = ∫⁻ ω, g ω ∂S1.prob := by
  have hmp := S1.shift_measurePreserving t
  have hg' : AEMeasurable g (S1.prob.map (S1.shift t)) := by
    rw [hmp.map_eq]; exact hg
  have h1 := lintegral_map' hg' hmp.measurable.aemeasurable
  rw [hmp.map_eq] at h1
  exact h1.symm

private lemma expected_windowGapSum_mkIco_shift (S1 : ConcreteSine1)
    (t h : ℝ) (hh : 0 ≤ h) (φ : ℝ → ℝ) (hφ : IsBoundedCont φ) :
    (∫ ω, S1.windowGapSum (BoundedInterval.mkIco t (t + h) (by linarith)) φ ω ∂S1.prob) =
      ∫ ω, S1.windowGapSum (BoundedInterval.mkIco 0 h hh) φ ω ∂S1.prob := by
  have hpt : ∀ ω, S1.windowGapSum (BoundedInterval.mkIco t (t + h) (by linarith)) φ ω =
      S1.windowGapSum (BoundedInterval.mkIco 0 h hh) φ (S1.shift t ω) :=
    windowGapSum_mkIco_shift S1 t h hh φ
  simp_rw [hpt]
  exact integral_comp_shift S1 t (aemeasurable_windowGapSum S1 (BoundedInterval.mkIco 0 h hh) φ hφ)

private lemma expected_windowGapSum_mkIco_add (S1 : ConcreteSine1)
    (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (φ : ℝ → ℝ) (hφ : IsBoundedCont φ) :
    (∫ ω, S1.windowGapSum (BoundedInterval.mkIco a c (le_trans hab hbc)) φ ω ∂S1.prob) =
      (∫ ω, S1.windowGapSum (BoundedInterval.mkIco a b hab) φ ω ∂S1.prob) +
        (∫ ω, S1.windowGapSum (BoundedInterval.mkIco b c hbc) φ ω ∂S1.prob) := by
  have hpt : ∀ ω, S1.windowGapSum (BoundedInterval.mkIco a c (le_trans hab hbc)) φ ω =
      S1.windowGapSum (BoundedInterval.mkIco a b hab) φ ω +
        S1.windowGapSum (BoundedInterval.mkIco b c hbc) φ ω :=
    windowGapSum_mkIco_add S1 a b c hab hbc φ
  simp_rw [hpt]
  exact integral_add
    (S1.integrable_windowGapSum (BoundedInterval.mkIco a b hab) φ hφ)
    (S1.integrable_windowGapSum (BoundedInterval.mkIco b c hbc) φ hφ)

private lemma mkIco_congr_right (a b₁ b₂ : ℝ) (h₁ : a ≤ b₁) (h₂ : a ≤ b₂) (hb : b₁ = b₂) :
    BoundedInterval.mkIco a b₁ h₁ = BoundedInterval.mkIco a b₂ h₂ := by
  subst hb; rfl

private lemma expected_windowGapSum_mkIco_nat_mul (S1 : ConcreteSine1)
    (δ : ℝ) (hδ : 0 ≤ δ) (φ : ℝ → ℝ) (hφ : IsBoundedCont φ) :
    ∀ p : ℕ,
      (∫ ω, S1.windowGapSum (BoundedInterval.mkIco 0 ((p : ℝ) * δ) (by positivity)) φ ω ∂S1.prob) =
        (p : ℝ) * ∫ ω, S1.windowGapSum (BoundedInterval.mkIco 0 δ hδ) φ ω ∂S1.prob
  | 0 => by
      have hempty : ∀ ω, S1.windowGapSum
          (BoundedInterval.mkIco 0 (((0 : ℕ) : ℝ) * δ) (by positivity)) φ ω = 0 := by
        intro ω
        unfold ConcreteSine1.windowGapSum
        have h0 : (S1.pts_finite ω
            (BoundedInterval.mkIco 0 (((0 : ℕ) : ℝ) * δ) (by positivity))).toFinset = ∅ := by
          ext x
          simp [mkIco_toSet]
        rw [h0]
        simp
      simp_rw [hempty]
      simp
  | p + 1 => by
      have hsplit : ((p + 1 : ℕ) : ℝ) * δ = (p : ℝ) * δ + δ := by push_cast; ring
      have hcongr := mkIco_congr_right 0 (((p + 1 : ℕ) : ℝ) * δ) ((p : ℝ) * δ + δ)
        (by positivity) (by positivity) hsplit
      rw [hcongr]
      rw [expected_windowGapSum_mkIco_add S1 0 ((p : ℝ) * δ) ((p : ℝ) * δ + δ)
        (by positivity) (by linarith) φ hφ]
      rw [expected_windowGapSum_mkIco_nat_mul S1 δ hδ φ hφ p]
      rw [expected_windowGapSum_mkIco_shift S1 ((p : ℝ) * δ) δ hδ φ hφ]
      push_cast
      ring

private lemma expected_windowGapSum_mkIco_zero_eq (S1 : ConcreteSine1)
    (h : ℝ) (hh : 0 ≤ h) (φ : ℝ → ℝ) (hφ : IsBoundedCont φ) :
    (∫ ω, S1.windowGapSum (BoundedInterval.mkIco 0 h hh) φ ω ∂S1.prob) =
      h * S1.nuIntegral φ := by
  rcases hφ.2 with ⟨B₀, hB₀⟩
  let B : ℝ := max 0 B₀
  have hB0 : 0 ≤ B := le_max_left 0 B₀
  have hB : ∀ x, |φ x| ≤ B := fun x => (hB₀ x).trans (le_max_right 0 B₀)
  have hnu : (∫ ω, S1.windowGapSum (BoundedInterval.mkIco 0 1 (by norm_num)) φ ω ∂S1.prob) =
      S1.nuIntegral φ := rfl
  have hrat : ∀ (q : ℕ), 1 ≤ q → ∀ (p : ℕ),
      (∫ ω, S1.windowGapSum (BoundedInterval.mkIco 0 ((p : ℝ) / (q : ℝ)) (by positivity)) φ ω ∂S1.prob) =
        ((p : ℝ) / (q : ℝ)) * S1.nuIntegral φ := by
    intro q hq p
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq)
    have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hqpos
    have h1q :
        (q : ℝ) * (∫ ω, S1.windowGapSum (BoundedInterval.mkIco 0 (1 / (q : ℝ)) (by positivity)) φ ω ∂S1.prob) =
          S1.nuIntegral φ := by
      have hmul := expected_windowGapSum_mkIco_nat_mul S1 (1 / (q : ℝ)) (by positivity) φ hφ q
      have hq1 : (q : ℝ) * (1 / (q : ℝ)) = 1 := by field_simp
      have hcongr := mkIco_congr_right 0 ((q : ℝ) * (1 / (q : ℝ))) 1
        (by positivity) (by norm_num) hq1
      rw [hcongr, hnu] at hmul
      exact hmul.symm
    have hp := expected_windowGapSum_mkIco_nat_mul S1 (1 / (q : ℝ)) (by positivity) φ hφ p
    have hp1 : (p : ℝ) * (1 / (q : ℝ)) = (p : ℝ) / (q : ℝ) := by ring
    have hcongr := mkIco_congr_right 0 ((p : ℝ) * (1 / (q : ℝ))) ((p : ℝ) / (q : ℝ))
      (by positivity) (by positivity) hp1
    rw [hcongr] at hp
    rw [hp]
    have hunit : (∫ ω, S1.windowGapSum (BoundedInterval.mkIco 0 (1 / (q : ℝ)) (by positivity)) φ ω ∂S1.prob) =
        S1.nuIntegral φ / (q : ℝ) := by
      apply eq_div_of_mul_eq hq0
      linarith
    rw [hunit]
    ring
  have hbound_n : ∀ n : ℕ, 1 ≤ n →
      |(∫ ω, S1.windowGapSum (BoundedInterval.mkIco 0 h hh) φ ω ∂S1.prob) - h * S1.nuIntegral φ| ≤
        (B + |S1.nuIntegral φ|) / (n : ℝ) := by
    intro n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    let p : ℕ := ⌊(n : ℝ) * h⌋₊
    have hp_le : (p : ℝ) ≤ (n : ℝ) * h := Nat.floor_le (by positivity)
    have hlt_p1 : (n : ℝ) * h < (p : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpn_le : (p : ℝ) / (n : ℝ) ≤ h := (div_le_iff₀ hnpos).mpr (by linarith)
    have hh_sub : h - (p : ℝ) / (n : ℝ) ≤ 1 / (n : ℝ) := by
      rw [le_div_iff₀ hnpos]
      have : (h - (p : ℝ) / (n : ℝ)) * (n : ℝ) = (n : ℝ) * h - (p : ℝ) := by
        field_simp
      linarith
    have hsplit := expected_windowGapSum_mkIco_add S1 0 ((p : ℝ) / (n : ℝ)) h
      (by positivity) hpn_le φ hφ
    rw [hrat n hn p] at hsplit
    have hdiff1 :
        |(∫ ω, S1.windowGapSum (BoundedInterval.mkIco 0 h hh) φ ω ∂S1.prob) -
          ((p : ℝ) / (n : ℝ)) * S1.nuIntegral φ| ≤ B / (n : ℝ) := by
      have heq : (∫ ω, S1.windowGapSum (BoundedInterval.mkIco 0 h hh) φ ω ∂S1.prob) -
          ((p : ℝ) / (n : ℝ)) * S1.nuIntegral φ =
          ∫ ω, S1.windowGapSum (BoundedInterval.mkIco ((p : ℝ) / (n : ℝ)) h hpn_le) φ ω ∂S1.prob := by
        linarith
      rw [heq]
      let Jrem := BoundedInterval.mkIco ((p : ℝ) / (n : ℝ)) h hpn_le
      calc
        |∫ ω, S1.windowGapSum Jrem φ ω ∂S1.prob|
          ≤ ∫ ω, |S1.windowGapSum Jrem φ ω| ∂S1.prob := abs_integral_le_integral_abs
        _ ≤ ∫ ω, B * (S1.count ω Jrem : ℝ) ∂S1.prob := by
            refine integral_mono
              (S1.integrable_windowGapSum Jrem φ hφ).abs
              ((integrable_count_real S1 Jrem).const_mul B) ?_
            intro ω
            exact windowGapSum_abs_le S1 Jrem φ B hB0 hB ω
        _ = B * ∫ ω, (S1.count ω Jrem : ℝ) ∂S1.prob := integral_const_mul B _
        _ = B * (h - (p : ℝ) / (n : ℝ)) := by
            unfold ConcreteSine1.count
            rw [S1.unit_intensity Jrem]
            simp [Jrem, BoundedInterval.mkIco, BoundedInterval.length]
        _ ≤ B * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hh_sub hB0
        _ = B / (n : ℝ) := by ring
    have hdiff2 :
        |((p : ℝ) / (n : ℝ)) * S1.nuIntegral φ - h * S1.nuIntegral φ| ≤
          |S1.nuIntegral φ| / (n : ℝ) := by
      have hsub_eq : ((p : ℝ) / (n : ℝ)) * S1.nuIntegral φ - h * S1.nuIntegral φ =
          -(((h - (p : ℝ) / (n : ℝ)) * S1.nuIntegral φ)) := by ring
      rw [hsub_eq, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr hpn_le)]
      calc
        (h - (p : ℝ) / (n : ℝ)) * |S1.nuIntegral φ|
          ≤ (1 / (n : ℝ)) * |S1.nuIntegral φ| :=
            mul_le_mul_of_nonneg_right hh_sub (abs_nonneg _)
        _ = |S1.nuIntegral φ| / (n : ℝ) := by ring
    calc
      |(∫ ω, S1.windowGapSum (BoundedInterval.mkIco 0 h hh) φ ω ∂S1.prob) - h * S1.nuIntegral φ|
        ≤ |(∫ ω, S1.windowGapSum (BoundedInterval.mkIco 0 h hh) φ ω ∂S1.prob) -
            ((p : ℝ) / (n : ℝ)) * S1.nuIntegral φ| +
          |((p : ℝ) / (n : ℝ)) * S1.nuIntegral φ - h * S1.nuIntegral φ| :=
          abs_sub_le _ _ _
      _ ≤ B / (n : ℝ) + |S1.nuIntegral φ| / (n : ℝ) := add_le_add hdiff1 hdiff2
      _ = (B + |S1.nuIntegral φ|) / (n : ℝ) := by ring
  by_contra hne
  have hpos : 0 < |(∫ ω, S1.windowGapSum (BoundedInterval.mkIco 0 h hh) φ ω ∂S1.prob) -
      h * S1.nuIntegral φ| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N, hN⟩ := exists_nat_gt ((B + |S1.nuIntegral φ|) /
    |(∫ ω, S1.windowGapSum (BoundedInterval.mkIco 0 h hh) φ ω ∂S1.prob) - h * S1.nuIntegral φ|)
  let n : ℕ := max 1 N
  have hn1 : 1 ≤ n := le_max_left 1 N
  have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right 1 N
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hgt : (B + |S1.nuIntegral φ|) /
      |(∫ ω, S1.windowGapSum (BoundedInterval.mkIco 0 h hh) φ ω ∂S1.prob) - h * S1.nuIntegral φ| < (n : ℝ) :=
    lt_of_lt_of_le hN hnN
  have hlt : (B + |S1.nuIntegral φ|) / (n : ℝ) <
      |(∫ ω, S1.windowGapSum (BoundedInterval.mkIco 0 h hh) φ ω ∂S1.prob) - h * S1.nuIntegral φ| := by
    rw [div_lt_iff₀ hnpos]
    have hgt' := (div_lt_iff₀ hpos).mp hgt
    linarith
  exact not_le_of_gt hlt (hbound_n n hn1)

/-- Stationarity of expected window gap sums in `𝒮_1`:
`𝔼[∑_{x ∈ 𝒮_1 ∩ J} φ(g(x, 𝒮_1))] = |J| * ∫ φ(s) ν(ds)` for every bounded interval `J` and
bounded continuous `φ`. -/
theorem ConcreteSine1.expected_windowGapSum_eq (S1 : ConcreteSine1)
    (J : BoundedInterval) (φ : ℝ → ℝ) (hφ : IsBoundedCont φ) :
    (∫ ω, S1.windowGapSum J φ ω ∂S1.prob) = J.length * S1.nuIntegral φ := by
  have hae : S1.windowGapSum J φ =ᵐ[S1.prob]
      S1.windowGapSum (BoundedInterval.mkIco J.a J.b J.hab) φ := by
    filter_upwards [ae_notMem_pts_S1 S1 J.a, ae_notMem_pts_S1 S1 J.b] with ω ha hb
    refine windowGapSum_congr_pts_inter S1 J (BoundedInterval.mkIco J.a J.b J.hab) φ ω ?_
    rw [mkIco_toSet]
    exact pts_inter_toSet_eq_inter_Ico_of_notMem S1 J ω ha hb
  rw [integral_congr_ae hae]
  have hlen : 0 ≤ J.length := sub_nonneg.mpr J.hab
  have hab_eq : J.b = J.a + J.length := by
    unfold BoundedInterval.length; ring
  have hcongr := mkIco_congr_right J.a J.b (J.a + J.length) J.hab (by linarith) hab_eq
  rw [hcongr]
  rw [expected_windowGapSum_mkIco_shift S1 J.a J.length hlen φ hφ]
  exact expected_windowGapSum_mkIco_zero_eq S1 J.length hlen φ hφ

/-! ### 3. Palm Length-Biasing Identity for `straddlingGap` -/

private noncomputable def palmWindowSum (S1 : ConcreteSine1) (ψ : ℝ → ℝ) (ω : S1.Ω) : ℝ :=
  ∑ y ∈ (S1.pts_finite ω (BoundedInterval.mkIco 0 1 (by norm_num))).toFinset,
    match S1.successorGap ω y with
    | some g => g * ψ g
    | none => 0

private lemma aemeasurable_palmWindowSum (S1 : ConcreteSine1) (ψ : ℝ → ℝ)
    (hψ : Continuous ψ) :
    AEMeasurable (palmWindowSum S1 ψ) S1.prob := by
  have heq : palmWindowSum S1 ψ =
      S1.windowGapSum (BoundedInterval.mkIco 0 1 (by norm_num)) (fun g => g * ψ g) := rfl
  rw [heq]
  exact aemeasurable_windowGapSum_of_continuous S1 _ _ (continuous_id.mul hψ)

private lemma aemeasurable_gapAt_joint (S1 : ConcreteSine1) (missingVal : ℝ) :
    AEMeasurable (fun p : ℝ × S1.Ω => S1.gapAt p.1 missingVal p.2)
      ((volume.restrict (Set.Ico (0 : ℝ) 1)).prod S1.prob) := by
  let μt : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  let H (n : ℕ) (p : ℝ × S1.Ω) : ℝ :=
    ∑ k ∈ Finset.range (2 ^ n),
      if p.1 ∈ Set.Ico ((k : ℝ) / (2 ^ n : ℝ)) (((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) then
        S1.gapAt (((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) missingVal p.2
      else 0
  have hH_aem : ∀ n : ℕ, AEMeasurable (H n) (μt.prod S1.prob) := by
    intro n
    dsimp only [H]
    refine (Finset.range (2 ^ n)).aemeasurable_fun_sum fun k _ => ?_
    have hset : MeasurableSet {p : ℝ × S1.Ω |
        p.1 ∈ Set.Ico ((k : ℝ) / (2 ^ n : ℝ)) (((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ))} :=
      measurable_fst measurableSet_Ico
    have hg : AEMeasurable
        (fun p : ℝ × S1.Ω => S1.gapAt (((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) missingVal p.2)
        (μt.prod S1.prob) :=
      (S1.aemeasurable_gapAt (((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) missingVal).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    have hite_eq :
        (fun p : ℝ × S1.Ω =>
          if p.1 ∈ Set.Ico ((k : ℝ) / (2 ^ n : ℝ)) (((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) then
            S1.gapAt (((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) missingVal p.2
          else 0) =
        {p : ℝ × S1.Ω |
          p.1 ∈ Set.Ico ((k : ℝ) / (2 ^ n : ℝ)) (((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ))}.indicator
          (fun p => S1.gapAt (((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) missingVal p.2) := by
      ext p; simp [Set.indicator]
    rw [hite_eq]
    exact hg.indicator hset
  have hae : ∀ᵐ p ∂(μt.prod S1.prob),
      Filter.Tendsto (fun n => H n p) Filter.atTop (nhds (S1.gapAt p.1 missingVal p.2)) := by
    have hae_ω : ∀ᵐ ω ∂S1.prob,
        ∀ t ∈ Set.Ico (0 : ℝ) 1,
          Filter.Tendsto (fun n => H n (t, ω)) Filter.atTop (nhds (S1.gapAt t missingVal ω)) := by
      filter_upwards [S1.ae_biinfinite] with ω hbi t ht
      have hLne : (S1.pts ω ∩ Set.Iic t).Nonempty := by
        rcases (hbi (-t)).2 with ⟨z, hzS, hzt⟩
        have hzt' : z ≤ -(-t) := hzt
        exact ⟨z, hzS, show z ≤ t by linarith⟩
      have hRne : (S1.pts ω ∩ Set.Ioi t).Nonempty := (hbi t).1
      let l₀ := sSup (S1.pts ω ∩ Set.Iic t)
      let r₀ := sInf (S1.pts ω ∩ Set.Ioi t)
      have hl₀_mem := csSup_mem_pts_inter_Iic S1 ω t hLne
      have hr₀_mem := csInf_mem_pts_inter_Ioi S1 ω t hRne
      have hgap_t : S1.gapAt t missingVal ω = r₀ - l₀ := by
        unfold ConcreteSine1.gapAt
        rw [dif_pos ⟨hLne, hRne⟩]
      have htr₀ : t < r₀ := hr₀_mem.2
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (r₀ - t))
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      have h2n_gt : 1 / (r₀ - t) < (2 ^ n : ℝ) := by
        have hn_lt : (n : ℝ) < (2 ^ n : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := n)
        have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hstep : 1 / (2 ^ n : ℝ) < r₀ - t := by
        rw [div_lt_iff₀ h2n_pos]
        have := (div_lt_iff₀ (sub_pos.mpr htr₀)).mp h2n_gt
        linarith
      let k₀ : ℕ := ⌊t * (2 ^ n : ℝ)⌋₊
      have hk₀_le : (k₀ : ℝ) ≤ t * (2 ^ n : ℝ) :=
        Nat.floor_le (mul_nonneg ht.1 h2n_pos.le)
      have hk₀_gt : t * (2 ^ n : ℝ) < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hk₀_range : k₀ ∈ Finset.range (2 ^ n) := by
        refine Finset.mem_range.mpr ?_
        have : (k₀ : ℝ) < (2 ^ n : ℝ) := by nlinarith [ht.2]
        exact_mod_cast this
      have ht_in : t ∈ Set.Ico ((k₀ : ℝ) / (2 ^ n : ℝ)) (((k₀ + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) := by
        refine ⟨(div_le_iff₀ h2n_pos).mpr hk₀_le, (lt_div_iff₀ h2n_pos).mpr ?_⟩
        push_cast; exact hk₀_gt
      have hH_eq : H n (t, ω) =
          S1.gapAt (((k₀ + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) missingVal ω := by
        dsimp only [H]
        rw [Finset.sum_eq_single k₀]
        · exact if_pos ht_in
        · intro k _ hkne
          refine if_neg ?_
          rintro ⟨hk1, hk2⟩
          have h1 : (k : ℝ) ≤ t * (2 ^ n : ℝ) := (div_le_iff₀ h2n_pos).mp hk1
          have h2 : t * (2 ^ n : ℝ) < (k : ℝ) + 1 := by
            have := (lt_div_iff₀ h2n_pos).mp hk2
            push_cast at this; exact this
          have hkeq : k = k₀ :=
            ((Nat.floor_eq_iff (mul_nonneg ht.1 h2n_pos.le)).mpr ⟨h1, h2⟩).symm
          exact hkne hkeq
        · intro habs; exact absurd hk₀_range habs
      rw [hH_eq, hgap_t]
      let q := ((k₀ + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)
      have htq : t < q := ht_in.2
      have hqr₀ : q < r₀ := by
        have hq_sub : q - t ≤ 1 / (2 ^ n : ℝ) := by
          dsimp only [q]
          have hrew : ((k₀ + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) - t =
              (((k₀ : ℝ) + 1 - t * (2 ^ n : ℝ)) / (2 ^ n : ℝ)) := by
            push_cast; field_simp
          rw [hrew, div_le_div_iff_of_pos_right h2n_pos]
          linarith
        linarith
      have hLq : S1.pts ω ∩ Set.Iic q = S1.pts ω ∩ Set.Iic t := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_Iic]
        constructor
        · rintro ⟨hzS, hzq⟩
          refine ⟨hzS, ?_⟩
          by_contra hgt
          push_neg at hgt
          have hge : r₀ ≤ z := csInf_le ⟨t, fun w hw => le_of_lt hw.2⟩ ⟨hzS, hgt⟩
          linarith
        · rintro ⟨hzS, hzt⟩
          exact ⟨hzS, le_trans hzt (le_of_lt htq)⟩
      have hRq : S1.pts ω ∩ Set.Ioi q = S1.pts ω ∩ Set.Ioi t := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_Ioi]
        constructor
        · rintro ⟨hzS, hqz⟩
          exact ⟨hzS, lt_trans htq hqz⟩
        · rintro ⟨hzS, htz⟩
          refine ⟨hzS, ?_⟩
          have hge : r₀ ≤ z := csInf_le ⟨t, fun w hw => le_of_lt hw.2⟩ ⟨hzS, htz⟩
          linarith
      unfold ConcreteSine1.gapAt
      rw [dif_pos ⟨hLq.symm ▸ hLne, hRq.symm ▸ hRne⟩, hLq, hRq]
    have hae_t : ∀ᵐ t ∂μt, t ∈ Set.Ico (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Ico
    have hae_p1 : ∀ᵐ p ∂(μt.prod S1.prob), p.1 ∈ Set.Ico (0 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae hae_t
    have hae_p2 : ∀ᵐ p ∂(μt.prod S1.prob),
        ∀ t ∈ Set.Ico (0 : ℝ) 1,
          Filter.Tendsto (fun n => H n (t, p.2)) Filter.atTop (nhds (S1.gapAt t missingVal p.2)) :=
      Measure.quasiMeasurePreserving_snd.ae hae_ω
    filter_upwards [hae_p1, hae_p2] with p hp1 hp2
    exact hp2 p.1 hp1
  exact aemeasurable_of_tendsto_metrizable_ae Filter.atTop hH_aem hae

private noncomputable def palmBlockSum (S1 : ConcreteSine1) (ψ : ℝ → ℝ) (n : ℤ) (ω : S1.Ω) : ℝ≥0∞ :=
  ∑ x ∈ (S1.pts_finite ω (BoundedInterval.mkIco (n : ℝ) ((n : ℝ) + 1) (by linarith))).toFinset,
    match S1.successorGap ω x with
    | some g => volume (Set.Ico x (x + g) ∩ Set.Ico (0 : ℝ) 1) * ENNReal.ofReal (ψ g)
    | none => 0

private noncomputable def palmShiftedBlockSum (S1 : ConcreteSine1) (ψ : ℝ → ℝ) (n : ℤ) (ω : S1.Ω) : ℝ≥0∞ :=
  ∑ y ∈ (S1.pts_finite ω (BoundedInterval.mkIco 0 1 (by norm_num))).toFinset,
    match S1.successorGap ω y with
    | some g => volume (Set.Ico y (y + g) ∩ Set.Ico (-(n : ℝ)) (1 - (n : ℝ))) * ENNReal.ofReal (ψ g)
    | none => 0

private lemma successorGap_pos (S1 : ConcreteSine1) (ω : S1.Ω) (y : ℝ)
    (hne : (S1.pts ω ∩ Set.Ioi y).Nonempty) :
    0 < sInf (S1.pts ω ∩ Set.Ioi y) - y := by
  have hm := csInf_mem_pts_inter_Ioi S1 ω y hne
  have hy : y < sInf (S1.pts ω ∩ Set.Ioi y) := hm.2
  linarith

private lemma volume_Ico_shift_int (y g : ℝ) (n : ℤ) :
    volume (Set.Ico (y + (n : ℝ)) (y + (n : ℝ) + g) ∩ Set.Ico (0 : ℝ) 1) =
      volume (Set.Ico y (y + g) ∩ Set.Ico (-(n : ℝ)) (1 - (n : ℝ))) := by
  rw [Set.Ico_inter_Ico, Set.Ico_inter_Ico, Real.volume_Ico, Real.volume_Ico]
  have hmax : max (y + (n : ℝ)) 0 = max y (-(n : ℝ)) + (n : ℝ) := by
    by_cases hy : y ≤ -(n : ℝ)
    · rw [max_eq_right (by linarith), max_eq_right hy]; ring
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  have hmin : min (y + (n : ℝ) + g) 1 = min (y + g) (1 - (n : ℝ)) + (n : ℝ) := by
    by_cases hy : y + g ≤ 1 - (n : ℝ)
    · rw [min_eq_left (by linarith), min_eq_left hy]; ring
    · rw [min_eq_right (by linarith), min_eq_right (by linarith)]; ring
  rw [hmax, hmin]
  ring_nf

private lemma palmBlockSum_eq_shift (S1 : ConcreteSine1) (ψ : ℝ → ℝ) (n : ℤ) (ω : S1.Ω) :
    palmBlockSum S1 ψ n ω = palmShiftedBlockSum S1 ψ n (S1.shift (n : ℝ) ω) := by
  unfold palmBlockSum palmShiftedBlockSum
  symm
  refine Finset.sum_bij (fun y _ => y + (n : ℝ)) ?_ ?_ ?_ ?_
  · intro y hy
    rw [Set.Finite.mem_toFinset, mkIco_toSet] at hy ⊢
    rw [S1.shift_pts (n : ℝ) ω] at hy
    rcases hy with ⟨⟨z, hz, rfl⟩, h0, h1⟩
    exact ⟨by simpa using hz, by linarith, by linarith⟩
  · intro y₁ _ y₂ _ h12
    linarith
  · intro x hx
    rw [Set.Finite.mem_toFinset, mkIco_toSet] at hx
    refine ⟨x - (n : ℝ), ?_, by ring⟩
    rw [Set.Finite.mem_toFinset, mkIco_toSet, S1.shift_pts (n : ℝ) ω]
    exact ⟨⟨x, hx.1, rfl⟩, by linarith [hx.2.1], by linarith [hx.2.2]⟩
  · intro y _
    have hkey := successorGap_shift S1 (n : ℝ) ω (y + (n : ℝ))
    have hyn : y + (n : ℝ) - (n : ℝ) = y := by ring
    rw [hyn] at hkey
    rw [hkey]
    cases S1.successorGap ω (y + (n : ℝ)) with
    | none => rfl
    | some g =>
        dsimp only
        rw [volume_Ico_shift_int y g n]

set_option maxHeartbeats 800000 in
private lemma aemeasurable_palmShiftedBlockSum (S1 : ConcreteSine1) (ψ : ℝ → ℝ)
    (hψ : Continuous ψ) (n : ℤ) :
    AEMeasurable (palmShiftedBlockSum S1 ψ n) S1.prob := by
  have hvol_eq : ∀ y g : ℝ, 0 ≤ g →
      volume (Set.Ico y (y + g) ∩ Set.Ico (-(n : ℝ)) (1 - (n : ℝ))) =
        ENNReal.ofReal (max 0 (min (y + g) (1 - (n : ℝ)) - max y (-(n : ℝ)))) := by
    intro y g _
    rw [Set.Ico_inter_Ico, Real.volume_Ico]
    set d := min (y + g) (1 - (n : ℝ)) - max y (-(n : ℝ))
    by_cases hd : 0 ≤ d
    · rw [max_eq_right hd]
    · push_neg at hd
      rw [max_eq_left (le_of_lt hd), ENNReal.ofReal_of_nonpos (le_of_lt hd), ENNReal.ofReal_zero]
  let realSum (ω : S1.Ω) : ℝ :=
    ∑ y ∈ (S1.pts_finite ω (BoundedInterval.mkIco 0 1 (by norm_num))).toFinset,
      match S1.successorGap ω y with
      | some g => max 0 (min (y + g) (1 - (n : ℝ)) - max y (-(n : ℝ))) * max 0 (ψ g)
      | none => 0
  have heq_ofReal : ∀ ω : S1.Ω,
      palmShiftedBlockSum S1 ψ n ω = ENNReal.ofReal (realSum ω) := by
    intro ω
    unfold palmShiftedBlockSum realSum
    have hnn : ∀ y ∈ (S1.pts_finite ω (BoundedInterval.mkIco 0 1 (by norm_num))).toFinset,
        0 ≤ (match S1.successorGap ω y with
          | some g => max 0 (min (y + g) (1 - (n : ℝ)) - max y (-(n : ℝ))) * max 0 (ψ g)
          | none => (0 : ℝ)) := by
      intro y _
      cases S1.successorGap ω y with
      | none => exact le_rfl
      | some g => exact mul_nonneg (le_max_left 0 _) (le_max_left 0 _)
    rw [ENNReal.ofReal_sum_of_nonneg hnn]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold ConcreteSine1.successorGap
    split_ifs with hne
    · dsimp only
      have hg_pos := successorGap_pos S1 ω y hne
      rw [hvol_eq y _ (le_of_lt hg_pos),
        ENNReal.ofReal_mul (le_max_left 0 _)]
      congr 1
      by_cases h0 : 0 ≤ ψ (sInf (S1.pts ω ∩ Set.Ioi y) - y)
      · rw [max_eq_right h0]
      · push_neg at h0
        rw [max_eq_left (le_of_lt h0), ENNReal.ofReal_of_nonpos (le_of_lt h0), ENNReal.ofReal_zero]
    · simp
  suffices hreal : AEMeasurable realSum S1.prob by
    have : palmShiftedBlockSum S1 ψ n = fun ω => ENNReal.ofReal (realSum ω) :=
      funext heq_ofReal
    rw [this]
    exact ENNReal.measurable_ofReal.comp_aemeasurable hreal
  let W (y g : ℝ) : ℝ := max 0 (min (y + g) (1 - (n : ℝ)) - max y (-(n : ℝ))) * max 0 (ψ g)
  have hW_cont : Continuous (fun p : ℝ × ℝ => W p.1 p.2) := by
    dsimp only [W]
    have hc1 : Continuous (fun p : ℝ × ℝ => min (p.1 + p.2) (1 - (n : ℝ)) - max p.1 (-(n : ℝ))) :=
      ((continuous_fst.add continuous_snd).min continuous_const).sub
        (continuous_fst.max continuous_const)
    exact (continuous_const.max hc1).mul (continuous_const.max (hψ.comp continuous_snd))
  let δ (m : ℕ) : ℝ := (1 : ℝ) / (2 ^ m : ℝ)
  have hδ_pos : ∀ m : ℕ, 0 < δ m := fun m => by positivity
  let cell (m r : ℕ) : BoundedInterval :=
    BoundedInterval.mkIco ((r : ℝ) * δ m) ((r : ℝ) * δ m + δ m) (by linarith [hδ_pos m])
  let F (m : ℕ) (ω : S1.Ω) : ℝ :=
    ∑ r ∈ Finset.range (2 ^ m),
      if S1.count ω (cell m r) = 1 then
        W ((r : ℝ) * δ m) (rightApproxAt S1 ((r : ℝ) * δ m + δ m) m ω)
      else 0
  have hF_meas : ∀ m : ℕ, Measurable (F m) := by
    intro m
    refine Finset.measurable_sum _ fun r _ => ?_
    refine Measurable.ite (measurableSet_count_eq S1 (cell m r) 1) ?_ measurable_const
    exact hW_cont.measurable.comp
      (measurable_const.prodMk (measurable_rightApproxAt S1 ((r : ℝ) * δ m + δ m) m))
  have hae_conv : ∀ᵐ ω ∂S1.prob,
      Filter.Tendsto (fun m => F m ω) Filter.atTop (nhds (realSum ω)) := by
    filter_upwards [S1.ae_biinfinite, ae_notMem_pts_S1 S1 0, ae_notMem_pts_S1 S1 1] with
      ω hbi h0 h1
    let J01 := BoundedInterval.mkIco 0 1 (by norm_num)
    let P : Finset ℝ := (S1.pts_finite ω J01).toFinset
    have hP_mem : ∀ x, x ∈ P ↔ x ∈ S1.pts ω ∧ 0 < x ∧ x < 1 := by
      intro x
      rw [Set.Finite.mem_toFinset, mkIco_toSet]
      simp only [Set.mem_inter_iff, Set.mem_Ico]
      constructor
      · rintro ⟨hxS, hax, hxb⟩
        exact ⟨hxS, lt_of_le_of_ne hax (fun h => h0 (h ▸ hxS)), hxb⟩
      · rintro ⟨hxS, hax, hxb⟩
        exact ⟨hxS, le_of_lt hax, hxb⟩
    by_cases hP_empty : P = ∅
    · have hsum0 : realSum ω = 0 := by
        dsimp only [realSum]
        change ∑ y ∈ P, _ = 0
        rw [hP_empty]; simp
      have hF0 : ∀ m : ℕ, F m ω = 0 := by
        intro m
        dsimp only [F]
        refine Finset.sum_eq_zero fun r hr => ?_
        have hcnt0 : S1.count ω (cell m r) = 0 := by
          unfold ConcreteSine1.count
          rw [Finset.card_eq_zero, Set.Finite.toFinset_eq_empty]
          ext z
          rw [mkIco_toSet]
          simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_empty_iff_false, iff_false, not_and]
          intro hzS hz1 hz2
          have hr_le : (r : ℝ) + 1 ≤ (2 ^ m : ℝ) := by
            have : r + 1 ≤ 2 ^ m := Finset.mem_range.mp hr
            exact_mod_cast this
          have hhi : (r : ℝ) * δ m + δ m ≤ 1 := by
            have : ((r : ℝ) + 1) * δ m ≤ (2 ^ m : ℝ) * δ m :=
              mul_le_mul_of_nonneg_right hr_le (le_of_lt (hδ_pos m))
            have h2mδ : (2 ^ m : ℝ) * δ m = 1 := by dsimp only [δ]; field_simp
            linarith
          have hlo : 0 ≤ (r : ℝ) * δ m := mul_nonneg (Nat.cast_nonneg r) (le_of_lt (hδ_pos m))
          have hzP : z ∈ P := (hP_mem z).mpr
            ⟨hzS, lt_of_le_of_ne (le_trans hlo hz1) (fun h => h0 (h ▸ hzS)),
             lt_of_lt_of_le hz2 hhi⟩
          rw [hP_empty] at hzP
          exact Finset.notMem_empty z hzP
        rw [if_neg (by omega)]
      rw [hsum0]
      simp_rw [hF0]
      exact tendsto_const_nhds
    · have hP_ne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hP_empty
      let succPt (x : ℝ) : ℝ := sInf (S1.pts ω ∩ Set.Ioi x)
      have hsucc_mem : ∀ x : ℝ, succPt x ∈ S1.pts ω ∧ x < succPt x := by
        intro x
        have hm := csInf_mem_pts_inter_Ioi S1 ω x (hbi x).1
        exact ⟨hm.1, hm.2⟩
      have hsucc_min : ∀ x z : ℝ, z ∈ S1.pts ω ∩ Set.Ioi x → succPt x ≤ z := by
        intro x z hz
        exact csInf_le ⟨x, fun w hw => le_of_lt hw.2⟩ hz
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hcard_pos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hP_ne.card_pos
      have hεP : 0 < ε / (P.card : ℝ) := div_pos hε hcard_pos
      have hex_η : ∀ x ∈ P, ∃ η : ℝ, 0 < η ∧
          ∀ y' g' : ℝ, |y' - x| < η → |g' - (succPt x - x)| < η →
            |W y' g' - W x (succPt x - x)| < ε / (P.card : ℝ) := by
        intro x _
        have hc := Metric.continuousAt_iff.mp
          (hW_cont.continuousAt (x := (x, succPt x - x))) _ hεP
        rcases hc with ⟨η, hη, hηc⟩
        refine ⟨η, hη, fun y' g' hy' hg' => ?_⟩
        have hdist : dist (y', g') (x, succPt x - x) < η := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          exact max_lt hy' hg'
        simpa [Real.dist_eq] using hηc hdist
      choose ηf hηf_pos hηf_cont using fun (x : {x // x ∈ P}) => hex_η x.1 x.2
      let η_min : ℝ := P.attach.inf' hP_ne.attach (fun x => min (ηf x) (succPt x.1 - x.1))
      have hη_min_pos : 0 < η_min := by
        rw [Finset.lt_inf'_iff]
        intro x _
        exact lt_min (hηf_pos x) (sub_pos.mpr (hsucc_mem x.1).2)
      let M_max : ℝ := P.attach.sup' hP_ne.attach (fun x => succPt x.1 + 2)
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (5 / η_min)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt M_max
      refine ⟨max N₁ N₂, fun m hm => ?_⟩
      have hm1 : 5 / η_min < (m : ℝ) :=
        lt_of_lt_of_le hN₁ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hm))
      have hm2 : M_max < (m : ℝ) :=
        lt_of_lt_of_le hN₂ (Nat.cast_le.mpr (le_trans (le_max_right _ _) hm))
      have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
      have h2m_ge : (m : ℝ) ≤ (2 ^ m : ℝ) := by
        exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := m))
      have hmesh_lt : δ m + 2 / (2 ^ m : ℝ) < η_min := by
        have hsum_eq : δ m + 2 / (2 ^ m : ℝ) = 3 / (2 ^ m : ℝ) := by dsimp only [δ]; ring
        rw [hsum_eq, div_lt_iff₀ h2m_pos]
        have h1 := (div_lt_iff₀ hη_min_pos).mp hm1
        nlinarith
      have hδ_lt_gap : ∀ x ∈ P, δ m < succPt x - x := by
        intro x hx
        have hle : η_min ≤ min (ηf ⟨x, hx⟩) (succPt x - x) :=
          Finset.inf'_le _ (Finset.mem_attach P ⟨x, hx⟩)
        have : δ m < η_min := by linarith [show (0 : ℝ) < 2 / (2 ^ m : ℝ) from by positivity]
        exact lt_of_lt_of_le this (le_trans hle (min_le_right _ _))
      let rx (x : ℝ) : ℕ := ⌊x / δ m⌋₊
      have hrx_mem : ∀ x ∈ P, rx x ∈ Finset.range (2 ^ m) ∧ x ∈ (cell m (rx x)).toSet := by
        intro x hx
        obtain ⟨_, hax, hxb⟩ := (hP_mem x).mp hx
        have hdiv_nn : 0 ≤ x / δ m := div_nonneg (le_of_lt hax) (le_of_lt (hδ_pos m))
        have hdiv_lt : x / δ m < (2 ^ m : ℝ) := by
          rw [div_lt_iff₀ (hδ_pos m)]
          have h2mδ : (2 ^ m : ℝ) * δ m = 1 := by dsimp only [δ]; field_simp
          linarith
        have hfl_le : (rx x : ℝ) ≤ x / δ m := Nat.floor_le hdiv_nn
        have hfl_gt : x / δ m < (rx x : ℝ) + 1 := Nat.lt_floor_add_one _
        have hr_lt : rx x < 2 ^ m := by
          have : (rx x : ℝ) < (2 ^ m : ℝ) := lt_of_le_of_lt hfl_le hdiv_lt
          exact_mod_cast this
        refine ⟨Finset.mem_range.mpr hr_lt, ?_⟩
        rw [mkIco_toSet]
        exact ⟨(le_div_iff₀ (hδ_pos m)).mp hfl_le, by
          have := (div_lt_iff₀ (hδ_pos m)).mp hfl_gt; linarith⟩
      have hcell_sub_P : ∀ r ∈ Finset.range (2 ^ m),
          (S1.pts_finite ω (cell m r)).toFinset ⊆ P := by
        intro r hr z hz
        rw [Set.Finite.mem_toFinset, mkIco_toSet] at hz
        obtain ⟨hzS, hz1, hz2⟩ := hz
        have hr_le : (r : ℝ) + 1 ≤ (2 ^ m : ℝ) := by
          have : r + 1 ≤ 2 ^ m := Finset.mem_range.mp hr
          exact_mod_cast this
        have hhi : (r : ℝ) * δ m + δ m ≤ 1 := by
          have : ((r : ℝ) + 1) * δ m ≤ (2 ^ m : ℝ) * δ m :=
            mul_le_mul_of_nonneg_right hr_le (le_of_lt (hδ_pos m))
          have h2mδ : (2 ^ m : ℝ) * δ m = 1 := by dsimp only [δ]; field_simp
          linarith
        have hlo : 0 ≤ (r : ℝ) * δ m := mul_nonneg (Nat.cast_nonneg r) (le_of_lt (hδ_pos m))
        exact (hP_mem z).mpr
          ⟨hzS, lt_of_le_of_ne (le_trans hlo hz1) (fun h => h0 (h ▸ hzS)),
           lt_of_lt_of_le hz2 hhi⟩
      have hcell_at_most_one : ∀ r ∈ Finset.range (2 ^ m), S1.count ω (cell m r) ≤ 1 := by
        intro r hr
        by_contra hgt1
        push_neg at hgt1
        unfold ConcreteSine1.count at hgt1
        obtain ⟨z₁, hz₁, z₂, hz₂, hne12⟩ := Finset.one_lt_card.mp hgt1
        have hz₁P := hcell_sub_P r hr hz₁
        have hz₂P := hcell_sub_P r hr hz₂
        rw [Set.Finite.mem_toFinset, mkIco_toSet] at hz₁ hz₂
        rcases lt_or_gt_of_ne hne12 with hlt | hgt
        · have := hsucc_min z₁ z₂ ⟨hz₂.1, hlt⟩
          have := hδ_lt_gap z₁ hz₁P
          linarith [hz₁.2.1, hz₂.2.2]
        · have := hsucc_min z₂ z₁ ⟨hz₁.1, hgt⟩
          have := hδ_lt_gap z₂ hz₂P
          linarith [hz₂.2.1, hz₁.2.2]
      have hrx_inj : ∀ x₁ ∈ P, ∀ x₂ ∈ P, rx x₁ = rx x₂ → x₁ = x₂ := by
        intro x₁ hx₁ x₂ hx₂ heq
        have hm1' : x₁ ∈ (S1.pts_finite ω (cell m (rx x₁))).toFinset := by
          rw [Set.Finite.mem_toFinset]; exact ⟨((hP_mem x₁).mp hx₁).1, (hrx_mem x₁ hx₁).2⟩
        have hm2' : x₂ ∈ (S1.pts_finite ω (cell m (rx x₁))).toFinset := by
          rw [Set.Finite.mem_toFinset, heq]; exact ⟨((hP_mem x₂).mp hx₂).1, (hrx_mem x₂ hx₂).2⟩
        exact Finset.card_le_one.mp (hcell_at_most_one (rx x₁) (hrx_mem x₁ hx₁).1)
          x₁ hm1' x₂ hm2'
      have hrx_cnt1 : ∀ x ∈ P, S1.count ω (cell m (rx x)) = 1 := by
        intro x hx
        have hle := hcell_at_most_one (rx x) (hrx_mem x hx).1
        have hm' : x ∈ (S1.pts_finite ω (cell m (rx x))).toFinset := by
          rw [Set.Finite.mem_toFinset]; exact ⟨((hP_mem x).mp hx).1, (hrx_mem x hx).2⟩
        have hge : 1 ≤ S1.count ω (cell m (rx x)) := Finset.card_pos.mpr ⟨x, hm'⟩
        omega
      have hF_eq_P : F m ω = ∑ x ∈ P,
          W ((rx x : ℝ) * δ m) (rightApproxAt S1 ((rx x : ℝ) * δ m + δ m) m ω) := by
        dsimp only [F]
        rw [← Finset.sum_filter]
        symm
        refine Finset.sum_bij (fun x _ => rx x) ?_ ?_ ?_ ?_
        · intro x hx
          exact Finset.mem_filter.mpr ⟨(hrx_mem x hx).1, hrx_cnt1 x hx⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          exact hrx_inj x₁ hx₁ x₂ hx₂ heq
        · intro r hr
          obtain ⟨hr_range, hcnt1⟩ := Finset.mem_filter.mp hr
          have hpos : 0 < (S1.pts_finite ω (cell m r)).toFinset.card := by
            change 0 < S1.count ω (cell m r); omega
          obtain ⟨x, hx_cell⟩ := Finset.card_pos.mp hpos
          have hxP := hcell_sub_P r hr_range hx_cell
          refine ⟨x, hxP, ?_⟩
          rw [Set.Finite.mem_toFinset, mkIco_toSet] at hx_cell
          have h1' : (r : ℝ) ≤ x / δ m := (le_div_iff₀ (hδ_pos m)).mpr hx_cell.2.1
          have h2' : x / δ m < (r : ℝ) + 1 :=
            (div_lt_iff₀ (hδ_pos m)).mpr (by linarith [hx_cell.2.2])
          exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg r) h1')).mpr ⟨h1', h2'⟩
        · intro _ _; rfl
      have hR_eq_P : realSum ω = ∑ x ∈ P, W x (succPt x - x) := by
        dsimp only [realSum]
        change ∑ x ∈ P, _ = _
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold ConcreteSine1.successorGap
        rw [dif_pos (hbi x).1]
      rw [Real.dist_eq, hF_eq_P, hR_eq_P, ← Finset.sum_sub_distrib]
      calc
        |∑ x ∈ P, (W ((rx x : ℝ) * δ m) (rightApproxAt S1 ((rx x : ℝ) * δ m + δ m) m ω) -
            W x (succPt x - x))|
          ≤ ∑ x ∈ P, |W ((rx x : ℝ) * δ m) (rightApproxAt S1 ((rx x : ℝ) * δ m + δ m) m ω) -
              W x (succPt x - x)| := Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _x ∈ P, (ε / (P.card : ℝ)) := by
            refine Finset.sum_lt_sum_of_nonempty hP_ne fun x hx => ?_
            let u := (rx x : ℝ) * δ m + δ m
            have hx_cell := (hrx_mem x hx).2
            rw [mkIco_toSet] at hx_cell
            have hxu : x < u := hx_cell.2
            have hur₀ : u < succPt x := by
              have := hδ_lt_gap x hx
              linarith [hx_cell.1]
            have hmin_u : ∀ z ∈ S1.pts ω ∩ Set.Ioi u, succPt x ≤ z :=
              fun z hz => hsucc_min x z ⟨hz.1, lt_trans hxu hz.2⟩
            have hm_big : succPt x - u + 1 < (m : ℝ) := by
              have hleM : succPt x + 2 ≤ M_max :=
                Finset.le_sup' (fun y : {y // y ∈ P} => succPt y.1 + 2)
                  (Finset.mem_attach P ⟨x, hx⟩)
              have hax : 0 < x := ((hP_mem x).mp hx).2.1
              linarith
            have happ := rightApproxAt_bound S1 ω u (succPt x) m
              (hsucc_mem x).1 hur₀ hmin_u hm_big
            have hη_le : η_min ≤ ηf ⟨x, hx⟩ :=
              le_trans (Finset.inf'_le _ (Finset.mem_attach P ⟨x, hx⟩)) (min_le_left _ _)
            have hy_err : |(rx x : ℝ) * δ m - x| < ηf ⟨x, hx⟩ := by
              rw [abs_of_nonpos (by linarith [hx_cell.1])]
              linarith [hx_cell.2, show (0 : ℝ) < 2 / (2 ^ m : ℝ) from by positivity]
            have hg_err : |rightApproxAt S1 u m ω - (succPt x - x)| < ηf ⟨x, hx⟩ := by
              have hrew : rightApproxAt S1 u m ω - (succPt x - x) =
                  (rightApproxAt S1 u m ω - (succPt x - u)) + (x - u) := by ring
              rw [hrew]
              have habs_xu : |x - u| = u - x := by
                rw [abs_of_neg (sub_neg.mpr hxu)]; ring
              have htri := abs_add_le (rightApproxAt S1 u m ω - (succPt x - u)) (x - u)
              rw [habs_xu] at htri
              have hux_le : u - x ≤ δ m := by dsimp only [u]; linarith [hx_cell.1]
              linarith
            exact hηf_cont ⟨x, hx⟩ _ _ hy_err hg_err
        _ = ε := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (ne_of_gt hcard_pos)]
  exact aemeasurable_of_tendsto_metrizable_ae Filter.atTop
    (fun m => (hF_meas m).aemeasurable) hae_conv

private lemma aemeasurable_palmBlockSum (S1 : ConcreteSine1) (ψ : ℝ → ℝ)
    (hψ : Continuous ψ) (n : ℤ) :
    AEMeasurable (palmBlockSum S1 ψ n) S1.prob := by
  have heq : palmBlockSum S1 ψ n = fun ω => palmShiftedBlockSum S1 ψ n (S1.shift (n : ℝ) ω) :=
    funext (palmBlockSum_eq_shift S1 ψ n)
  rw [heq]
  exact (aemeasurable_palmShiftedBlockSum S1 ψ hψ n).comp_quasiMeasurePreserving
    (S1.shift_measurePreserving (n : ℝ)).quasiMeasurePreserving

private lemma inner_gapAt_lintegral_eq_tsum (S1 : ConcreteSine1)
    (missingVal : ℝ) (ψ : ℝ → ℝ) (ω : S1.Ω)
    (hbi : ∀ M : ℝ, (S1.pts ω ∩ Set.Ioi M).Nonempty ∧ (S1.pts ω ∩ Set.Iic (-M)).Nonempty) :
    (∫⁻ t in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (ψ (S1.gapAt t missingVal ω))) =
      ∑' n : ℤ, palmBlockSum S1 ψ n ω := by
  let cellSet (x : ℝ) : Set ℝ :=
    match S1.successorGap ω x with
    | some g => Set.Ico x (x + g) ∩ Set.Ico (0 : ℝ) 1
    | none => ∅
  let blockSet (n : ℤ) : Set ℝ :=
    ⋃ x ∈ (S1.pts_finite ω (BoundedInterval.mkIco (n : ℝ) ((n : ℝ) + 1) (by linarith))).toFinset,
      cellSet x
  have hsucc_eq : ∀ x : ℝ, S1.successorGap ω x = some (sInf (S1.pts ω ∩ Set.Ioi x) - x) := by
    intro x
    unfold ConcreteSine1.successorGap
    rw [dif_pos (hbi x).1]
  have hcell_eq : ∀ x : ℝ,
      cellSet x = Set.Ico x (sInf (S1.pts ω ∩ Set.Ioi x)) ∩ Set.Ico (0 : ℝ) 1 := by
    intro x
    dsimp only [cellSet]
    rw [hsucc_eq x]
    simp
  have hcell_meas : ∀ x : ℝ, MeasurableSet (cellSet x) := by
    intro x
    rw [hcell_eq x]
    exact measurableSet_Ico.inter measurableSet_Ico
  have hblock_meas : ∀ n : ℤ, MeasurableSet (blockSet n) := by
    intro n
    exact Finset.measurableSet_biUnion _ fun x _ => hcell_meas x
  have hgap_const : ∀ x t : ℝ, x ∈ S1.pts ω →
      t ∈ Set.Ico x (sInf (S1.pts ω ∩ Set.Ioi x)) →
      S1.gapAt t missingVal ω = sInf (S1.pts ω ∩ Set.Ioi x) - x := by
    intro x t hxS ht
    have hLne : (S1.pts ω ∩ Set.Iic t).Nonempty := ⟨x, hxS, ht.1⟩
    have hRne : (S1.pts ω ∩ Set.Ioi t).Nonempty := (hbi t).1
    unfold ConcreteSine1.gapAt
    rw [dif_pos ⟨hLne, hRne⟩]
    have hsup : sSup (S1.pts ω ∩ Set.Iic t) = x := by
      apply le_antisymm
      · refine csSup_le hLne fun z hz => ?_
        by_contra hgt
        push_neg at hgt
        have hge : sInf (S1.pts ω ∩ Set.Ioi x) ≤ z :=
          csInf_le ⟨x, fun w hw => le_of_lt hw.2⟩ ⟨hz.1, hgt⟩
        have hzt : z ≤ t := hz.2
        have hts : t < sInf (S1.pts ω ∩ Set.Ioi x) := ht.2
        linarith
      · exact le_csSup ⟨t, fun w hw => hw.2⟩ ⟨hxS, ht.1⟩
    have hRset : S1.pts ω ∩ Set.Ioi t = S1.pts ω ∩ Set.Ioi x := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Ioi]
      constructor
      · rintro ⟨hzS, htz⟩
        exact ⟨hzS, lt_of_le_of_lt ht.1 htz⟩
      · rintro ⟨hzS, hxz⟩
        refine ⟨hzS, ?_⟩
        have hge : sInf (S1.pts ω ∩ Set.Ioi x) ≤ z :=
          csInf_le ⟨x, fun w hw => le_of_lt hw.2⟩ ⟨hzS, hxz⟩
        have hts : t < sInf (S1.pts ω ∩ Set.Ioi x) := ht.2
        linarith
    rw [hsup, hRset]
  have hdisj_pts : ∀ x₁ x₂ : ℝ, x₁ ∈ S1.pts ω → x₂ ∈ S1.pts ω → x₁ ≠ x₂ →
      Disjoint (Set.Ico x₁ (sInf (S1.pts ω ∩ Set.Ioi x₁)))
               (Set.Ico x₂ (sInf (S1.pts ω ∩ Set.Ioi x₂))) := by
    intro x₁ x₂ hx₁ hx₂ hne
    rw [Set.disjoint_left]
    intro t ht₁ ht₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hge : sInf (S1.pts ω ∩ Set.Ioi x₁) ≤ x₂ :=
        csInf_le ⟨x₁, fun w hw => le_of_lt hw.2⟩ ⟨hx₂, hlt⟩
      linarith [ht₁.2, ht₂.1]
    · have hge : sInf (S1.pts ω ∩ Set.Ioi x₂) ≤ x₁ :=
        csInf_le ⟨x₂, fun w hw => le_of_lt hw.2⟩ ⟨hx₁, hgt⟩
      linarith [ht₂.2, ht₁.1]
  have hunion_Ico : (⋃ n : ℤ, blockSet n) = Set.Ico (0 : ℝ) 1 := by
    ext t
    dsimp only [blockSet]
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨_, x, _, htx⟩
      rw [hcell_eq x] at htx
      exact htx.2
    · intro ht
      have hLne : (S1.pts ω ∩ Set.Iic t).Nonempty := by
        rcases (hbi (-t)).2 with ⟨z, hzS, hzt⟩
        have hzt' : z ≤ -(-t) := hzt
        exact ⟨z, hzS, show z ≤ t by linarith⟩
      let x := sSup (S1.pts ω ∩ Set.Iic t)
      have hx_mem := csSup_mem_pts_inter_Iic S1 ω t hLne
      have hxt : x ≤ t := hx_mem.2
      refine ⟨⌊x⌋, x, ?_, ?_⟩
      · rw [Set.Finite.mem_toFinset, mkIco_toSet]
        exact ⟨hx_mem.1, Int.floor_le x, Int.lt_floor_add_one x⟩
      · rw [hcell_eq x]
        refine ⟨⟨hxt, ?_⟩, ht⟩
        have hr_mem := csInf_mem_pts_inter_Ioi S1 ω x (hbi x).1
        have hlt_xr : x < sInf (S1.pts ω ∩ Set.Ioi x) := hr_mem.2
        by_contra hle
        push_neg at hle
        have hx_ge : sInf (S1.pts ω ∩ Set.Ioi x) ≤ x :=
          le_csSup ⟨t, fun w hw => hw.2⟩
            ⟨hr_mem.1, show sInf (S1.pts ω ∩ Set.Ioi x) ≤ t by linarith⟩
        linarith
  have hdisj_blocks : Pairwise (Function.onFun Disjoint blockSet) := by
    intro n₁ n₂ hne
    change Disjoint (blockSet n₁) (blockSet n₂)
    rw [Set.disjoint_left]
    intro t ht₁ ht₂
    dsimp only [blockSet] at ht₁ ht₂
    simp only [Set.mem_iUnion] at ht₁ ht₂
    rcases ht₁ with ⟨x₁, hx₁_fin, htx₁⟩
    rcases ht₂ with ⟨x₂, hx₂_fin, htx₂⟩
    rw [Set.Finite.mem_toFinset, mkIco_toSet] at hx₁_fin hx₂_fin
    have hxne : x₁ ≠ x₂ := by
      intro heq
      subst heq
      have h1 : n₁ = ⌊x₁⌋ := (Int.floor_eq_iff.mpr ⟨hx₁_fin.2.1, hx₁_fin.2.2⟩).symm
      have h2 : n₂ = ⌊x₁⌋ := (Int.floor_eq_iff.mpr ⟨hx₂_fin.2.1, hx₂_fin.2.2⟩).symm
      exact hne (h1.trans h2.symm)
    rw [hcell_eq x₁] at htx₁
    rw [hcell_eq x₂] at htx₂
    exact Set.disjoint_left.mp (hdisj_pts x₁ x₂ hx₁_fin.1 hx₂_fin.1 hxne) htx₁.1 htx₂.1
  rw [← hunion_Ico, lintegral_iUnion hblock_meas hdisj_blocks]
  congr 1
  ext n
  let Pn := (S1.pts_finite ω (BoundedInterval.mkIco (n : ℝ) ((n : ℝ) + 1) (by linarith))).toFinset
  have hdisj_cells : Set.PairwiseDisjoint (Pn : Set ℝ) cellSet := by
    intro x₁ hx₁ x₂ hx₂ hxne
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, mkIco_toSet] at hx₁ hx₂
    change Disjoint (cellSet x₁) (cellSet x₂)
    rw [hcell_eq x₁, hcell_eq x₂]
    exact (hdisj_pts x₁ x₂ hx₁.1 hx₂.1 hxne).mono Set.inter_subset_left Set.inter_subset_left
  change (∫⁻ t in (⋃ x ∈ Pn, cellSet x), ENNReal.ofReal (ψ (S1.gapAt t missingVal ω))) =
    palmBlockSum S1 ψ n ω
  rw [lintegral_biUnion_finset hdisj_cells (fun x _ => hcell_meas x)]
  unfold palmBlockSum
  change (∑ x ∈ Pn, _) = ∑ x ∈ Pn, _
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxS : x ∈ S1.pts ω := by
    rw [Set.Finite.mem_toFinset] at hx
    exact hx.1
  rw [hsucc_eq x]
  dsimp only
  have hconst_on : ∀ t ∈ cellSet x,
      ENNReal.ofReal (ψ (S1.gapAt t missingVal ω)) =
        ENNReal.ofReal (ψ (sInf (S1.pts ω ∩ Set.Ioi x) - x)) := by
    intro t ht
    rw [hcell_eq x] at ht
    rw [hgap_const x t hxS ht.1]
  rw [setLIntegral_congr_fun (hcell_meas x) hconst_on, setLIntegral_const, hcell_eq x]
  have hrew : x + (sInf (S1.pts ω ∩ Set.Ioi x) - x) = sInf (S1.pts ω ∩ Set.Ioi x) := by ring
  rw [hrew, mul_comm]

private lemma lintegral_straddlingGap_nonneg_eq (S1 : ConcreteSine1)
    (missingVal : ℝ) (ψ : ℝ → ℝ) (hψ : Continuous ψ) (_hψ0 : ∀ s, 0 ≤ ψ s) :
    (∫⁻ ω, ENNReal.ofReal (ψ (S1.straddlingGap ω missingVal)) ∂S1.prob) =
      ∫⁻ ω, ENNReal.ofReal (palmWindowSum S1 ψ ω) ∂S1.prob := by
  let μt : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  have hμt_univ : μt Set.univ = 1 := by
    simp [μt, Real.volume_Ico]
  have hae_gap0 : AEMeasurable
      (fun ω => ENNReal.ofReal (ψ (S1.straddlingGap ω missingVal))) S1.prob := by
    have h0 := S1.aemeasurable_gapAt 0 missingVal
    have hcongr : S1.gapAt 0 missingVal = fun ω => S1.straddlingGap ω missingVal := rfl
    rw [hcongr] at h0
    exact (ENNReal.measurable_ofReal.comp hψ.measurable).comp_aemeasurable h0
  have hshift_inv : ∀ t : ℝ,
      (∫⁻ ω, ENNReal.ofReal (ψ (S1.gapAt t missingVal ω)) ∂S1.prob) =
        ∫⁻ ω, ENNReal.ofReal (ψ (S1.straddlingGap ω missingVal)) ∂S1.prob := by
    intro t
    simp_rw [S1.gapAt_eq_straddlingGap_shift t missingVal]
    exact lintegral_comp_shift S1 t hae_gap0
  have hstep1 :
      (∫⁻ ω, ENNReal.ofReal (ψ (S1.straddlingGap ω missingVal)) ∂S1.prob) =
        ∫⁻ t, (∫⁻ ω, ENNReal.ofReal (ψ (S1.gapAt t missingVal ω)) ∂S1.prob) ∂μt := by
    simp_rw [hshift_inv]
    rw [lintegral_const, hμt_univ, mul_one]
  have hjoint : AEMeasurable
      (fun p : ℝ × S1.Ω => ENNReal.ofReal (ψ (S1.gapAt p.1 missingVal p.2)))
      (μt.prod S1.prob) :=
    (ENNReal.measurable_ofReal.comp hψ.measurable).comp_aemeasurable
      (aemeasurable_gapAt_joint S1 missingVal)
  have hstep2 :
      (∫⁻ t, (∫⁻ ω, ENNReal.ofReal (ψ (S1.gapAt t missingVal ω)) ∂S1.prob) ∂μt) =
        ∫⁻ ω, (∫⁻ t, ENNReal.ofReal (ψ (S1.gapAt t missingVal ω)) ∂μt) ∂S1.prob :=
    lintegral_lintegral_swap hjoint
  have hstep3 :
      (∫⁻ ω, (∫⁻ t, ENNReal.ofReal (ψ (S1.gapAt t missingVal ω)) ∂μt) ∂S1.prob) =
        ∫⁻ ω, (∑' n : ℤ, palmBlockSum S1 ψ n ω) ∂S1.prob := by
    refine lintegral_congr_ae ?_
    filter_upwards [S1.ae_biinfinite] with ω hbi
    exact inner_gapAt_lintegral_eq_tsum S1 missingVal ψ ω hbi
  rw [hstep1, hstep2, hstep3]
  rw [lintegral_tsum (fun n => aemeasurable_palmBlockSum S1 ψ hψ n)]
  have hshift_n : ∀ n : ℤ,
      (∫⁻ ω, palmBlockSum S1 ψ n ω ∂S1.prob) =
        ∫⁻ ω, palmShiftedBlockSum S1 ψ n ω ∂S1.prob := by
    intro n
    simp_rw [palmBlockSum_eq_shift S1 ψ n]
    exact lintegral_comp_shift S1 (n : ℝ) (aemeasurable_palmShiftedBlockSum S1 ψ hψ n)
  simp_rw [hshift_n]
  rw [← lintegral_tsum (fun n => aemeasurable_palmShiftedBlockSum S1 ψ hψ n)]
  refine lintegral_congr_ae ?_
  filter_upwards [S1.ae_biinfinite] with ω hbi
  unfold palmShiftedBlockSum palmWindowSum
  let P01 := (S1.pts_finite ω (BoundedInterval.mkIco 0 1 (by norm_num))).toFinset
  have htsum_fin : ∀ (S : Finset ℝ) (f : ℤ → ℝ → ℝ≥0∞),
      (∑' n : ℤ, ∑ y ∈ S, f n y) = ∑ y ∈ S, ∑' n : ℤ, f n y := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [ENNReal.tsum_add, ih]
  change (∑' n : ℤ, ∑ y ∈ P01, _) = ENNReal.ofReal (∑ y ∈ P01, _)
  rw [htsum_fin]
  have hnn : ∀ y ∈ P01,
      0 ≤ (match S1.successorGap ω y with
        | some g => g * ψ g
        | none => (0 : ℝ)) := by
    intro y _
    unfold ConcreteSine1.successorGap
    split_ifs with hne
    · exact mul_nonneg (le_of_lt (successorGap_pos S1 ω y hne)) (_hψ0 _)
    · exact le_rfl
  rw [ENNReal.ofReal_sum_of_nonneg hnn]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold ConcreteSine1.successorGap
  rw [dif_pos (hbi y).1]
  dsimp only
  let g := sInf (S1.pts ω ∩ Set.Ioi y) - y
  have hg_pos : 0 < g := successorGap_pos S1 ω y (hbi y).1
  rw [ENNReal.tsum_mul_right, tsum_volume_Ico_inter_int_shift y g (le_of_lt hg_pos),
    ENNReal.ofReal_mul (le_of_lt hg_pos)]

/-- Palm length-biasing identity for the straddling gap containing `0` in `𝒮_1`:
`𝔼[φ(g_0(𝒮_1))] = ∫ s φ(s) ν(ds)` for every bounded continuous `φ` and arbitrary `missingVal`. -/
theorem ConcreteSine1.expected_straddlingGap_eq_length_biased (S1 : ConcreteSine1)
    (missingVal : ℝ) (φ : ℝ → ℝ) (hφ : IsBoundedCont φ) :
    (∫ ω, φ (S1.straddlingGap ω missingVal) ∂S1.prob) = S1.nuWeightedIntegral id φ := by
  rcases hφ.2 with ⟨B₀, hB₀⟩
  let B : ℝ := max 0 B₀
  have hB0 : 0 ≤ B := le_max_left 0 B₀
  have hB : ∀ x, |φ x| ≤ B := fun x => (hB₀ x).trans (le_max_right 0 B₀)
  have hpalm_nn : ∀ x, 0 ≤ palmWindowSum S1 (fun _ => (1 : ℝ)) x := by
    intro ω
    unfold palmWindowSum
    refine Finset.sum_nonneg fun y _ => ?_
    unfold ConcreteSine1.successorGap
    split_ifs with hne
    · simp only [mul_one]
      exact le_of_lt (successorGap_pos S1 ω y hne)
    · exact le_rfl
  have hlint1 := lintegral_straddlingGap_nonneg_eq S1 missingVal (fun _ => (1 : ℝ))
    continuous_const (fun _ => zero_le_one)
  have hpalm1_lt : (∫⁻ ω, ENNReal.ofReal (palmWindowSum S1 (fun _ => (1 : ℝ)) ω) ∂S1.prob) < ⊤ := by
    rw [← hlint1]
    simp
  have hint_palm1 : Integrable (palmWindowSum S1 (fun _ => (1 : ℝ))) S1.prob := by
    refine ⟨(aemeasurable_palmWindowSum S1 _ continuous_const).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hpalm_nn)]
    exact hpalm1_lt
  have hae_gap : AEMeasurable (S1.straddlingGap · missingVal) S1.prob := by
    have h0 := S1.aemeasurable_gapAt 0 missingVal
    have hcongr : S1.gapAt 0 missingVal = fun ω => S1.straddlingGap ω missingVal := rfl
    rw [hcongr] at h0
    exact h0
  have hpalm_eq : ∀ ψ : ℝ → ℝ, Continuous ψ → (∀ s, 0 ≤ ψ s) → (∀ s, ψ s ≤ B) →
      (∫ ω, ψ (S1.straddlingGap ω missingVal) ∂S1.prob) =
        ∫ ω, palmWindowSum S1 ψ ω ∂S1.prob := by
    intro ψ hψ_cont hψ0 hψB
    have hint_lhs : Integrable (fun ω => ψ (S1.straddlingGap ω missingVal)) S1.prob := by
      refine Integrable.mono' (integrable_const B)
        (hψ_cont.measurable.comp_aemeasurable hae_gap).aestronglyMeasurable ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (hψ0 _)]
      exact hψB _
    have hpalm_ψ_nn : ∀ ω, 0 ≤ palmWindowSum S1 ψ ω := by
      intro ω
      unfold palmWindowSum
      refine Finset.sum_nonneg fun y _ => ?_
      unfold ConcreteSine1.successorGap
      split_ifs with hne
      · exact mul_nonneg (le_of_lt (successorGap_pos S1 ω y hne)) (hψ0 _)
      · exact le_rfl
    have hint_rhs : Integrable (palmWindowSum S1 ψ) S1.prob := by
      refine Integrable.mono' (hint_palm1.const_mul B)
        (aemeasurable_palmWindowSum S1 ψ hψ_cont).aestronglyMeasurable ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (hpalm_ψ_nn ω)]
      unfold palmWindowSum
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      unfold ConcreteSine1.successorGap
      split_ifs with hne
      · simp only [mul_one]
        have hg0 : 0 ≤ sInf (S1.pts ω ∩ Set.Ioi y) - y := le_of_lt (successorGap_pos S1 ω y hne)
        nlinarith [hψB (sInf (S1.pts ω ∩ Set.Ioi y) - y)]
      · simp
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => hψ0 _)
        hint_lhs.aestronglyMeasurable]
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hpalm_ψ_nn)
        hint_rhs.aestronglyMeasurable]
    rw [lintegral_straddlingGap_nonneg_eq S1 missingVal ψ hψ_cont hψ0]
  let φ_pos : ℝ → ℝ := fun s => max 0 (φ s)
  let φ_neg : ℝ → ℝ := fun s => max 0 (-φ s)
  have hpos_cont : Continuous φ_pos := continuous_const.max hφ.1
  have hneg_cont : Continuous φ_neg := continuous_const.max hφ.1.neg
  have hpos_nn : ∀ s, 0 ≤ φ_pos s := fun s => le_max_left 0 _
  have hneg_nn : ∀ s, 0 ≤ φ_neg s := fun s => le_max_left 0 _
  have hpos_B : ∀ s, φ_pos s ≤ B := fun s => max_le hB0 (le_trans (le_abs_self _) (hB s))
  have hneg_B : ∀ s, φ_neg s ≤ B := fun s => max_le hB0 (le_trans (neg_le_abs _) (hB s))
  have hdecomp : ∀ s, φ s = φ_pos s - φ_neg s := by
    intro s
    dsimp only [φ_pos, φ_neg]
    by_cases hs : 0 ≤ φ s
    · rw [max_eq_right hs, max_eq_left (by linarith)]; ring
    · push_neg at hs
      rw [max_eq_left (le_of_lt hs), max_eq_right (by linarith)]; ring
  have hpalm_decomp : ∀ ω, palmWindowSum S1 φ ω =
      palmWindowSum S1 φ_pos ω - palmWindowSum S1 φ_neg ω := by
    intro ω
    unfold palmWindowSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    cases S1.successorGap ω y with
    | none => simp
    | some g => simp only [hdecomp g]; ring
  have hint_pos_l : Integrable (fun ω => φ_pos (S1.straddlingGap ω missingVal)) S1.prob := by
    refine Integrable.mono' (integrable_const B)
      (hpos_cont.measurable.comp_aemeasurable hae_gap).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos_nn _)]
    exact hpos_B _
  have hint_neg_l : Integrable (fun ω => φ_neg (S1.straddlingGap ω missingVal)) S1.prob := by
    refine Integrable.mono' (integrable_const B)
      (hneg_cont.measurable.comp_aemeasurable hae_gap).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hneg_nn _)]
    exact hneg_B _
  have hint_pos_r : Integrable (palmWindowSum S1 φ_pos) S1.prob := by
    refine Integrable.mono' (hint_palm1.const_mul B)
      (aemeasurable_palmWindowSum S1 φ_pos hpos_cont).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    have h0 : 0 ≤ palmWindowSum S1 φ_pos ω := by
      unfold palmWindowSum
      refine Finset.sum_nonneg fun y _ => ?_
      unfold ConcreteSine1.successorGap
      split_ifs with hne
      · exact mul_nonneg (le_of_lt (successorGap_pos S1 ω y hne)) (hpos_nn _)
      · exact le_rfl
    rw [abs_of_nonneg h0]
    unfold palmWindowSum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    unfold ConcreteSine1.successorGap
    split_ifs with hne
    · simp only [mul_one]
      have hg0 : 0 ≤ sInf (S1.pts ω ∩ Set.Ioi y) - y := le_of_lt (successorGap_pos S1 ω y hne)
      nlinarith [hpos_B (sInf (S1.pts ω ∩ Set.Ioi y) - y)]
    · simp
  have hint_neg_r : Integrable (palmWindowSum S1 φ_neg) S1.prob := by
    refine Integrable.mono' (hint_palm1.const_mul B)
      (aemeasurable_palmWindowSum S1 φ_neg hneg_cont).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    have h0 : 0 ≤ palmWindowSum S1 φ_neg ω := by
      unfold palmWindowSum
      refine Finset.sum_nonneg fun y _ => ?_
      unfold ConcreteSine1.successorGap
      split_ifs with hne
      · exact mul_nonneg (le_of_lt (successorGap_pos S1 ω y hne)) (hneg_nn _)
      · exact le_rfl
    rw [abs_of_nonneg h0]
    unfold palmWindowSum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    unfold ConcreteSine1.successorGap
    split_ifs with hne
    · simp only [mul_one]
      have hg0 : 0 ≤ sInf (S1.pts ω ∩ Set.Ioi y) - y := le_of_lt (successorGap_pos S1 ω y hne)
      nlinarith [hneg_B (sInf (S1.pts ω ∩ Set.Ioi y) - y)]
    · simp
  have hL : (∫ ω, φ (S1.straddlingGap ω missingVal) ∂S1.prob) =
      (∫ ω, φ_pos (S1.straddlingGap ω missingVal) ∂S1.prob) -
        (∫ ω, φ_neg (S1.straddlingGap ω missingVal) ∂S1.prob) := by
    simp_rw [hdecomp]
    exact integral_sub hint_pos_l hint_neg_l
  have hR : S1.nuWeightedIntegral id φ =
      (∫ ω, palmWindowSum S1 φ_pos ω ∂S1.prob) -
        (∫ ω, palmWindowSum S1 φ_neg ω ∂S1.prob) := by
    have hnu_eq : S1.nuWeightedIntegral id φ = ∫ ω, palmWindowSum S1 φ ω ∂S1.prob := rfl
    rw [hnu_eq]
    simp_rw [hpalm_decomp]
    exact integral_sub hint_pos_r hint_neg_r
  rw [hL, hR,
    hpalm_eq φ_pos hpos_cont hpos_nn hpos_B,
    hpalm_eq φ_neg hneg_cont hneg_nn hneg_B]

end Anderson3DGOE.Concrete
