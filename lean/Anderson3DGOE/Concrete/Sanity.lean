-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Concrete.StageInterfaces
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

@[expose] public section

namespace Anderson3DGOE.Concrete

open scoped BigOperators ENNReal
open MeasureTheory

/-! ### Non-Vacuous Consistency Witness for `ConcreteSine1` and `ExternalRMTInputs`

We instantiate `ConcreteSine1` concretely with the stationary randomly shifted integer lattice
`Ξ(ω) = ℤ + fract(ω)` on `(ℝ, volume.restrict [0, 1))`, proving every field (local finiteness,
measurability of interval counts, measure-preserving shifts, unit intensity, bi-infiniteness, and
uniform falling-factorial moment bounds with `C_S1 = 2`) from Mathlib alone, and we deduce
non-vacuity of `ExternalRMTInputs`.
-/

def latticePts (ω : ℝ) : Set ℝ :=
  {x : ℝ | ∃ n : ℤ, x = (n : ℝ) + Int.fract ω}

noncomputable def latticeRange (J : BoundedInterval) : Finset ℤ :=
  Finset.Icc (⌊J.a⌋ - 1) (⌈J.b⌉ + 1)

private lemma measurable_int_fract : Measurable (Int.fract : ℝ → ℝ) := by
  have hcast : Measurable (fun x : ℝ => ((⌊x⌋ : ℤ) : ℝ)) :=
    (Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
      ((Int.floor_mono (R := ℝ)).measurable)
  have heq : (Int.fract : ℝ → ℝ) = fun x => x - ((⌊x⌋ : ℤ) : ℝ) := by
    ext x; rfl
  rw [heq]
  exact measurable_id.sub hcast

private lemma boundedInterval_mem_bounds {J : BoundedInterval} {x : ℝ} (hx : x ∈ J.toSet) :
    J.a ≤ x ∧ x ≤ J.b := by
  simp only [BoundedInterval.toSet, Set.mem_setOf_eq] at hx
  constructor
  · have h1 := hx.1
    cases hl : J.leftClosed <;> simp [hl] at h1 <;> linarith
  · have h2 := hx.2
    cases hr : J.rightClosed <;> simp [hr] at h2 <;> linarith

private lemma boundedInterval_measurableSet (J : BoundedInterval) :
    MeasurableSet J.toSet := by
  have h1 : MeasurableSet {x : ℝ | if J.leftClosed then J.a ≤ x else J.a < x} := by
    cases J.leftClosed
    · exact measurableSet_Ioi
    · exact measurableSet_Ici
  have h2 : MeasurableSet {x : ℝ | if J.rightClosed then x ≤ J.b else x < J.b} := by
    cases J.rightClosed
    · exact measurableSet_Iio
    · exact measurableSet_Iic
  exact h1.inter h2

private lemma volume_boundedInterval (J : BoundedInterval) :
    volume J.toSet = ENNReal.ofReal J.length := by
  have hsub1 : Set.Ioo J.a J.b ⊆ J.toSet := by
    intro x hx
    simp only [BoundedInterval.toSet, Set.mem_setOf_eq]
    constructor
    · cases J.leftClosed <;> simp [hx.1, le_of_lt hx.1]
    · cases J.rightClosed <;> simp [hx.2, le_of_lt hx.2]
  have hsub2 : J.toSet ⊆ Set.Icc J.a J.b := fun x hx => boundedInterval_mem_bounds hx
  have hle1 : volume (Set.Ioo J.a J.b) ≤ volume J.toSet := measure_mono hsub1
  have hle2 : volume J.toSet ≤ volume (Set.Icc J.a J.b) := measure_mono hsub2
  rw [Real.volume_Ioo] at hle1
  rw [Real.volume_Icc] at hle2
  exact le_antisymm hle2 hle1

lemma latticePts_finite (ω : ℝ) (J : BoundedInterval) :
    (latticePts ω ∩ J.toSet).Finite := by
  refine ((latticeRange J).finite_toSet.image (fun n : ℤ => (n : ℝ) + Int.fract ω)).subset ?_
  rintro x ⟨⟨n, rfl⟩, hxJ⟩
  refine ⟨n, ?_, rfl⟩
  have ⟨h1, h2⟩ := boundedInterval_mem_bounds hxJ
  have hf0 : 0 ≤ Int.fract ω := Int.fract_nonneg ω
  have hf1 : Int.fract ω < 1 := Int.fract_lt_one ω
  simp only [latticeRange, Finset.mem_coe, Finset.mem_Icc]
  constructor
  · have hfloor : (⌊J.a⌋ : ℝ) ≤ J.a := Int.floor_le J.a
    have hlt : ((⌊J.a⌋ - 1 : ℤ) : ℝ) < (n : ℝ) := by push_cast; linarith
    exact_mod_cast le_of_lt hlt
  · have hceil : J.b ≤ (⌈J.b⌉ : ℝ) := Int.le_ceil J.b
    have hle : (n : ℝ) ≤ ((⌈J.b⌉ + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast hle

private lemma latticePts_card_eq_sum (ω : ℝ) (J : BoundedInterval) :
    ((latticePts_finite ω J).toFinset.card : ℝ) =
      ∑ n ∈ latticeRange J,
        letI := Classical.dec ((n : ℝ) + Int.fract ω ∈ J.toSet)
        if (n : ℝ) + Int.fract ω ∈ J.toSet then (1 : ℝ) else 0 := by
  classical
  let f : ℤ → ℝ := fun n => (n : ℝ) + Int.fract ω
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have : (m : ℝ) = (n : ℝ) := add_right_cancel hmn
    exact_mod_cast this
  have hfin : (latticePts_finite ω J).toFinset =
      ((latticeRange J).filter (fun n : ℤ => f n ∈ J.toSet)).image f := by
    ext x
    simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨n, rfl⟩, hxJ⟩
      refine ⟨n, ⟨?_, hxJ⟩, rfl⟩
      have ⟨h1, h2⟩ := boundedInterval_mem_bounds hxJ
      have hf0 : 0 ≤ Int.fract ω := Int.fract_nonneg ω
      have hf1 : Int.fract ω < 1 := Int.fract_lt_one ω
      simp only [latticeRange, Finset.mem_Icc]
      constructor
      · have hfloor : (⌊J.a⌋ : ℝ) ≤ J.a := Int.floor_le J.a
        have hlt : ((⌊J.a⌋ - 1 : ℤ) : ℝ) < (n : ℝ) := by push_cast; linarith
        exact_mod_cast le_of_lt hlt
      · have hceil : J.b ≤ (⌈J.b⌉ : ℝ) := Int.le_ceil J.b
        have hle : (n : ℝ) ≤ ((⌈J.b⌉ + 1 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast hle
    · rintro ⟨n, ⟨_, hxJ⟩, rfl⟩
      exact ⟨⟨n, rfl⟩, hxJ⟩
  rw [hfin, Finset.card_image_of_injective _ hf_inj]
  simpa only [f] using (Finset.sum_boole (s := latticeRange J) (p := fun n : ℤ => f n ∈ J.toSet)).symm

lemma lattice_shift_measurePreserving (a : ℝ) :
    MeasurePreserving (fun ω : ℝ => Int.fract (ω - a))
      (volume.restrict (Set.Ico (0 : ℝ) 1)) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  set t : ℝ := Int.fract a
  have ht0 : 0 ≤ t := Int.fract_nonneg a
  have ht1 : t < 1 := Int.fract_lt_one a
  have hmeas : Measurable (fun ω : ℝ => Int.fract (ω - a)) :=
    measurable_int_fract.comp (measurable_id.sub_const a)
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs), Measure.restrict_apply hs]
  have hsplit : Set.Ico (0 : ℝ) 1 = Set.Ico (0 : ℝ) t ∪ Set.Ico t 1 :=
    (Set.Ico_union_Ico_eq_Ico ht0 (le_of_lt ht1)).symm
  have hdisj : Disjoint (Set.Ico (0 : ℝ) t) (Set.Ico t 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_le.mpr h1.2 h2.1
  have hsplit' : Set.Ico (0 : ℝ) 1 = Set.Ico (0 : ℝ) (1 - t) ∪ Set.Ico (1 - t) 1 :=
    (Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith)).symm
  have hdisj' : Disjoint (Set.Ico (0 : ℝ) (1 - t)) (Set.Ico (1 - t) 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_le.mpr h1.2 h2.1
  have hpre1 : (fun ω : ℝ => Int.fract (ω - a)) ⁻¹' s ∩ Set.Ico (0 : ℝ) t =
      (fun ω : ℝ => ω + (1 - t)) ⁻¹' (s ∩ Set.Ico (1 - t) 1) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    constructor
    · rintro ⟨hωs, h0, hlt⟩
      have hfr : Int.fract (ω - a) = ω + (1 - t) := by
        have h1 : ω - a = (ω + (1 - t)) + (-(⌊a⌋ + 1) : ℤ) := by
          have ha : a = (⌊a⌋ : ℝ) + t := by simp [t, Int.floor_add_fract]
          push_cast; linarith
        rw [h1, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      rw [hfr] at hωs
      exact ⟨hωs, by linarith, by linarith⟩
    · rintro ⟨hωs, h1, h2⟩
      have hfr : Int.fract (ω - a) = ω + (1 - t) := by
        have h1' : ω - a = (ω + (1 - t)) + (-(⌊a⌋ + 1) : ℤ) := by
          have ha : a = (⌊a⌋ : ℝ) + t := by simp [t, Int.floor_add_fract]
          push_cast; linarith
        rw [h1', Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      exact ⟨by rwa [hfr], by linarith, by linarith⟩
  have hpre2 : (fun ω : ℝ => Int.fract (ω - a)) ⁻¹' s ∩ Set.Ico t 1 =
      (fun ω : ℝ => ω + (-t)) ⁻¹' (s ∩ Set.Ico (0 : ℝ) (1 - t)) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
    constructor
    · rintro ⟨hωs, hle, hlt⟩
      have hfr : Int.fract (ω - a) = ω + (-t) := by
        have h1 : ω - a = (ω + (-t)) + (-⌊a⌋ : ℤ) := by
          have ha : a = (⌊a⌋ : ℝ) + t := by simp [t, Int.floor_add_fract]
          push_cast; linarith
        rw [h1, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      rw [hfr] at hωs
      exact ⟨hωs, by linarith, by linarith⟩
    · rintro ⟨hωs, h1, h2⟩
      have hfr : Int.fract (ω - a) = ω + (-t) := by
        have h1' : ω - a = (ω + (-t)) + (-⌊a⌋ : ℤ) := by
          have ha : a = (⌊a⌋ : ℝ) + t := by simp [t, Int.floor_add_fract]
          push_cast; linarith
        rw [h1', Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      exact ⟨by rwa [hfr], by linarith, by linarith⟩
  calc
    volume ((fun ω : ℝ => Int.fract (ω - a)) ⁻¹' s ∩ Set.Ico (0 : ℝ) 1)
        = volume (((fun ω : ℝ => Int.fract (ω - a)) ⁻¹' s ∩ Set.Ico (0 : ℝ) t) ∪
            ((fun ω : ℝ => Int.fract (ω - a)) ⁻¹' s ∩ Set.Ico t 1)) := by
          rw [hsplit, Set.inter_union_distrib_left]
    _ = volume ((fun ω : ℝ => Int.fract (ω - a)) ⁻¹' s ∩ Set.Ico (0 : ℝ) t) +
        volume ((fun ω : ℝ => Int.fract (ω - a)) ⁻¹' s ∩ Set.Ico t 1) :=
          measure_union (hdisj.mono Set.inter_subset_right Set.inter_subset_right)
            ((hmeas hs).inter measurableSet_Ico)
    _ = volume ((fun ω : ℝ => ω + (1 - t)) ⁻¹' (s ∩ Set.Ico (1 - t) 1)) +
        volume ((fun ω : ℝ => ω + (-t)) ⁻¹' (s ∩ Set.Ico (0 : ℝ) (1 - t))) := by
          rw [hpre1, hpre2]
    _ = volume (s ∩ Set.Ico (1 - t) 1) + volume (s ∩ Set.Ico (0 : ℝ) (1 - t)) := by
          rw [measure_preimage_add_right, measure_preimage_add_right]
    _ = volume (s ∩ Set.Ico (0 : ℝ) (1 - t)) + volume (s ∩ Set.Ico (1 - t) 1) := add_comm _ _
    _ = volume ((s ∩ Set.Ico (0 : ℝ) (1 - t)) ∪ (s ∩ Set.Ico (1 - t) 1)) :=
          (measure_union (hdisj'.mono Set.inter_subset_right Set.inter_subset_right)
            (hs.inter measurableSet_Ico)).symm
    _ = volume (s ∩ Set.Ico (0 : ℝ) 1) := by
          rw [hsplit', Set.inter_union_distrib_left]

lemma lattice_unit_intensity (J : BoundedInterval) :
    (∫ ω, ((latticePts_finite ω J).toFinset.card : ℝ)
      ∂(volume.restrict (Set.Ico (0 : ℝ) 1))) = J.length := by
  classical
  have hcongr : ∀ ω : ℝ, ((latticePts_finite ω J).toFinset.card : ℝ) =
      ∑ n ∈ latticeRange J, if (n : ℝ) + Int.fract ω ∈ J.toSet then (1 : ℝ) else 0 := fun ω => by
    simpa using latticePts_card_eq_sum ω J
  simp_rw [hcongr]
  have hint : ∀ n ∈ latticeRange J,
      Integrable (fun ω : ℝ => if (n : ℝ) + Int.fract ω ∈ J.toSet then (1 : ℝ) else 0)
        (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
    intro n _
    have hset : MeasurableSet {ω : ℝ | (n : ℝ) + Int.fract ω ∈ J.toSet} :=
      (measurable_const.add measurable_int_fract) (boundedInterval_measurableSet J)
    have : (fun ω : ℝ => if (n : ℝ) + Int.fract ω ∈ J.toSet then (1 : ℝ) else 0) =
        Set.indicator {ω : ℝ | (n : ℝ) + Int.fract ω ∈ J.toSet} (fun _ => (1 : ℝ)) := by
      ext ω; simp [Set.indicator]
    rw [this]
    haveI : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
      ⟨by simp [Real.volume_Ico]⟩
    exact (integrable_const (1 : ℝ)).indicator hset
  rw [integral_finset_sum _ hint]
  have hterm : ∀ n ∈ latticeRange J,
      (∫ ω, (if (n : ℝ) + Int.fract ω ∈ J.toSet then (1 : ℝ) else 0)
        ∂(volume.restrict (Set.Ico (0 : ℝ) 1))) =
      (volume (J.toSet ∩ Set.Ico (n : ℝ) ((n : ℝ) + 1))).toReal := by
    intro n _
    have hset : MeasurableSet {ω : ℝ | (n : ℝ) + Int.fract ω ∈ J.toSet} :=
      (measurable_const.add measurable_int_fract) (boundedInterval_measurableSet J)
    have hrew : (fun ω : ℝ => if (n : ℝ) + Int.fract ω ∈ J.toSet then (1 : ℝ) else 0) =
        Set.indicator {ω : ℝ | (n : ℝ) + Int.fract ω ∈ J.toSet} (fun _ => (1 : ℝ)) := by
      ext ω; simp [Set.indicator]
    rw [hrew, integral_indicator_const _ hset, smul_eq_mul, mul_one, Measure.real_def,
      Measure.restrict_apply hset]
    have hpre : {ω : ℝ | (n : ℝ) + Int.fract ω ∈ J.toSet} ∩ Set.Ico (0 : ℝ) 1 =
        (fun ω : ℝ => (n : ℝ) + ω) ⁻¹' (J.toSet ∩ Set.Ico (n : ℝ) ((n : ℝ) + 1)) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ico]
      constructor
      · rintro ⟨hmem, h0, h1⟩
        rw [Int.fract_eq_self.mpr ⟨h0, h1⟩] at hmem
        exact ⟨hmem, by linarith, by linarith⟩
      · rintro ⟨hmem, h0, h1⟩
        have h0' : 0 ≤ ω := by linarith
        have h1' : ω < 1 := by linarith
        rw [Int.fract_eq_self.mpr ⟨h0', h1'⟩]
        exact ⟨hmem, h0', h1'⟩
    rw [hpre, measure_preimage_add]
  rw [Finset.sum_congr rfl hterm]
  have hfin_ne : ∀ n ∈ latticeRange J,
      volume (J.toSet ∩ Set.Ico (n : ℝ) ((n : ℝ) + 1)) ≠ ⊤ := fun n _ =>
    ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by rw [Real.volume_Ico]; simp))
  rw [← ENNReal.toReal_sum hfin_ne]
  have hdisj : Set.PairwiseDisjoint (↑(latticeRange J) : Set ℤ)
      (fun n : ℤ => J.toSet ∩ Set.Ico (n : ℝ) ((n : ℝ) + 1)) := by
    intro m _ n _ hmn
    refine Disjoint.mono Set.inter_subset_right Set.inter_subset_right ?_
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have hm : ⌊x⌋ = m := Int.floor_eq_iff.mpr hx1
    have hn : ⌊x⌋ = n := Int.floor_eq_iff.mpr hx2
    exact hmn (hm.symm.trans hn)
  rw [← measure_biUnion_finset hdisj (fun n _ => (boundedInterval_measurableSet J).inter measurableSet_Ico)]
  have hunion : (⋃ n ∈ latticeRange J, J.toSet ∩ Set.Ico (n : ℝ) ((n : ℝ) + 1)) = J.toSet := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ico, exists_prop]
    constructor
    · rintro ⟨_, _, hxJ, _⟩; exact hxJ
    · intro hxJ
      refine ⟨⌊x⌋, ?_, hxJ, Int.floor_le x, Int.lt_floor_add_one x⟩
      have ⟨h1, h2⟩ := boundedInterval_mem_bounds hxJ
      simp only [latticeRange, Finset.mem_Icc]
      constructor
      · have hfl : (⌊J.a⌋ : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast Int.floor_mono h1
        have : ⌊J.a⌋ ≤ ⌊x⌋ := by exact_mod_cast hfl
        omega
      · have hfl : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
        have hce : J.b ≤ (⌈J.b⌉ : ℝ) := Int.le_ceil J.b
        have : (⌊x⌋ : ℝ) ≤ (⌈J.b⌉ : ℝ) := le_trans hfl (le_trans h2 hce)
        have : ⌊x⌋ ≤ ⌈J.b⌉ := by exact_mod_cast this
        omega
  rw [hunion, volume_boundedInterval, ENNReal.toReal_ofReal (show 0 ≤ J.length from sub_nonneg.mpr J.hab)]

private lemma lattice_card_le (ω : ℝ) (J : BoundedInterval) :
    ((latticePts_finite ω J).toFinset.card : ℝ) ≤ J.length + 1 := by
  by_cases hne : (latticePts_finite ω J).toFinset.Nonempty
  · let S := (latticePts_finite ω J).toFinset
    let xmin := S.min' hne
    let xmax := S.max' hne
    have hmin_mem : xmin ∈ S := Finset.min'_mem S hne
    have hmax_mem : xmax ∈ S := Finset.max'_mem S hne
    have hmin_J : xmin ∈ J.toSet := ((Set.Finite.mem_toFinset _).mp hmin_mem).2
    have hmax_J : xmax ∈ J.toSet := ((Set.Finite.mem_toFinset _).mp hmax_mem).2
    obtain ⟨n_min, hn_min⟩ := ((Set.Finite.mem_toFinset _).mp hmin_mem).1
    obtain ⟨n_max, hn_max⟩ := ((Set.Finite.mem_toFinset _).mp hmax_mem).1
    have hsub : S ⊆ (Finset.Icc n_min n_max).image (fun n : ℤ => (n : ℝ) + Int.fract ω) := by
      intro x hx
      obtain ⟨⟨n, rfl⟩, _⟩ := (Set.Finite.mem_toFinset _).mp hx
      refine Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · have hle : xmin ≤ (n : ℝ) + Int.fract ω := Finset.min'_le S _ hx
        rw [hn_min] at hle
        exact_mod_cast (by linarith : (n_min : ℝ) ≤ (n : ℝ))
      · have hle : (n : ℝ) + Int.fract ω ≤ xmax := Finset.le_max' S _ hx
        rw [hn_max] at hle
        exact_mod_cast (by linarith : (n : ℝ) ≤ (n_max : ℝ))
    have hcard_le : S.card ≤ (Finset.Icc n_min n_max).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_image_le
    have hmn : n_min ≤ n_max := by
      have : xmin ≤ xmax := Finset.min'_le S xmax hmax_mem
      rw [hn_min, hn_max] at this
      exact_mod_cast (by linarith : (n_min : ℝ) ≤ (n_max : ℝ))
    have hIcc_card : ((Finset.Icc n_min n_max).card : ℝ) = (n_max : ℝ) - (n_min : ℝ) + 1 := by
      rw [Int.card_Icc]
      have h0 : 0 ≤ n_max + 1 - n_min := by omega
      have htoNat : ((n_max + 1 - n_min).toNat : ℤ) = n_max + 1 - n_min := Int.toNat_of_nonneg h0
      have hcast : (((n_max + 1 - n_min).toNat : ℕ) : ℝ) = ((n_max + 1 - n_min : ℤ) : ℝ) := by
        exact_mod_cast htoNat
      rw [hcast]; push_cast; ring
    have hdiff : (n_max : ℝ) - (n_min : ℝ) ≤ J.length := by
      have h1 := (boundedInterval_mem_bounds hmin_J).1
      have h2 := (boundedInterval_mem_bounds hmax_J).2
      rw [hn_min] at h1
      rw [hn_max] at h2
      simp only [BoundedInterval.length]
      linarith
    have hS : (S.card : ℝ) ≤ ((Finset.Icc n_min n_max).card : ℝ) := by exact_mod_cast hcard_le
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp only [Finset.card_empty, Nat.cast_zero, BoundedInterval.length]
    linarith [sub_nonneg.mpr J.hab]

private lemma lattice_card_le_one_of_lt_one (ω : ℝ) (J : BoundedInterval) (hJ : J.length < 1) :
    (latticePts_finite ω J).toFinset.card ≤ 1 := by
  have hle : ((latticePts_finite ω J).toFinset.card : ℝ) < 2 := by
    linarith [lattice_card_le ω J]
  have hnat : (latticePts_finite ω J).toFinset.card < 2 := by exact_mod_cast hle
  omega

/-- Concrete non-vacuous witness of `ConcreteSine1`: the stationary randomly shifted integer
lattice `Ξ(ω) = ℤ + fract(ω)` on `(ℝ, volume.restrict [0, 1))` with `C_S1 = 2`. -/
noncomputable def shiftedLatticeSine1 : ConcreteSine1 where
  Ω := ℝ
  instMeas := inferInstance
  prob := volume.restrict (Set.Ico (0 : ℝ) 1)
  instProb := ⟨by simp [Real.volume_Ico]⟩
  pts := latticePts
  pts_finite := latticePts_finite
  measurable_count := fun J => by
    classical
    have hfun : (fun ω : ℝ => ((latticePts_finite ω J).toFinset.card : ℝ)) =
        fun ω => ∑ n ∈ latticeRange J, if (n : ℝ) + Int.fract ω ∈ J.toSet then (1 : ℝ) else 0 := by
      ext ω; simpa using latticePts_card_eq_sum ω J
    rw [hfun]
    refine Finset.measurable_sum _ fun n _ => ?_
    exact Measurable.ite
      ((measurable_const.add measurable_int_fract) (boundedInterval_measurableSet J))
      measurable_const measurable_const
  shift := fun a ω => Int.fract (ω - a)
  shift_measurePreserving := lattice_shift_measurePreserving
  shift_pts := fun a ω => by
    ext x
    simp only [latticePts, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨((n - ⌊ω - a⌋ + ⌊ω⌋ : ℤ) : ℝ) + Int.fract ω, ⟨n - ⌊ω - a⌋ + ⌊ω⌋, rfl⟩, ?_⟩
      have h1 : ω - a = (⌊ω - a⌋ : ℝ) + Int.fract (ω - a) := (Int.floor_add_fract _).symm
      have h2 : ω = (⌊ω⌋ : ℝ) + Int.fract ω := (Int.floor_add_fract _).symm
      rw [Int.fract_fract]
      push_cast
      linarith
    · rintro ⟨y, ⟨m, rfl⟩, rfl⟩
      refine ⟨m - ⌊ω⌋ + ⌊ω - a⌋, ?_⟩
      have h1 : ω - a = (⌊ω - a⌋ : ℝ) + Int.fract (ω - a) := (Int.floor_add_fract _).symm
      have h2 : ω = (⌊ω⌋ : ℝ) + Int.fract ω := (Int.floor_add_fract _).symm
      rw [Int.fract_fract]
      push_cast
      linarith
  unit_intensity := lattice_unit_intensity
  ae_biinfinite := Filter.Eventually.of_forall fun ω M => by
    refine ⟨⟨((⌊M⌋ + 1 : ℤ) : ℝ) + Int.fract ω, ⟨⌊M⌋ + 1, rfl⟩, ?_⟩,
            ⟨((⌊-M⌋ - 1 : ℤ) : ℝ) + Int.fract ω, ⟨⌊-M⌋ - 1, rfl⟩, ?_⟩⟩
    · simp only [Set.mem_Ioi]
      have := Int.lt_floor_add_one M
      have := Int.fract_nonneg ω
      push_cast; linarith
    · simp only [Set.mem_Iic]
      have := Int.floor_le (-M)
      have := Int.fract_lt_one ω
      push_cast; linarith
  C_S1 := 2
  hC_S1_pos := by norm_num
  factorial_bound := fun J k hk => by
    classical
    haveI : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
      ⟨by simp [Real.volume_Ico]⟩
    have hmeas : Measurable (fun ω : ℝ =>
        (fallingFactorial (latticePts_finite ω J).toFinset.card k : ℝ)) := by
      have hcnt : Measurable (fun ω : ℝ => (latticePts_finite ω J).toFinset.card) := by
        have hreal : Measurable (fun ω : ℝ => ((latticePts_finite ω J).toFinset.card : ℝ)) := by
          have hfun : (fun ω : ℝ => ((latticePts_finite ω J).toFinset.card : ℝ)) =
              fun ω => ∑ n ∈ latticeRange J, if (n : ℝ) + Int.fract ω ∈ J.toSet then (1 : ℝ) else 0 := by
            ext ω; simpa using latticePts_card_eq_sum ω J
          rw [hfun]
          exact Finset.measurable_sum _ fun n _ =>
            Measurable.ite ((measurable_const.add measurable_int_fract) (boundedInterval_measurableSet J))
              measurable_const measurable_const
        intro s _
        have : (fun ω : ℝ => (latticePts_finite ω J).toFinset.card) ⁻¹' s =
            (fun ω : ℝ => ((latticePts_finite ω J).toFinset.card : ℝ)) ⁻¹' ((Nat.cast : ℕ → ℝ) '' s) := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_image, Nat.cast_inj, exists_eq_right]
        rw [this]
        exact hreal ((Set.to_countable s).image _).measurableSet
      exact (Measurable.of_discrete (f := fun m : ℕ => (fallingFactorial m k : ℝ))).comp hcnt
    have hff_le : ∀ m : ℕ, (fallingFactorial m k : ℝ) ≤ (m : ℝ) ^ k := fun m => by
      exact_mod_cast Nat.descFactorial_le_pow m k
    have hInt : Integrable
        (fun ω : ℝ => (fallingFactorial (latticePts_finite ω J).toFinset.card k : ℝ))
        (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
      refine Integrable.of_bound hmeas.aestronglyMeasurable ((J.length + 1) ^ k)
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact le_trans (hff_le _) (pow_le_pow_left₀ (Nat.cast_nonneg _) (lattice_card_le ω J) k)
    refine ⟨hInt, ?_⟩
    by_cases hJ1 : J.length < 1
    · by_cases hk1 : k = 1
      · subst hk1
        have hff1 : ∀ m : ℕ, fallingFactorial m 1 = m := fun m => by simp [fallingFactorial]
        simp_rw [hff1, pow_one]
        rw [lattice_unit_intensity J]
        have hnn : 0 ≤ J.length := sub_nonneg.mpr J.hab
        linarith
      · have hk2 : 2 ≤ k := by omega
        have hzero : ∀ ω : ℝ, (fallingFactorial (latticePts_finite ω J).toFinset.card k : ℝ) = 0 := by
          intro ω
          have hc := lattice_card_le_one_of_lt_one ω J hJ1
          have hff0 : fallingFactorial (latticePts_finite ω J).toFinset.card k = 0 :=
            Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
          simp [hff0]
        simp_rw [hzero, integral_zero]
        have hnn : 0 ≤ J.length := sub_nonneg.mpr J.hab
        positivity
    · push_neg at hJ1
      have hbound : ∀ ω : ℝ,
          (fallingFactorial (latticePts_finite ω J).toFinset.card k : ℝ) ≤ (2 * J.length) ^ k := by
        intro ω
        refine le_trans (hff_le _) (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ k)
        linarith [lattice_card_le ω J]
      calc
        (∫ ω, (fallingFactorial (latticePts_finite ω J).toFinset.card k : ℝ)
            ∂(volume.restrict (Set.Ico (0 : ℝ) 1)))
            ≤ ∫ _ω, (2 * J.length) ^ k ∂(volume.restrict (Set.Ico (0 : ℝ) 1)) :=
          integral_mono hInt (integrable_const _) hbound
        _ = (2 * J.length) ^ k := by simp

/-- Non-vacuity witness for `ExternalRMTInputs`: any `ConcreteSine1` admits an `ExternalRMTInputs`. -/
noncomputable def trivialExternalRMT (S1 : ConcreteSine1) : ExternalRMTInputs S1 where
  lapGOE := fun _ f => S1.laplace f
  vv_apsss_goe_limit := fun f _ ε hε => ⟨0, fun _ _ => by simp [hε]⟩

/-- Joint non-vacuity of the external limiting process and GOE reference interfaces. -/
theorem external_interfaces_nonvacuous :
    Nonempty (Σ S1 : ConcreteSine1.{0}, ExternalRMTInputs S1) :=
  ⟨⟨shiftedLatticeSine1, trivialExternalRMT shiftedLatticeSine1⟩⟩

end Anderson3DGOE.Concrete
