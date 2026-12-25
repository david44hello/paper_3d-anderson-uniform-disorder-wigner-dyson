-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Concrete.Section6GapsBase
import Mathlib.Tactic

@[expose] public section

namespace Anderson3DGOE.Concrete

open scoped BigOperators ENNReal
open MeasureTheory

/-! #### 4. Core Convergence Lemma for Straddling Gap (`Corollary 1.2(b)`) -/

section StraddlingGrid

open Classical

private noncomputable def voidIndSet (S : Set ℝ) (a b : ℝ) : ℝ :=
  if S ∩ Set.Icc a b = ∅ then 1 else 0

private noncomputable def cellIndSet (S : Set ℝ) (h : ℝ) (i j : ℕ) : ℝ :=
  voidIndSet S (-((i : ℝ) * h)) ((j : ℝ) * h) -
  voidIndSet S (-(((i : ℝ) + 1) * h)) ((j : ℝ) * h) -
  voidIndSet S (-((i : ℝ) * h)) (((j : ℝ) + 1) * h) +
  voidIndSet S (-(((i : ℝ) + 1) * h)) (((j : ℝ) + 1) * h)

private noncomputable def straddlingValSet (S : Set ℝ) (missingVal : ℝ) : ℝ :=
  if (S ∩ Set.Iic 0).Nonempty ∧ (S ∩ Set.Ioi 0).Nonempty then
    sInf (S ∩ Set.Ioi 0) - sSup (S ∩ Set.Iic 0)
  else
    missingVal

private lemma straddlingValSet_eq_finset {ι : Type*} [Fintype ι] (pts : ι → ℝ) (missingVal : ℝ) :
    straddlingValSet (Set.range pts) missingVal = straddlingGap pts missingVal := by
  classical
  let Lfin : Finset ℝ := (Finset.univ.image pts).filter (fun x => x ≤ 0)
  let Rfin : Finset ℝ := (Finset.univ.image pts).filter (fun x => 0 < x)
  have hLset : (Lfin : Set ℝ) = Set.range pts ∩ Set.Iic 0 := by
    ext x; simp [Lfin]
  have hRset : (Rfin : Set ℝ) = Set.range pts ∩ Set.Ioi 0 := by
    ext x; simp [Rfin]
  unfold straddlingValSet straddlingGap
  have hiff : ((Set.range pts ∩ Set.Iic 0).Nonempty ∧ (Set.range pts ∩ Set.Ioi 0).Nonempty) ↔
      (Lfin.Nonempty ∧ Rfin.Nonempty) := by
    rw [← hLset, ← hRset, Finset.coe_nonempty, Finset.coe_nonempty]
  by_cases hne : Lfin.Nonempty ∧ Rfin.Nonempty
  · rw [if_pos (hiff.mpr hne), dif_pos hne]
    have hsSup : sSup (Set.range pts ∩ Set.Iic 0) = Lfin.max' hne.1 := by
      rw [← hLset]
      apply le_antisymm
      · exact csSup_le (Finset.coe_nonempty.mpr hne.1) fun x hx => Finset.le_max' Lfin x hx
      · exact le_csSup Lfin.finite_toSet.bddAbove (Finset.max'_mem Lfin hne.1)
    have hsInf : sInf (Set.range pts ∩ Set.Ioi 0) = Rfin.min' hne.2 := by
      rw [← hRset]
      apply le_antisymm
      · exact csInf_le Rfin.finite_toSet.bddBelow (Finset.min'_mem Rfin hne.2)
      · exact le_csInf (Finset.coe_nonempty.mpr hne.2) fun x hx => Finset.min'_le Rfin x hx
    rw [hsSup, hsInf]
  · rw [if_neg (fun h => hne (hiff.mp h)), dif_neg hne]

private lemma straddlingValSet_eq_S1 (S1 : ConcreteSine1) (ω : S1.Ω) (missingVal : ℝ) :
    straddlingValSet (S1.pts ω) missingVal = S1.straddlingGap ω missingVal := by
  unfold straddlingValSet ConcreteSine1.straddlingGap
  split_ifs <;> rfl

private lemma cellIndSet_eq_zero_of_left_empty {S : Set ℝ} {M : ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hM : 0 < M) (hL : S ∩ Set.Icc (-M) 0 = ∅)
    {i j : ℕ} (hi : i < K) :
    cellIndSet S (M / K) i j = 0 := by
  set h := M / K
  have hh : 0 < h := div_pos hM (by exact_mod_cast (Nat.pos_of_ne_zero (by omega : K ≠ 0)))
  have hi1_le : ((i : ℝ) + 1) * h ≤ M := by
    have h1 : (i : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hi
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : K ≠ 0))
    calc ((i : ℝ) + 1) * (M / K) ≤ (K : ℝ) * (M / K) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt hh)
      _ = M := mul_div_cancel₀ M (ne_of_gt hKpos)
  have heq : ∀ b : ℝ, 0 ≤ b →
      voidIndSet S (-((i : ℝ) * h)) b = voidIndSet S (-(((i : ℝ) + 1) * h)) b := by
    intro b hb
    unfold voidIndSet
    have hiff : S ∩ Set.Icc (-((i : ℝ) * h)) b = ∅ ↔ S ∩ Set.Icc (-(((i : ℝ) + 1) * h)) b = ∅ := by
      constructor
      · intro hempty
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
        intro hxS hxlo hxhi
        by_cases hx0 : x ≤ 0
        · have hxM : x ∈ S ∩ Set.Icc (-M) 0 := ⟨hxS, by linarith, hx0⟩
          rw [hL] at hxM; exact hxM
        · have hxI : x ∈ S ∩ Set.Icc (-((i : ℝ) * h)) b := ⟨hxS, by nlinarith [Nat.cast_nonneg (α := ℝ) i], hxhi⟩
          rw [hempty] at hxI; exact hxI
      · intro hempty
        rw [← Set.subset_empty_iff, ← hempty]
        exact Set.inter_subset_inter_right S (Set.Icc_subset_Icc (by linarith) le_rfl)
    simp only [hiff]
  unfold cellIndSet
  have h1 := heq ((j : ℝ) * h) (by positivity)
  have h2 := heq (((j : ℝ) + 1) * h) (by positivity)
  linarith

private lemma cellIndSet_eq_zero_of_right_empty {S : Set ℝ} {M : ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hM : 0 < M) (hR : S ∩ Set.Icc 0 M = ∅)
    {i j : ℕ} (hj : j < K) :
    cellIndSet S (M / K) i j = 0 := by
  set h := M / K
  have hh : 0 < h := div_pos hM (by exact_mod_cast (Nat.pos_of_ne_zero (by omega : K ≠ 0)))
  have hj1_le : ((j : ℝ) + 1) * h ≤ M := by
    have h1 : (j : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hj
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : K ≠ 0))
    calc ((j : ℝ) + 1) * (M / K) ≤ (K : ℝ) * (M / K) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt hh)
      _ = M := mul_div_cancel₀ M (ne_of_gt hKpos)
  have heq : ∀ a : ℝ, 0 ≤ a →
      voidIndSet S (-a) ((j : ℝ) * h) = voidIndSet S (-a) (((j : ℝ) + 1) * h) := by
    intro a ha
    unfold voidIndSet
    have hiff : S ∩ Set.Icc (-a) ((j : ℝ) * h) = ∅ ↔ S ∩ Set.Icc (-a) (((j : ℝ) + 1) * h) = ∅ := by
      constructor
      · intro hempty
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
        intro hxS hxlo hxhi
        by_cases hx0 : 0 ≤ x
        · have hxM : x ∈ S ∩ Set.Icc 0 M := ⟨hxS, hx0, by linarith⟩
          rw [hR] at hxM; exact hxM
        · have hxI : x ∈ S ∩ Set.Icc (-a) ((j : ℝ) * h) := ⟨hxS, hxlo, by nlinarith [Nat.cast_nonneg (α := ℝ) j]⟩
          rw [hempty] at hxI; exact hxI
      · intro hempty
        rw [← Set.subset_empty_iff, ← hempty]
        exact Set.inter_subset_inter_right S (Set.Icc_subset_Icc le_rfl (by linarith))
    simp only [hiff]
  unfold cellIndSet
  have h1 := heq ((i : ℝ) * h) (by positivity)
  have h2 := heq (((i : ℝ) + 1) * h) (by positivity)
  linarith

private lemma straddling_grid_approx_err
    (S : Set ℝ) (hfin : ∀ a b : ℝ, (S ∩ Set.Icc a b).Finite) (h0 : (0 : ℝ) ∉ S)
    (missingVal : ℝ) (φ : ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hφB : ∀ x, |φ x| ≤ B)
    (M : ℝ) (hM : 0 < M) (K : ℕ) (hK : 1 ≤ K) (η δ_uc : ℝ) (hη : 0 ≤ η)
    (h2h : 2 * (M / K) < δ_uc)
    (huc : ∀ s ∈ Set.Icc 0 (2 * M), ∀ t ∈ Set.Icc 0 (2 * M), |s - t| < δ_uc → |φ s - φ t| ≤ η) :
    |φ (straddlingValSet S missingVal) -
      ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
        φ ((i : ℝ) * (M / K) + (j : ℝ) * (M / K)) * cellIndSet S (M / K) i j| ≤
      η + B * (voidIndSet S (-M) 0 + voidIndSet S 0 M) := by
  set h := M / K
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : K ≠ 0))
  have hh : 0 < h := div_pos hM hKpos
  by_cases hL : S ∩ Set.Icc (-M) 0 = ∅
  · have hsum0 : (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
        φ ((i : ℝ) * h + (j : ℝ) * h) * cellIndSet S h i j) = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => ?_
      rw [cellIndSet_eq_zero_of_left_empty hK hM hL (Finset.mem_range.mp hi), mul_zero]
    rw [hsum0, sub_zero]
    have hvL : voidIndSet S (-M) 0 = 1 := if_pos hL
    have hvR : 0 ≤ voidIndSet S 0 M := by unfold voidIndSet; split_ifs <;> norm_num
    calc |φ (straddlingValSet S missingVal)| ≤ B := hφB _
      _ ≤ η + B * (1 + voidIndSet S 0 M) := by nlinarith
      _ = η + B * (voidIndSet S (-M) 0 + voidIndSet S 0 M) := by rw [hvL]
  · by_cases hR : S ∩ Set.Icc 0 M = ∅
    · have hsum0 : (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
          φ ((i : ℝ) * h + (j : ℝ) * h) * cellIndSet S h i j) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
        rw [cellIndSet_eq_zero_of_right_empty hK hM hR (Finset.mem_range.mp hj), mul_zero]
      rw [hsum0, sub_zero]
      have hvL : 0 ≤ voidIndSet S (-M) 0 := by unfold voidIndSet; split_ifs <;> norm_num
      have hvR : voidIndSet S 0 M = 1 := if_pos hR
      calc |φ (straddlingValSet S missingVal)| ≤ B := hφB _
        _ ≤ η + B * (voidIndSet S (-M) 0 + 1) := by nlinarith
        _ = η + B * (voidIndSet S (-M) 0 + voidIndSet S 0 M) := by rw [hvR]
    · have hLne : (S ∩ Set.Icc (-M) 0).Nonempty := Set.nonempty_iff_ne_empty.mpr hL
      have hRne0 : (S ∩ Set.Icc 0 M).Nonempty := Set.nonempty_iff_ne_empty.mpr hR
      have hRne : (S ∩ Set.Ioc 0 M).Nonempty := by
        obtain ⟨x, hxS, hx0, hxM⟩ := hRne0
        have hxne : x ≠ 0 := fun hxe => h0 (hxe ▸ hxS)
        exact ⟨x, hxS, lt_of_le_of_ne hx0 hxne.symm, hxM⟩
      have hLne' : (S ∩ Set.Iic 0).Nonempty := hLne.mono fun x hx => ⟨hx.1, hx.2.2⟩
      have hRne' : (S ∩ Set.Ioi 0).Nonempty := hRne.mono fun x hx => ⟨hx.1, hx.2.1⟩
      set U := -sSup (S ∩ Set.Iic 0)
      set V := sInf (S ∩ Set.Ioi 0)
      have hval : straddlingValSet S missingVal = U + V := by
        unfold straddlingValSet
        rw [if_pos ⟨hLne', hRne'⟩]
        simp only [U, V]; ring
      -- Show 0 < U ≤ M and 0 < V ≤ M
      have hU_pos : 0 < U := by
        have := (straddling_survival_iff_void S hfin h0 M hM hLne hRne 0 0 le_rfl le_rfl).mpr
          (by ext x; simp only [neg_zero, Set.Icc_self, Set.mem_inter_iff, Set.mem_singleton_iff,
                Set.mem_empty_iff_false, iff_false, not_and]; rintro hx rfl; exact h0 hx)
        exact this.1
      have hV_pos : 0 < V := by
        have := (straddling_survival_iff_void S hfin h0 M hM hLne hRne 0 0 le_rfl le_rfl).mpr
          (by ext x; simp only [neg_zero, Set.Icc_self, Set.mem_inter_iff, Set.mem_singleton_iff,
                Set.mem_empty_iff_false, iff_false, not_and]; rintro hx rfl; exact h0 hx)
        exact this.2
      have hU_le : U ≤ M := by
        obtain ⟨x, hxS, hxlo, hxhi⟩ := hLne
        have hle : x ≤ sSup (S ∩ Set.Iic 0) :=
          le_csSup ⟨0, fun y hy => hy.2⟩ ⟨hxS, hxhi⟩
        simp only [U]; linarith
      have hV_le : V ≤ M := by
        obtain ⟨x, hxS, hxlo, hxhi⟩ := hRne
        have hle : sInf (S ∩ Set.Ioi 0) ≤ x :=
          csInf_le ⟨0, fun y hy => le_of_lt hy.2⟩ ⟨hxS, hxlo⟩
        simp only [V]; linarith
      -- Rewrite cellIndSet via rect_indicator_eq_survival_diff + straddling_survival_iff_void!
      have hcell : ∀ i j : ℕ, cellIndSet S h i j =
          if (i : ℝ) * h < U ∧ U ≤ ((i : ℝ) + 1) * h ∧
             (j : ℝ) * h < V ∧ V ≤ ((j : ℝ) + 1) * h
          then (1 : ℝ) else 0 := by
        intro i j
        have hu : (i : ℝ) * h ≤ ((i : ℝ) + 1) * h := by nlinarith
        have hv : (j : ℝ) * h ≤ ((j : ℝ) + 1) * h := by nlinarith
        rw [rect_indicator_eq_survival_diff _ _ _ _ U V hu hv]
        unfold cellIndSet voidIndSet
        have h1 := straddling_survival_iff_void S hfin h0 M hM hLne hRne ((i : ℝ) * h) ((j : ℝ) * h) (by positivity) (by positivity)
        have h2 := straddling_survival_iff_void S hfin h0 M hM hLne hRne (((i : ℝ) + 1) * h) ((j : ℝ) * h) (by positivity) (by positivity)
        have h3 := straddling_survival_iff_void S hfin h0 M hM hLne hRne ((i : ℝ) * h) (((j : ℝ) + 1) * h) (by positivity) (by positivity)
        have h4 := straddling_survival_iff_void S hfin h0 M hM hLne hRne (((i : ℝ) + 1) * h) (((j : ℝ) + 1) * h) (by positivity) (by positivity)
        simp only [gt_iff_lt] at h1 h2 h3 h4
        simp only [U, V, h1, h2, h3, h4]
      -- Find the unique (i₀, j₀) ∈ range K × range K containing (U, V)!
      let i₀ : ℕ := ⌈U / h⌉₊ - 1
      let j₀ : ℕ := ⌈V / h⌉₊ - 1
      have hceilU_pos : 1 ≤ ⌈U / h⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hU_pos hh)).ne'
      have hceilV_pos : 1 ≤ ⌈V / h⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hV_pos hh)).ne'
      have hi₀_lt : i₀ < K := by
        have hle : U / h ≤ (K : ℝ) := by
          rw [div_le_iff₀ hh]
          have : (K : ℝ) * h = M := mul_div_cancel₀ M (ne_of_gt hKpos)
          linarith
        have hc : ⌈U / h⌉₊ ≤ K := Nat.ceil_le.mpr hle
        omega
      have hj₀_lt : j₀ < K := by
        have hle : V / h ≤ (K : ℝ) := by
          rw [div_le_iff₀ hh]
          have : (K : ℝ) * h = M := mul_div_cancel₀ M (ne_of_gt hKpos)
          linarith
        have hc : ⌈V / h⌉₊ ≤ K := Nat.ceil_le.mpr hle
        omega
      have hi₀_cast : (i₀ : ℝ) + 1 = (⌈U / h⌉₊ : ℝ) := by
        have : ((⌈U / h⌉₊ - 1 : ℕ) : ℝ) = (⌈U / h⌉₊ : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) hceilU_pos
        dsimp [i₀]; linarith
      have hj₀_cast : (j₀ : ℝ) + 1 = (⌈V / h⌉₊ : ℝ) := by
        have : ((⌈V / h⌉₊ - 1 : ℕ) : ℝ) = (⌈V / h⌉₊ : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) hceilV_pos
        dsimp [j₀]; linarith
      have hU_in : (i₀ : ℝ) * h < U ∧ U ≤ ((i₀ : ℝ) + 1) * h := by
        constructor
        · have hlt := Nat.ceil_lt_add_one (le_of_lt (div_pos hU_pos hh))
          have : (i₀ : ℝ) < U / h := by linarith
          exact (lt_div_iff₀ hh).mp this
        · rw [hi₀_cast]
          exact (div_le_iff₀ hh).mp (Nat.le_ceil (U / h))
      have hV_in : (j₀ : ℝ) * h < V ∧ V ≤ ((j₀ : ℝ) + 1) * h := by
        constructor
        · have hlt := Nat.ceil_lt_add_one (le_of_lt (div_pos hV_pos hh))
          have : (j₀ : ℝ) < V / h := by linarith
          exact (lt_div_iff₀ hh).mp this
        · rw [hj₀_cast]
          exact (div_le_iff₀ hh).mp (Nat.le_ceil (V / h))
      have hsum_eq : (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
          φ ((i : ℝ) * h + (j : ℝ) * h) * cellIndSet S h i j) =
          φ ((i₀ : ℝ) * h + (j₀ : ℝ) * h) := by
        rw [Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single j₀]
          · rw [hcell i₀ j₀, if_pos ⟨hU_in.1, hU_in.2, hV_in.1, hV_in.2⟩, mul_one]
          · intro j _ hjne
            rw [hcell i₀ j, if_neg, mul_zero]
            rintro ⟨_, _, hj1, hj2⟩
            rcases lt_or_gt_of_ne hjne with hlt | hgt
            · have : (j : ℝ) + 1 ≤ (j₀ : ℝ) := by exact_mod_cast hlt
              have : ((j : ℝ) + 1) * h ≤ (j₀ : ℝ) * h := mul_le_mul_of_nonneg_right this (le_of_lt hh)
              linarith [hV_in.1]
            · have : (j₀ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
              have : ((j₀ : ℝ) + 1) * h ≤ (j : ℝ) * h := mul_le_mul_of_nonneg_right this (le_of_lt hh)
              linarith [hV_in.2]
          · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr hj₀_lt))
        · intro i _ hine
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hcell i j, if_neg, mul_zero]
          rintro ⟨hi1, hi2, _, _⟩
          rcases lt_or_gt_of_ne hine with hlt | hgt
          · have : (i : ℝ) + 1 ≤ (i₀ : ℝ) := by exact_mod_cast hlt
            have : ((i : ℝ) + 1) * h ≤ (i₀ : ℝ) * h := mul_le_mul_of_nonneg_right this (le_of_lt hh)
            linarith [hU_in.1]
          · have : (i₀ : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
            have : ((i₀ : ℝ) + 1) * h ≤ (i : ℝ) * h := mul_le_mul_of_nonneg_right this (le_of_lt hh)
            linarith [hU_in.2]
        · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr hi₀_lt))
      rw [hval, hsum_eq]
      have hs_mem : U + V ∈ Set.Icc 0 (2 * M) := ⟨by linarith, by linarith⟩
      have ht_mem : (i₀ : ℝ) * h + (j₀ : ℝ) * h ∈ Set.Icc 0 (2 * M) :=
        ⟨by positivity, by linarith [hU_in.1, hV_in.1]⟩
      have hdist : |(U + V) - ((i₀ : ℝ) * h + (j₀ : ℝ) * h)| < δ_uc := by
        have hnonneg : 0 ≤ (U + V) - ((i₀ : ℝ) * h + (j₀ : ℝ) * h) := by linarith [hU_in.1, hV_in.1]
        rw [abs_of_nonneg hnonneg]
        linarith [hU_in.2, hV_in.2]
      have hphi_err : |φ (U + V) - φ ((i₀ : ℝ) * h + (j₀ : ℝ) * h)| ≤ η :=
        huc (U + V) hs_mem ((i₀ : ℝ) * h + (j₀ : ℝ) * h) ht_mem hdist
      have hv1 : 0 ≤ voidIndSet S (-M) 0 := by unfold voidIndSet; split_ifs <;> norm_num
      have hv2 : 0 ≤ voidIndSet S 0 M := by unfold voidIndSet; split_ifs <;> norm_num
      nlinarith

end StraddlingGrid

set_option maxHeartbeats 800000 in
theorem straddlingGap_tendsto_of_vague
    (P31 : Prop31Concrete) (S1 : ConcreteSine1)
    (lam E missingVal : ℝ) (φ : ℝ → ℝ)
    (hlam0 : 0 < lam) (hlam : lam < P31.lam₀) (hE : E ∈ I3 P31.e₂)
    (hrho : 0 < P31.rho lam E)
    (hvague : VagueConvViaLaplace (concreteUnifLaplace lam E (P31.rho lam E)) S1.laplace)
    (hφ : IsBoundedCont φ) :
    TendstoAtTopReal
      (concreteUnifStraddlingGap lam E (P31.rho lam E) missingVal φ)
      (∫ ω, φ (S1.straddlingGap ω missingVal) ∂S1.prob) := by
  classical
  set rhoE := P31.rho lam E
  obtain ⟨B₀, hφB₀⟩ := hφ.2
  let B : ℝ := max 0 B₀
  have hB0 : 0 ≤ B := le_max_left _ _
  have hφB : ∀ x, |φ x| ≤ B := fun x => le_trans (hφB₀ x) (le_max_right _ _)
  have hB1_pos : 0 < B + 1 := by linarith
  intro ε hε
  -- Step 1: Choose M ≥ 1 so S1 left + right tail void probabilities < ε / (16 (B + 1))
  obtain ⟨M, hM1, hS1_tail⟩ :=
    S1_exists_large_M_left_right_void S1 (ε / (16 * (B + 1))) (by positivity)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  -- Step 2: Uniform continuity of φ on [0, 2M]
  have huc_on : UniformContinuousOn φ (Set.Icc 0 (2 * M)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ.1.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc_on
  obtain ⟨δ_uc, hδ_pos, huc_raw⟩ := huc_on (ε / 6) (by linarith)
  have huc : ∀ s ∈ Set.Icc 0 (2 * M), ∀ t ∈ Set.Icc 0 (2 * M),
      |s - t| < δ_uc → |φ s - φ t| ≤ ε / 6 := fun s hs t ht hst =>
    le_of_lt (by simpa only [Real.dist_eq] using huc_raw s hs t ht (by simpa only [Real.dist_eq] using hst))
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * M / δ_uc)
  let K : ℕ := max 1 K₀
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : K ≠ 0))
  have h2h : 2 * (M / K) < δ_uc := by
    have hKgt : 2 * M / δ_uc < (K : ℝ) := lt_of_lt_of_le hK₀ (by exact_mod_cast le_max_right 1 K₀)
    have h1 : 2 * M < (K : ℝ) * δ_uc := (div_lt_iff₀ hδ_pos).mp hKgt
    calc 2 * (M / K) = (2 * M) / (K : ℝ) := by ring
      _ < ((K : ℝ) * δ_uc) / (K : ℝ) := div_lt_div_of_pos_right h1 hKpos
      _ = δ_uc := mul_div_cancel_left₀ δ_uc (ne_of_gt hKpos)
  set h := M / K
  have hh_pos : 0 < h := div_pos hM_pos hKpos
  -- Helper: interval void indicator expectation = measure.toReal for both S1 and uniformProductLaw
  let pS1 (a b : ℝ) (hab : a ≤ b) : ℝ :=
    (S1.prob {ω | S1.count ω (BoundedInterval.mkIcc a b hab) = 0}).toReal
  let pUnif (a b : ℝ) (hab : a ≤ b) (L : ℕ) : ℝ :=
    if hL : L = 0 then 0 else
      haveI : NeZero L := ⟨hL⟩
      (uniformProductLaw L lam {V | unfoldedMinorCount L Finset.univ E rhoE
        (BoundedInterval.mkIcc a b hab) V = 0}).toReal
  have hp_conv : ∀ (a b : ℝ) (hab : a ≤ b), TendstoAtTopReal (pUnif a b hab) (pS1 a b hab) :=
    fun a b hab => void_prob_tendsto P31 S1 lam E hlam0 hlam hE hvague a b hab
  -- Define expected grid sum for S1 and uniformProductLaw
  let cellExpS1 (i j : ℕ) : ℝ :=
    pS1 (-((i : ℝ) * h)) ((j : ℝ) * h) (by nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]) -
    pS1 (-(((i : ℝ) + 1) * h)) ((j : ℝ) * h) (by nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]) -
    pS1 (-((i : ℝ) * h)) (((j : ℝ) + 1) * h) (by nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]) +
    pS1 (-(((i : ℝ) + 1) * h)) (((j : ℝ) + 1) * h) (by nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j])
  let cellExpUnif (i j L : ℕ) : ℝ :=
    pUnif (-((i : ℝ) * h)) ((j : ℝ) * h) (by nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]) L -
    pUnif (-(((i : ℝ) + 1) * h)) ((j : ℝ) * h) (by nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]) L -
    pUnif (-((i : ℝ) * h)) (((j : ℝ) + 1) * h) (by nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]) L +
    pUnif (-(((i : ℝ) + 1) * h)) (((j : ℝ) + 1) * h) (by nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]) L
  let gridExpS1 : ℝ :=
    ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, φ ((i : ℝ) * h + (j : ℝ) * h) * cellExpS1 i j
  let gridExpUnif (L : ℕ) : ℝ :=
    ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, φ ((i : ℝ) * h + (j : ℝ) * h) * cellExpUnif i j L
  -- Step 3: gridExpUnif L → gridExpS1 by void_prob_tendsto!
  have hgrid_conv : TendstoAtTopReal gridExpUnif gridExpS1 := by
    refine tendstoAtTopReal_finset_sum (Finset.range K) _ _ fun i _ => ?_
    refine tendstoAtTopReal_finset_sum (Finset.range K) _ _ fun j _ => ?_
    refine tendstoAtTopReal_const_mul _ ?_
    exact tendstoAtTopReal_add
      (tendstoAtTopReal_sub
        (tendstoAtTopReal_sub (hp_conv _ _ _) (hp_conv _ _ _))
        (hp_conv _ _ _))
      (hp_conv _ _ _)
  -- Step 4: Bound |𝔼_{S1}[φ(straddlingGap)] - gridExpS1| < ε / 3
  have hInt_void_S1 : ∀ (a b : ℝ) (hab : a ≤ b),
      Integrable (fun ω => voidIndSet (S1.pts ω) a b) S1.prob ∧
      (∫ ω, voidIndSet (S1.pts ω) a b ∂S1.prob) = pS1 a b hab := by
    intro a b hab
    have hset : MeasurableSet {ω | S1.count ω (BoundedInterval.mkIcc a b hab) = 0} := by
      have hm := S1.measurable_count (BoundedInterval.mkIcc a b hab)
      have : {ω | S1.count ω (BoundedInterval.mkIcc a b hab) = 0} =
          (fun ω => (S1.count ω (BoundedInterval.mkIcc a b hab) : ℝ)) ⁻¹' {0} := by
        ext ω; simp [ConcreteSine1.count]
      rw [this]; exact hm (measurableSet_singleton 0)
    have hfun : (fun ω => voidIndSet (S1.pts ω) a b) =
        Set.indicator {ω | S1.count ω (BoundedInterval.mkIcc a b hab) = 0} (fun _ => (1 : ℝ)) := by
      ext ω
      simp only [voidIndSet, Set.indicator, Set.mem_setOf_eq, S1_count_eq_zero_iff_disjoint, mkIcc_toSet]
    rw [hfun]
    refine ⟨(integrable_const (1 : ℝ)).indicator hset, ?_⟩
    rw [integral_indicator_const _ hset, smul_eq_mul, mul_one, Measure.real_def]
  have hInt_cell_S1 : ∀ i j : ℕ,
      Integrable (fun ω => cellIndSet (S1.pts ω) h i j) S1.prob ∧
      (∫ ω, cellIndSet (S1.pts ω) h i j ∂S1.prob) = cellExpS1 i j := by
    intro i j
    have h1 := hInt_void_S1 (-((i : ℝ) * h)) ((j : ℝ) * h) (by nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j])
    have h2 := hInt_void_S1 (-(((i : ℝ) + 1) * h)) ((j : ℝ) * h) (by nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j])
    have h3 := hInt_void_S1 (-((i : ℝ) * h)) (((j : ℝ) + 1) * h) (by nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j])
    have h4 := hInt_void_S1 (-(((i : ℝ) + 1) * h)) (((j : ℝ) + 1) * h) (by nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j])
    have h12 : Integrable (fun ω => voidIndSet (S1.pts ω) (-((i : ℝ) * h)) ((j : ℝ) * h) -
        voidIndSet (S1.pts ω) (-(((i : ℝ) + 1) * h)) ((j : ℝ) * h)) S1.prob := h1.1.sub h2.1
    have h123 : Integrable (fun ω => (voidIndSet (S1.pts ω) (-((i : ℝ) * h)) ((j : ℝ) * h) -
        voidIndSet (S1.pts ω) (-(((i : ℝ) + 1) * h)) ((j : ℝ) * h)) -
        voidIndSet (S1.pts ω) (-((i : ℝ) * h)) (((j : ℝ) + 1) * h)) S1.prob := h12.sub h3.1
    refine ⟨h123.add h4.1, ?_⟩
    show (∫ ω, ((voidIndSet (S1.pts ω) (-((i : ℝ) * h)) ((j : ℝ) * h) -
      voidIndSet (S1.pts ω) (-(((i : ℝ) + 1) * h)) ((j : ℝ) * h)) -
      voidIndSet (S1.pts ω) (-((i : ℝ) * h)) (((j : ℝ) + 1) * h)) +
      voidIndSet (S1.pts ω) (-(((i : ℝ) + 1) * h)) (((j : ℝ) + 1) * h) ∂S1.prob) = cellExpS1 i j
    rw [integral_add h123 h4.1, integral_sub h12 h3.1, integral_sub h1.1 h2.1, h1.2, h2.2, h3.2, h4.2]
  have hInt_grid_S1 : Integrable
      (fun ω => ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
        φ ((i : ℝ) * h + (j : ℝ) * h) * cellIndSet (S1.pts ω) h i j) S1.prob :=
    integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
      (hInt_cell_S1 i j).1.const_mul _
  have hEq_grid_S1 : (∫ ω, (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
        φ ((i : ℝ) * h + (j : ℝ) * h) * cellIndSet (S1.pts ω) h i j) ∂S1.prob) = gridExpS1 := by
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => (hInt_cell_S1 i j).1.const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ fun j _ => (hInt_cell_S1 i j).1.const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, (hInt_cell_S1 i j).2]
  have hInt_strad_S1 : Integrable (fun ω => φ (S1.straddlingGap ω missingVal)) S1.prob := by
    have hmeas : AEMeasurable (fun ω => S1.straddlingGap ω missingVal) S1.prob := by
      have hg0 := S1.aemeasurable_gapAt 0 missingVal
      refine hg0.congr (Filter.Eventually.of_forall fun ω => ?_)
      have hsh := S1.gapAt_eq_straddlingGap_shift 0 missingVal ω
      -- shift 0 translates pts by -0 = id!
      have hpts0 : S1.pts (S1.shift 0 ω) = S1.pts ω := by
        rw [S1.shift_pts]; simp
      dsimp only
      rw [hsh, ← straddlingValSet_eq_S1, ← straddlingValSet_eq_S1, hpts0]
    exact Integrable.of_bound (hφ.1.measurable.comp_aemeasurable hmeas).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hφB _)
  have hS1_err : |(∫ ω, φ (S1.straddlingGap ω missingVal) ∂S1.prob) - gridExpS1| < ε / 3 := by
    rw [← hEq_grid_S1, ← integral_sub hInt_strad_S1 hInt_grid_S1]
    have hL_int := hInt_void_S1 (-M) 0 (by linarith)
    have hR_int := hInt_void_S1 0 M (by linarith)
    have hLR_int : Integrable (fun ω => voidIndSet (S1.pts ω) (-M) 0 + voidIndSet (S1.pts ω) 0 M) S1.prob :=
      hL_int.1.add hR_int.1
    have hBLR_int : Integrable (fun ω => B * (voidIndSet (S1.pts ω) (-M) 0 + voidIndSet (S1.pts ω) 0 M)) S1.prob :=
      hLR_int.const_mul B
    have hrhs_int : Integrable (fun ω => ε / 6 + B * (voidIndSet (S1.pts ω) (-M) 0 + voidIndSet (S1.pts ω) 0 M)) S1.prob :=
      (integrable_const _).add hBLR_int
    have hle1 : |∫ ω, (φ (S1.straddlingGap ω missingVal) -
        ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
          φ ((i : ℝ) * h + (j : ℝ) * h) * cellIndSet (S1.pts ω) h i j) ∂S1.prob| ≤
        ∫ ω, |φ (S1.straddlingGap ω missingVal) -
          ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
            φ ((i : ℝ) * h + (j : ℝ) * h) * cellIndSet (S1.pts ω) h i j| ∂S1.prob :=
      abs_integral_le_integral_abs
    have hle2 : (∫ ω, |φ (S1.straddlingGap ω missingVal) -
          ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
            φ ((i : ℝ) * h + (j : ℝ) * h) * cellIndSet (S1.pts ω) h i j| ∂S1.prob) ≤
        ∫ ω, (ε / 6 + B * (voidIndSet (S1.pts ω) (-M) 0 + voidIndSet (S1.pts ω) 0 M)) ∂S1.prob := by
      refine integral_mono_ae (hInt_strad_S1.sub hInt_grid_S1).abs hrhs_int ?_
      filter_upwards [ae_notMem_pts_S1 S1 0] with ω hω0
      have hfin : ∀ a b : ℝ, (S1.pts ω ∩ Set.Icc a b).Finite := fun a b => by
        by_cases hab : a ≤ b
        · simpa only [mkIcc_toSet] using S1.pts_finite ω (BoundedInterval.mkIcc a b hab)
        · simp [Set.Icc_eq_empty hab]
      rw [← straddlingValSet_eq_S1]
      exact straddling_grid_approx_err (S1.pts ω) hfin hω0 missingVal φ B hB0 hφB M hM_pos K hK1
        (ε / 6) δ_uc (by linarith) h2h huc
    have hrhs_val : (∫ ω, (ε / 6 + B * (voidIndSet (S1.pts ω) (-M) 0 + voidIndSet (S1.pts ω) 0 M)) ∂S1.prob) =
        ε / 6 + B * (pS1 (-M) 0 (by linarith) + pS1 0 M (by linarith)) := by
      rw [integral_add (integrable_const _) hBLR_int,
        integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
        integral_const_mul, integral_add hL_int.1 hR_int.1, hL_int.2, hR_int.2]
    have hB_tail : B * (pS1 (-M) 0 (by linarith) + pS1 0 M (by linarith)) < ε / 16 := by
      have hnn : 0 ≤ pS1 (-M) 0 (by linarith) + pS1 0 M (by linarith) := by positivity
      calc B * (pS1 (-M) 0 (by linarith) + pS1 0 M (by linarith))
          ≤ (B + 1) * (pS1 (-M) 0 (by linarith) + pS1 0 M (by linarith)) :=
            mul_le_mul_of_nonneg_right (by linarith) hnn
        _ < (B + 1) * (ε / (16 * (B + 1))) := mul_lt_mul_of_pos_left hS1_tail hB1_pos
        _ = ε / 16 := by field_simp
    linarith
  -- Step 5: Pick L₀ large enough for valid scale, tail probs, and gridExpUnif close to gridExpS1
  obtain ⟨L_scale, hL_scale⟩ := eventually_hasValidComparisonScale lam hlam0
  obtain ⟨L_tL, hL_tL⟩ := hp_conv (-M) 0 (by linarith) (ε / (32 * (B + 1))) (by positivity)
  obtain ⟨L_tR, hL_tR⟩ := hp_conv 0 M (by linarith) (ε / (32 * (B + 1))) (by positivity)
  obtain ⟨L_grid, hL_grid⟩ := hgrid_conv (ε / 3) (by linarith)
  refine ⟨max 1 (max L_scale (max L_tL (max L_tR L_grid))), fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hL0 : L ≠ 0 := by omega
  haveI : NeZero L := ⟨hL0⟩
  haveI : IsProbabilityMeasure (uniformProductLaw L lam) :=
    isProbabilityMeasure_uniformProductLaw L lam hlam0
  have hscale : HasValidComparisonScale L lam :=
    hL_scale L (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL)
  have htL_err := hL_tL L (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL)
  have htR_err := hL_tR L (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL)
  have hgrid_err := hL_grid L (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL)
  -- Bound |concreteUnifStraddlingGap L - gridExpUnif L| < ε / 3
  have hInt_void_U : ∀ (a b : ℝ) (hab : a ≤ b),
      Integrable (fun V => voidIndSet (Set.range (unfoldedEigenvalues L E rhoE V)) a b) (uniformProductLaw L lam) ∧
      (∫ V, voidIndSet (Set.range (unfoldedEigenvalues L E rhoE V)) a b ∂(uniformProductLaw L lam)) = pUnif a b hab L := by
    intro a b hab
    have hset : MeasurableSet {V | unfoldedMinorCount L Finset.univ E rhoE (BoundedInterval.mkIcc a b hab) V = 0} :=
      measurableSet_unif_count_eq L E rhoE hrho _ 0
    have hfun : (fun V => voidIndSet (Set.range (unfoldedEigenvalues L E rhoE V)) a b) =
        Set.indicator {V | unfoldedMinorCount L Finset.univ E rhoE (BoundedInterval.mkIcc a b hab) V = 0} (fun _ => (1 : ℝ)) := by
      ext V
      have hiff : Set.range (unfoldedEigenvalues L E rhoE V) ∩ Set.Icc a b = ∅ ↔
          unfoldedMinorCount L Finset.univ E rhoE (BoundedInterval.mkIcc a b hab) V = 0 := by
        rw [unif_count_eq_zero_iff_image_disjoint, mkIcc_toSet]
        constructor
        · intro hempty i hi
          have hmem : unfoldedEigenvalues L E rhoE V i ∈ Set.range (unfoldedEigenvalues L E rhoE V) ∩ Set.Icc a b :=
            ⟨⟨i, rfl⟩, hi⟩
          rw [hempty] at hmem; exact hmem
        · intro hall
          ext x
          simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false, not_and]
          rintro ⟨i, rfl⟩ hi
          exact hall i hi
      simp only [voidIndSet, Set.indicator, Set.mem_setOf_eq, hiff]
    rw [hfun]
    refine ⟨(integrable_const (1 : ℝ)).indicator hset, ?_⟩
    rw [integral_indicator_const _ hset, smul_eq_mul, mul_one, Measure.real_def]
    simp only [pUnif, dif_neg hL0]
  have hInt_cell_U : ∀ i j : ℕ,
      Integrable (fun V => cellIndSet (Set.range (unfoldedEigenvalues L E rhoE V)) h i j) (uniformProductLaw L lam) ∧
      (∫ V, cellIndSet (Set.range (unfoldedEigenvalues L E rhoE V)) h i j ∂(uniformProductLaw L lam)) = cellExpUnif i j L := by
    intro i j
    have h1 := hInt_void_U (-((i : ℝ) * h)) ((j : ℝ) * h) (by nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j])
    have h2 := hInt_void_U (-(((i : ℝ) + 1) * h)) ((j : ℝ) * h) (by nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j])
    have h3 := hInt_void_U (-((i : ℝ) * h)) (((j : ℝ) + 1) * h) (by nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j])
    have h4 := hInt_void_U (-(((i : ℝ) + 1) * h)) (((j : ℝ) + 1) * h) (by nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j])
    have h12 : Integrable (fun V => voidIndSet (Set.range (unfoldedEigenvalues L E rhoE V)) (-((i : ℝ) * h)) ((j : ℝ) * h) -
        voidIndSet (Set.range (unfoldedEigenvalues L E rhoE V)) (-(((i : ℝ) + 1) * h)) ((j : ℝ) * h)) (uniformProductLaw L lam) :=
      h1.1.sub h2.1
    have h123 : Integrable (fun V => (voidIndSet (Set.range (unfoldedEigenvalues L E rhoE V)) (-((i : ℝ) * h)) ((j : ℝ) * h) -
        voidIndSet (Set.range (unfoldedEigenvalues L E rhoE V)) (-(((i : ℝ) + 1) * h)) ((j : ℝ) * h)) -
        voidIndSet (Set.range (unfoldedEigenvalues L E rhoE V)) (-((i : ℝ) * h)) (((j : ℝ) + 1) * h)) (uniformProductLaw L lam) :=
      h12.sub h3.1
    refine ⟨h123.add h4.1, ?_⟩
    show (∫ V, ((voidIndSet (Set.range (unfoldedEigenvalues L E rhoE V)) (-((i : ℝ) * h)) ((j : ℝ) * h) -
      voidIndSet (Set.range (unfoldedEigenvalues L E rhoE V)) (-(((i : ℝ) + 1) * h)) ((j : ℝ) * h)) -
      voidIndSet (Set.range (unfoldedEigenvalues L E rhoE V)) (-((i : ℝ) * h)) (((j : ℝ) + 1) * h)) +
      voidIndSet (Set.range (unfoldedEigenvalues L E rhoE V)) (-(((i : ℝ) + 1) * h)) (((j : ℝ) + 1) * h)
      ∂(uniformProductLaw L lam)) = cellExpUnif i j L
    rw [integral_add h123 h4.1, integral_sub h12 h3.1, integral_sub h1.1 h2.1, h1.2, h2.2, h3.2, h4.2]
  have hInt_grid_U : Integrable
      (fun V => ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
        φ ((i : ℝ) * h + (j : ℝ) * h) * cellIndSet (Set.range (unfoldedEigenvalues L E rhoE V)) h i j)
      (uniformProductLaw L lam) :=
    integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
      (hInt_cell_U i j).1.const_mul _
  have hEq_grid_U : (∫ V, (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
        φ ((i : ℝ) * h + (j : ℝ) * h) * cellIndSet (Set.range (unfoldedEigenvalues L E rhoE V)) h i j)
      ∂(uniformProductLaw L lam)) = gridExpUnif L := by
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => (hInt_cell_U i j).1.const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ fun j _ => (hInt_cell_U i j).1.const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, (hInt_cell_U i j).2]
  have hInt_strad_U : Integrable
      (fun V => φ (straddlingGap (unfoldedEigenvalues L E rhoE V) missingVal))
      (uniformProductLaw L lam) :=
    Integrable.of_bound
      (hφ.1.measurable.comp_aemeasurable
        (aemeasurable_unif_straddlingGap L lam E rhoE missingVal hlam0 hscale hrho)).aestronglyMeasurable
      B (Filter.Eventually.of_forall fun V => by rw [Real.norm_eq_abs]; exact hφB _)
  have hU_err : |concreteUnifStraddlingGap lam E rhoE missingVal φ L - gridExpUnif L| < ε / 3 := by
    simp only [concreteUnifStraddlingGap, dif_neg hL0, concreteExpectedStraddlingGap]
    rw [← hEq_grid_U, ← integral_sub hInt_strad_U hInt_grid_U]
    have hL_int := hInt_void_U (-M) 0 (by linarith)
    have hR_int := hInt_void_U 0 M (by linarith)
    have hLR_int : Integrable (fun V => voidIndSet (Set.range (unfoldedEigenvalues L E rhoE V)) (-M) 0 +
        voidIndSet (Set.range (unfoldedEigenvalues L E rhoE V)) 0 M) (uniformProductLaw L lam) :=
      hL_int.1.add hR_int.1
    have hBLR_int : Integrable (fun V => B * (voidIndSet (Set.range (unfoldedEigenvalues L E rhoE V)) (-M) 0 +
        voidIndSet (Set.range (unfoldedEigenvalues L E rhoE V)) 0 M)) (uniformProductLaw L lam) :=
      hLR_int.const_mul B
    have hrhs_int : Integrable (fun V => ε / 6 + B * (voidIndSet (Set.range (unfoldedEigenvalues L E rhoE V)) (-M) 0 +
        voidIndSet (Set.range (unfoldedEigenvalues L E rhoE V)) 0 M)) (uniformProductLaw L lam) :=
      (integrable_const _).add hBLR_int
    have hle1 := abs_integral_le_integral_abs (μ := uniformProductLaw L lam)
      (f := fun V => φ (straddlingGap (unfoldedEigenvalues L E rhoE V) missingVal) -
        ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
          φ ((i : ℝ) * h + (j : ℝ) * h) * cellIndSet (Set.range (unfoldedEigenvalues L E rhoE V)) h i j)
    have hle2 : (∫ V, |φ (straddlingGap (unfoldedEigenvalues L E rhoE V) missingVal) -
          ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
            φ ((i : ℝ) * h + (j : ℝ) * h) * cellIndSet (Set.range (unfoldedEigenvalues L E rhoE V)) h i j|
          ∂(uniformProductLaw L lam)) ≤
        ∫ V, (ε / 6 + B * (voidIndSet (Set.range (unfoldedEigenvalues L E rhoE V)) (-M) 0 +
          voidIndSet (Set.range (unfoldedEigenvalues L E rhoE V)) 0 M)) ∂(uniformProductLaw L lam) := by
      refine integral_mono_ae (hInt_strad_U.sub hInt_grid_U).abs hrhs_int ?_
      filter_upwards [ae_notMem_pts_unif L lam E rhoE hlam0 hscale hrho 0] with V hV0
      rw [← straddlingValSet_eq_finset]
      have h0 : (0 : ℝ) ∉ Set.range (unfoldedEigenvalues L E rhoE V) := by
        rintro ⟨i, hi⟩; exact hV0 i hi
      have hfin : ∀ a b : ℝ, (Set.range (unfoldedEigenvalues L E rhoE V) ∩ Set.Icc a b).Finite :=
        fun a b => (Set.finite_range _).subset Set.inter_subset_left
      exact straddling_grid_approx_err _ hfin h0 missingVal φ B hB0 hφB M hM_pos K hK1
        (ε / 6) δ_uc (by linarith) h2h huc
    have hrhs_val : (∫ V, (ε / 6 + B * (voidIndSet (Set.range (unfoldedEigenvalues L E rhoE V)) (-M) 0 +
          voidIndSet (Set.range (unfoldedEigenvalues L E rhoE V)) 0 M)) ∂(uniformProductLaw L lam)) =
        ε / 6 + B * (pUnif (-M) 0 (by linarith) L + pUnif 0 M (by linarith) L) := by
      rw [integral_add (integrable_const _) hBLR_int,
        integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
        integral_const_mul, integral_add hL_int.1 hR_int.1, hL_int.2, hR_int.2]
    set pL : ℝ := pUnif (-M) 0 (by linarith) L
    set pR : ℝ := pUnif 0 M (by linarith) L
    have htail_U_lt : pL + pR < ε / (8 * (B + 1)) := by
      have h1 : pL - pS1 (-M) 0 (by linarith) < ε / (32 * (B + 1)) := (abs_lt.mp htL_err).2
      have h2 : pR - pS1 0 M (by linarith) < ε / (32 * (B + 1)) := (abs_lt.mp htR_err).2
      have hS1_sum : pS1 (-M) 0 (by linarith) + pS1 0 M (by linarith) < ε / (16 * (B + 1)) := hS1_tail
      have hB1_ne : B + 1 ≠ 0 := ne_of_gt hB1_pos
      have heq : ε / (16 * (B + 1)) + ε / (32 * (B + 1)) + ε / (32 * (B + 1)) = ε / (8 * (B + 1)) := by
        field_simp [hB1_ne]; ring
      linarith
    have hpL_nn : 0 ≤ pL := by dsimp only [pL, pUnif]; rw [dif_neg hL0]; exact ENNReal.toReal_nonneg
    have hpR_nn : 0 ≤ pR := by dsimp only [pR, pUnif]; rw [dif_neg hL0]; exact ENNReal.toReal_nonneg
    have hB_tail : B * (pL + pR) < ε / 8 := by
      have hnn : 0 ≤ pL + pR := add_nonneg hpL_nn hpR_nn
      calc B * (pL + pR)
          ≤ (B + 1) * (pL + pR) := mul_le_mul_of_nonneg_right (by linarith) hnn
        _ < (B + 1) * (ε / (8 * (B + 1))) := mul_lt_mul_of_pos_left htail_U_lt hB1_pos
        _ = ε / 8 := by field_simp
    linarith
  -- Step 6: Triangle inequality!
  have htri : concreteUnifStraddlingGap lam E rhoE missingVal φ L -
      (∫ ω, φ (S1.straddlingGap ω missingVal) ∂S1.prob) =
      (concreteUnifStraddlingGap lam E rhoE missingVal φ L - gridExpUnif L) +
      ((gridExpUnif L - gridExpS1) +
        (gridExpS1 - (∫ ω, φ (S1.straddlingGap ω missingVal) ∂S1.prob))) := by ring
  rw [htri]
  have h1 := abs_add_le (concreteUnifStraddlingGap lam E rhoE missingVal φ L - gridExpUnif L)
    ((gridExpUnif L - gridExpS1) + (gridExpS1 - (∫ ω, φ (S1.straddlingGap ω missingVal) ∂S1.prob)))
  have h2 := abs_add_le (gridExpUnif L - gridExpS1)
    (gridExpS1 - (∫ ω, φ (S1.straddlingGap ω missingVal) ∂S1.prob))
  rw [abs_sub_comm] at hS1_err
  linarith

end Anderson3DGOE.Concrete
