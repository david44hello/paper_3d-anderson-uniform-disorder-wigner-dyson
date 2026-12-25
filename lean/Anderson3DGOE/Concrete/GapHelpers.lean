-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Defs.ConcreteModel
public import Anderson3DGOE.Defs.PointProcess
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

@[expose] public section

namespace Anderson3DGOE.Concrete

open scoped BigOperators ENNReal
open MeasureTheory

/-! ### Deterministic & Elementary Measure-Theoretic Helpers for Corollary 1.2 (`Section6Gaps`) -/

/-- Piecewise-linear bump function `f ∈ C_c^+(ℝ)` with `0 ≤ f ≤ M`, `f = M` on `[a, b]`,
and `f = 0` outside `(a - δ, b + δ)`. -/
noncomputable def bumpInterval (a b δ M : ℝ) (x : ℝ) : ℝ :=
  M * max 0 (min 1 (min ((x - (a - δ)) / δ) ((b + δ - x) / δ)))

theorem bumpInterval_props (a b δ M : ℝ) (hab : a ≤ b) (hδ : 0 < δ) (hM : 0 < M) :
    IsNonnegCompactCont (bumpInterval a b δ M) ∧
    (∀ x, 0 ≤ bumpInterval a b δ M x ∧ bumpInterval a b δ M x ≤ M) ∧
    (∀ x ∈ Set.Icc a b, bumpInterval a b δ M x = M) ∧
    (∀ x, x ∉ Set.Ioo (a - δ) (b + δ) → bumpInterval a b δ M x = 0) := by
  have hcont : Continuous (bumpInterval a b δ M) := by
    unfold bumpInterval
    exact continuous_const.mul (continuous_const.max (continuous_const.min
      (((continuous_id.sub continuous_const).div_const δ).min
       ((continuous_const.sub continuous_id).div_const δ))))
  have hbounds : ∀ x, 0 ≤ bumpInterval a b δ M x ∧ bumpInterval a b δ M x ≤ M := fun x => by
    unfold bumpInterval
    have h1 : 0 ≤ max 0 (min 1 (min ((x - (a - δ)) / δ) ((b + δ - x) / δ))) := le_max_left _ _
    have h2 : max 0 (min 1 (min ((x - (a - δ)) / δ) ((b + δ - x) / δ))) ≤ 1 :=
      max_le (by norm_num) (min_le_left _ _)
    exact ⟨mul_nonneg hM.le h1, by nlinarith⟩
  have heqM : ∀ x ∈ Set.Icc a b, bumpInterval a b δ M x = M := fun x hx => by
    unfold bumpInterval
    have h1 : 1 ≤ (x - (a - δ)) / δ := by rw [le_div_iff₀ hδ]; linarith [hx.1]
    have h2 : 1 ≤ (b + δ - x) / δ := by rw [le_div_iff₀ hδ]; linarith [hx.2]
    rw [min_eq_left (le_min h1 h2), max_eq_right (by norm_num), mul_one]
  have heq0 : ∀ x, x ∉ Set.Ioo (a - δ) (b + δ) → bumpInterval a b δ M x = 0 := fun x hx => by
    unfold bumpInterval
    have hor : x ≤ a - δ ∨ b + δ ≤ x := by
      by_contra hnot; push Not at hnot; exact hx hnot
    have hmin_le : min ((x - (a - δ)) / δ) ((b + δ - x) / δ) ≤ 0 := by
      rcases hor with h1 | h2
      · exact le_trans (min_le_left _ _) (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
      · exact le_trans (min_le_right _ _) (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
    rw [min_eq_right (le_trans hmin_le (by norm_num)), max_eq_left hmin_le, mul_zero]
  have hcs : HasCompactSupport (bumpInterval a b δ M) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a - δ) (b := b + δ)) fun x hx => ?_
    by_contra hnot
    exact hx (heq0 x fun hoo => hnot ⟨le_of_lt hoo.1, le_of_lt hoo.2⟩)
  exact ⟨⟨hcont, hcs, fun x => (hbounds x).1⟩, hbounds, heqM, heq0⟩

/-- One-function Laplace void-probability sandwich on any finite indexed point configuration `pts : ι → ℝ`. -/
theorem bumpInterval_sandwich_fintype {ι : Type*} [Fintype ι] [DecidableEq ι]
    (pts : ι → ℝ) (a b δ M : ℝ) (hab : a ≤ b) (hδ : 0 < δ) (hM : 0 < M) :
    let c_in := (Finset.univ.filter fun i : ι => pts i ∈ Set.Icc a b).card
    let c_left := (Finset.univ.filter fun i : ι => pts i ∈ Set.Ico (a - δ) a).card
    let c_right := (Finset.univ.filter fun i : ι => pts i ∈ Set.Ioc b (b + δ)).card
    Real.exp (-(∑ i : ι, bumpInterval a b δ M (pts i))) ≤
      (if c_in = 0 then (1 : ℝ) else 0) + Real.exp (-M) ∧
    (if c_in = 0 then (1 : ℝ) else 0) ≤
      Real.exp (-(∑ i : ι, bumpInterval a b δ M (pts i))) + (c_left : ℝ) + (c_right : ℝ) := by
  classical
  have hp := bumpInterval_props a b δ M hab hδ hM
  set c_in := (Finset.univ.filter fun i : ι => pts i ∈ Set.Icc a b).card
  set c_left := (Finset.univ.filter fun i : ι => pts i ∈ Set.Ico (a - δ) a).card
  set c_right := (Finset.univ.filter fun i : ι => pts i ∈ Set.Ioc b (b + δ)).card
  have hsum_nn : 0 ≤ ∑ i : ι, bumpInterval a b δ M (pts i) :=
    Finset.sum_nonneg fun i _ => (hp.2.1 _).1
  constructor
  · by_cases h0 : c_in = 0
    · simp only [h0, ↓reduceIte]
      have h1 : Real.exp (-(∑ i : ι, bumpInterval a b δ M (pts i))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      linarith [Real.exp_pos (-M)]
    · simp only [h0, ↓reduceIte, zero_add]
      have hne : (Finset.univ.filter fun i : ι => pts i ∈ Set.Icc a b).Nonempty :=
        Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      rcases hne with ⟨i₀, hi₀⟩
      have hi₀_mem : pts i₀ ∈ Set.Icc a b := (Finset.mem_filter.mp hi₀).2
      have hle : M ≤ ∑ i : ι, bumpInterval a b δ M (pts i) := by
        calc M = bumpInterval a b δ M (pts i₀) := (hp.2.2.1 _ hi₀_mem).symm
          _ ≤ ∑ i : ι, bumpInterval a b δ M (pts i) :=
              Finset.single_le_sum (fun i _ => (hp.2.1 _).1) (Finset.mem_univ i₀)
      exact Real.exp_le_exp.mpr (by linarith)
  · by_cases h0 : c_in = 0
    · simp only [h0, ↓reduceIte]
      by_cases hcol : c_left = 0 ∧ c_right = 0
      · have hall0 : ∀ i : ι, bumpInterval a b δ M (pts i) = 0 := fun i => by
          apply hp.2.2.2 (pts i)
          intro hoo
          by_cases h1 : pts i < a
          · have hmem : i ∈ Finset.univ.filter (fun i : ι => pts i ∈ Set.Ico (a - δ) a) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_of_lt hoo.1, h1⟩
            have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
            omega
          · push Not at h1
            by_cases h2 : pts i ≤ b
            · have hmem : i ∈ Finset.univ.filter (fun i : ι => pts i ∈ Set.Icc a b) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, h2⟩
              have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
              omega
            · push Not at h2
              have hmem : i ∈ Finset.univ.filter (fun i : ι => pts i ∈ Set.Ioc b (b + δ)) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2, le_of_lt hoo.2⟩
              have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
              omega
        simp only [hall0, Finset.sum_const_zero, neg_zero, Real.exp_zero]
        have h1 : (0 : ℝ) ≤ (c_left : ℝ) := Nat.cast_nonneg _
        have h2 : (0 : ℝ) ≤ (c_right : ℝ) := Nat.cast_nonneg _
        linarith
      · have hge1 : 1 ≤ c_left + c_right := by omega
        have hge1' : (1 : ℝ) ≤ (c_left : ℝ) + (c_right : ℝ) := by exact_mod_cast hge1
        linarith [Real.exp_pos (-(∑ i : ι, bumpInterval a b δ M (pts i)))]
    · simp only [h0, ↓reduceIte]
      have h1 : (0 : ℝ) ≤ (c_left : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ (c_right : ℝ) := Nat.cast_nonneg _
      linarith [Real.exp_pos (-(∑ i : ι, bumpInterval a b δ M (pts i)))]

/-- Same one-function Laplace void-probability sandwich for a finite point set `fin : Finset ℝ`. -/
theorem bumpInterval_sandwich_finset (fin : Finset ℝ) (a b δ M : ℝ)
    (hab : a ≤ b) (hδ : 0 < δ) (hM : 0 < M) :
    let c_in := (fin.filter fun x : ℝ => x ∈ Set.Icc a b).card
    let c_left := (fin.filter fun x : ℝ => x ∈ Set.Ico (a - δ) a).card
    let c_right := (fin.filter fun x : ℝ => x ∈ Set.Ioc b (b + δ)).card
    Real.exp (-(∑ x ∈ fin, bumpInterval a b δ M x)) ≤
      (if c_in = 0 then (1 : ℝ) else 0) + Real.exp (-M) ∧
    (if c_in = 0 then (1 : ℝ) else 0) ≤
      Real.exp (-(∑ x ∈ fin, bumpInterval a b δ M x)) + (c_left : ℝ) + (c_right : ℝ) := by
  classical
  have h := bumpInterval_sandwich_fintype (fun x : {x : ℝ // x ∈ fin} => x.1) a b δ M hab hδ hM
  have hsum : (∑ x : {x : ℝ // x ∈ fin}, bumpInterval a b δ M x.1) =
      ∑ x ∈ fin, bumpInterval a b δ M x := Finset.sum_coe_sort fin _
  have hcard : ∀ (p : ℝ → Prop) [DecidablePred p],
      (Finset.univ.filter fun x : {x : ℝ // x ∈ fin} => p x.1).card = (fin.filter p).card := by
    intro p _
    let e : {x : {x : ℝ // x ∈ fin} // p x.1} ≃ {x : ℝ // x ∈ fin.filter p} :=
      { toFun := fun ⟨⟨x, hx⟩, hp⟩ => ⟨x, Finset.mem_filter.mpr ⟨hx, hp⟩⟩
        invFun := fun ⟨x, hx⟩ => ⟨⟨x, (Finset.mem_filter.mp hx).1⟩, (Finset.mem_filter.mp hx).2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_coe]
  dsimp only at h
  rw [hsum] at h
  have hc1 : (Finset.univ.filter fun x : {x : ℝ // x ∈ fin} => x.1 ∈ Set.Icc a b).card =
      (fin.filter fun x : ℝ => x ∈ Set.Icc a b).card := hcard (· ∈ Set.Icc a b)
  have hc2 : (Finset.univ.filter fun x : {x : ℝ // x ∈ fin} => x.1 ∈ Set.Ico (a - δ) a).card =
      (fin.filter fun x : ℝ => x ∈ Set.Ico (a - δ) a).card := hcard (· ∈ Set.Ico (a - δ) a)
  have hc3 : (Finset.univ.filter fun x : {x : ℝ // x ∈ fin} => x.1 ∈ Set.Ioc b (b + δ)).card =
      (fin.filter fun x : ℝ => x ∈ Set.Ioc b (b + δ)).card := hcard (· ∈ Set.Ioc b (b + δ))
  exact ⟨by simpa only [hc1] using h.1, by simpa only [hc1, hc2, hc3] using h.2⟩

/-- 2D rectangle indicator as a 4-term alternating sum of quadrant survival indicators. -/
theorem rect_indicator_eq_survival_diff (u₁ u₂ v₁ v₂ U V : ℝ) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    (if u₁ < U ∧ U ≤ u₂ ∧ v₁ < V ∧ V ≤ v₂ then (1 : ℝ) else 0) =
      (if u₁ < U ∧ v₁ < V then (1 : ℝ) else 0) -
      (if u₂ < U ∧ v₁ < V then (1 : ℝ) else 0) -
      (if u₁ < U ∧ v₂ < V then (1 : ℝ) else 0) +
      (if u₂ < U ∧ v₂ < V then (1 : ℝ) else 0) := by
  have h2' : U ≤ u₂ ↔ ¬(u₂ < U) := not_lt.symm
  have h4' : V ≤ v₂ ↔ ¬(v₂ < V) := not_lt.symm
  by_cases h1 : u₁ < U <;> by_cases h2 : u₂ < U <;> by_cases h3 : v₁ < V <;> by_cases h4 : v₂ < V <;>
    simp only [h2', h4', h1, h2, h3, h4, not_true_eq_false, not_false_eq_true,
      and_true, and_false, true_and, false_and, ↓reduceIte] <;>
    linarith

/-- 1D half-open interval indicator as difference of two survival indicators. -/
theorem interval_indicator_eq_survival_diff (s₁ s₂ Y : ℝ) (hs : s₁ ≤ s₂) :
    (if s₁ < Y ∧ Y ≤ s₂ then (1 : ℝ) else 0) =
      (if s₁ < Y then (1 : ℝ) else 0) - (if s₂ < Y then (1 : ℝ) else 0) := by
  have h2' : Y ≤ s₂ ↔ ¬(s₂ < Y) := not_lt.symm
  by_cases h1 : s₁ < Y <;> by_cases h2 : s₂ < Y <;>
    simp only [h2', h1, h2, not_true_eq_false, not_false_eq_true,
      and_true, and_false, true_and, false_and, ↓reduceIte] <;>
    linarith

open Classical in
/-- Adjacent interval occupancy-and-void indicator as difference of two single-interval void indicators. -/
theorem adjacent_occ_void_indicator (S : Set ℝ) (c δ s : ℝ) (hδ : 0 < δ) (hs : 0 ≤ s) :
    (if (S ∩ Set.Ico c (c + δ)).Nonempty ∧ S ∩ Set.Icc (c + δ) (c + δ + s) = ∅ then (1 : ℝ) else 0) =
      (if S ∩ Set.Icc (c + δ) (c + δ + s) = ∅ then (1 : ℝ) else 0) -
      (if S ∩ Set.Icc c (c + δ + s) = ∅ then (1 : ℝ) else 0) := by
  have hunion : Set.Ico c (c + δ) ∪ Set.Icc (c + δ) (c + δ + s) = Set.Icc c (c + δ + s) := by
    ext x; simp only [Set.mem_union, Set.mem_Ico, Set.mem_Icc]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
    · rintro ⟨h1, h2⟩
      by_cases hx : x < c + δ
      · exact Or.inl ⟨h1, hx⟩
      · exact Or.inr ⟨le_of_not_gt hx, h2⟩
  have hiff : S ∩ Set.Icc c (c + δ + s) = ∅ ↔
      S ∩ Set.Ico c (c + δ) = ∅ ∧ S ∩ Set.Icc (c + δ) (c + δ + s) = ∅ := by
    rw [← hunion, Set.inter_union_distrib_left, Set.union_empty_iff]
  by_cases hB : S ∩ Set.Icc (c + δ) (c + δ + s) = ∅
  · by_cases hA : (S ∩ Set.Ico c (c + δ)).Nonempty
    · have hA' : S ∩ Set.Ico c (c + δ) ≠ ∅ := hA.ne_empty
      have hAB : S ∩ Set.Icc c (c + δ + s) ≠ ∅ := fun h => hA' (hiff.mp h).1
      rw [if_pos ⟨hA, hB⟩, if_pos hB, if_neg hAB]; norm_num
    · have hA' : S ∩ Set.Ico c (c + δ) = ∅ := Set.not_nonempty_iff_eq_empty.mp hA
      have hAB : S ∩ Set.Icc c (c + δ + s) = ∅ := hiff.mpr ⟨hA', hB⟩
      rw [if_neg (fun h => hA h.1), if_pos hB, if_pos hAB]; norm_num
  · have hAB : S ∩ Set.Icc c (c + δ + s) ≠ ∅ := fun h => hB (hiff.mp h).2
    rw [if_neg (fun h => hB h.2), if_neg hB, if_neg hAB]; norm_num

/-- Every integer `n ≥ 2` satisfies `n ≤ (n)_2 = n * (n - 1)`. -/
theorem nat_le_fallingFactorial_two {n : ℕ} (hn : 2 ≤ n) :
    n ≤ fallingFactorial n 2 := by
  unfold fallingFactorial
  rw [Nat.descFactorial_succ, Nat.descFactorial_one]
  have h1 : 1 ≤ n - 1 := by omega
  calc n = 1 * n := (one_mul n).symm
    _ ≤ (n - 1) * n := Nat.mul_le_mul_right n h1

/-- Countable partition of `[y, y + s)` by unit integer translates `[-n, 1 - n)` gives
`∑' n : ℤ, volume ([y, y + s) ∩ [-n, 1 - n)) = ENNReal.ofReal s` for all `y : ℝ`, `s ≥ 0`. -/
theorem tsum_volume_Ico_inter_int_shift (y s : ℝ) (hs : 0 ≤ s) :
    (∑' n : ℤ, MeasureTheory.volume (Set.Ico y (y + s) ∩ Set.Ico (-(n : ℝ)) (1 - (n : ℝ)))) =
      ENNReal.ofReal s := by
  have hdisj : Pairwise fun n₁ n₂ : ℤ =>
      Disjoint (Set.Ico y (y + s) ∩ Set.Ico (-(n₁ : ℝ)) (1 - (n₁ : ℝ)))
               (Set.Ico y (y + s) ∩ Set.Ico (-(n₂ : ℝ)) (1 - (n₂ : ℝ))) := by
    intro n₁ n₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have h1 : -(n₁ : ℝ) ≤ x ∧ x < 1 - (n₁ : ℝ) := hx₁.2
    have h2 : -(n₂ : ℝ) ≤ x ∧ x < 1 - (n₂ : ℝ) := hx₂.2
    have hlt1 : (n₁ : ℝ) < (n₂ : ℝ) + 1 := by linarith
    have hlt2 : (n₂ : ℝ) < (n₁ : ℝ) + 1 := by linarith
    have hk1 : n₁ < n₂ + 1 := by exact_mod_cast hlt1
    have hk2 : n₂ < n₁ + 1 := by exact_mod_cast hlt2
    omega
  have hmeas : ∀ n : ℤ, MeasurableSet (Set.Ico y (y + s) ∩ Set.Ico (-(n : ℝ)) (1 - (n : ℝ))) :=
    fun _ => measurableSet_Ico.inter measurableSet_Ico
  have hunion : (⋃ n : ℤ, Set.Ico y (y + s) ∩ Set.Ico (-(n : ℝ)) (1 - (n : ℝ))) = Set.Ico y (y + s) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨_, hx, _⟩; exact hx
    · intro hx
      refine ⟨-⌊x⌋, hx, ?_⟩
      simp only [Int.cast_neg, neg_neg, Set.mem_Ico]
      exact ⟨Int.floor_le x, by linarith [Int.lt_floor_add_one x]⟩
  rw [← MeasureTheory.measure_iUnion hdisj hmeas, hunion, Real.volume_Ico]
  simp [add_sub_cancel_left]

/-- Exact survival equivalence for the straddling gap endpoints of ANY locally finite set `S ⊆ ℝ`
with `0 ∉ S`, `S ∩ [-M, 0]` nonempty, and `S ∩ (0, M]` nonempty: for every `u ≥ 0, v ≥ 0`,
`(-sSup (S ∩ (-∞, 0]) > u ∧ sInf (S ∩ (0, ∞)) > v) ↔ S ∩ [-u, v] = ∅`. -/
theorem straddling_survival_iff_void (S : Set ℝ)
    (hfin : ∀ a b : ℝ, (S ∩ Set.Icc a b).Finite)
    (h0 : (0 : ℝ) ∉ S) (M : ℝ) (hM : 0 < M)
    (hLne : (S ∩ Set.Icc (-M) 0).Nonempty) (hRne : (S ∩ Set.Ioc 0 M).Nonempty)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (-sSup (S ∩ Set.Iic 0) > u ∧ sInf (S ∩ Set.Ioi 0) > v) ↔ S ∩ Set.Icc (-u) v = ∅ := by
  -- First show `sSup (S ∩ Iic 0) ∈ S ∩ Icc (-M) 0` and `sInf (S ∩ Ioi 0) ∈ S ∩ Ioc 0 M`!
  have hL_bdd : BddAbove (S ∩ Set.Iic 0) := ⟨0, fun x hx => hx.2⟩
  have hL_ne : (S ∩ Set.Iic 0).Nonempty := hLne.mono (fun x hx => ⟨hx.1, hx.2.2⟩)
  have hL_eq : sSup (S ∩ Set.Iic 0) = sSup (S ∩ Set.Icc (-M) 0) := by
    apply le_antisymm
    · apply csSup_le hL_ne
      intro x hx
      by_cases hxm : -M ≤ x
      · exact le_csSup ((hfin (-M) 0).bddAbove) ⟨hx.1, hxm, hx.2⟩
      · push Not at hxm
        rcases hLne with ⟨y, hy⟩
        exact le_trans (le_of_lt (lt_of_lt_of_le hxm hy.2.1)) (le_csSup ((hfin (-M) 0).bddAbove) hy)
    · exact csSup_le_csSup hL_bdd hLne (fun x hx => ⟨hx.1, hx.2.2⟩)
  have hL_mem : sSup (S ∩ Set.Iic 0) ∈ S ∩ Set.Icc (-M) 0 := by
    rw [hL_eq]; exact ((hfin (-M) 0).isClosed).csSup_mem hLne (hfin (-M) 0).bddAbove
  have hR_bdd : BddBelow (S ∩ Set.Ioi 0) := ⟨0, fun x hx => le_of_lt hx.2⟩
  have hR_ne : (S ∩ Set.Ioi 0).Nonempty := hRne.mono (fun x hx => ⟨hx.1, hx.2.1⟩)
  have hR_fin : (S ∩ Set.Ioc 0 M).Finite := (hfin 0 M).subset (fun x hx => ⟨hx.1, le_of_lt hx.2.1, hx.2.2⟩)
  have hR_eq : sInf (S ∩ Set.Ioi 0) = sInf (S ∩ Set.Ioc 0 M) := by
    apply le_antisymm
    · exact csInf_le_csInf hR_bdd hRne (fun x hx => ⟨hx.1, hx.2.1⟩)
    · apply le_csInf hR_ne
      intro x hx
      by_cases hxm : x ≤ M
      · exact csInf_le hR_fin.bddBelow ⟨hx.1, hx.2, hxm⟩
      · push Not at hxm
        rcases hRne with ⟨y, hy⟩
        exact le_trans (csInf_le hR_fin.bddBelow hy) (le_trans hy.2.2 (le_of_lt hxm))
  have hR_mem : sInf (S ∩ Set.Ioi 0) ∈ S ∩ Set.Ioc 0 M := by
    rw [hR_eq]; exact hR_fin.isClosed.csInf_mem hRne hR_fin.bddBelow
  constructor
  · rintro ⟨hL, hR⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxS hxlo hxhi
    by_cases hx0 : x ≤ 0
    · have hle : x ≤ sSup (S ∩ Set.Iic 0) := le_csSup hL_bdd ⟨hxS, hx0⟩
      linarith
    · push Not at hx0
      have hge : sInf (S ∩ Set.Ioi 0) ≤ x := csInf_le hR_bdd ⟨hxS, hx0⟩
      linarith
  · intro hempty
    constructor
    · -- Want `sSup (S ∩ Iic 0) < -u`!
      by_contra hge; push Not at hge
      have hmem : sSup (S ∩ Set.Iic 0) ∈ S ∩ Set.Icc (-u) v :=
        ⟨hL_mem.1, by linarith, le_trans hL_mem.2.2 hv⟩
      rw [hempty] at hmem; exact hmem
    · -- Want `v < sInf (S ∩ Ioi 0)`!
      by_contra hle; push Not at hle
      have hmem : sInf (S ∩ Set.Ioi 0) ∈ S ∩ Set.Icc (-u) v :=
        ⟨hR_mem.1, by linarith [hR_mem.2.1], hle⟩
      rw [hempty] at hmem; exact hmem

/-- For any `a < b` and `M > b - a`, at most ONE point `x ∈ S ∩ [a, b]` can have no point of `S`
in `(x, x + M]`, and if such a point exists then `S ∩ (b, a + M] = ∅`. -/
theorem tail_gap_at_most_one (S : Set ℝ) (a b M : ℝ) (hab : a < b) (hM : b - a < M)
    (x₁ x₂ : ℝ) (hx₁ : x₁ ∈ S ∩ Set.Icc a b) (hx₂ : x₂ ∈ S ∩ Set.Icc a b)
    (h1 : S ∩ Set.Ioc x₁ (x₁ + M) = ∅) (h2 : S ∩ Set.Ioc x₂ (x₂ + M) = ∅) :
    x₁ = x₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : x₂ ∈ S ∩ Set.Ioc x₁ (x₁ + M) :=
      ⟨hx₂.1, hlt, by linarith [hx₁.2.1, hx₂.2.2]⟩
    rw [h1] at hmem; exact hmem
  · have hmem : x₁ ∈ S ∩ Set.Ioc x₂ (x₂ + M) :=
      ⟨hx₁.1, hgt, by linarith [hx₂.2.1, hx₁.2.2]⟩
    rw [h2] at hmem; exact hmem

theorem tail_gap_implies_right_void (S : Set ℝ) (a b M : ℝ) (hM : b - a < M)
    (x : ℝ) (hx : x ∈ Set.Icc a b) (hvoid : S ∩ Set.Ioc x (x + M) = ∅) :
    S ∩ Set.Ioc b (a + M) = ∅ := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false, not_and]
  intro hyS hy1 hy2
  have hmem : y ∈ S ∩ Set.Ioc x (x + M) :=
    ⟨hyS, lt_of_le_of_lt hx.2 hy1, by linarith [hx.1]⟩
  rw [hvoid] at hmem; exact hmem

end Anderson3DGOE.Concrete
