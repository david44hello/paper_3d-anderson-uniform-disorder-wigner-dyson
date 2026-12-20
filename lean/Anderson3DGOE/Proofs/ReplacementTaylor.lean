-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Defs.Model
public import Anderson3DGOE.Defs.PointProcess
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Anderson3DGOE.Proofs

open scoped BigOperators

/-- Section 6 (Proof of Theorem 1.1): Calculus `HasDerivAt` chain-rule formulas and norm
bounds for the first, second, and third derivatives of `w ↦ exp(-F(w))` when `F(w) ≥ 0`. -/
theorem sec_6_exp_neg_deriv_bounds (F d1 d2 d3 : ℝ → ℝ) (w B1 B2 B3 : ℝ)
    (hF : ∀ x : ℝ, HasDerivAt F (d1 x) x)
    (hd1 : ∀ x : ℝ, HasDerivAt d1 (d2 x) x)
    (hd2 : ∀ x : ℝ, HasDerivAt d2 (d3 x) x)
    (hFnn : 0 ≤ F w) (h1 : |d1 w| ≤ B1) (h2 : |d2 w| ≤ B2) (h3 : |d3 w| ≤ B3) :
    let g1 : ℝ → ℝ := fun x => Real.exp (-F x) * (-d1 x)
    let g2 : ℝ → ℝ := fun x => Real.exp (-F x) * (d1 x ^ 2 - d2 x)
    let g3 : ℝ → ℝ := fun x => Real.exp (-F x) * (-(d1 x ^ 3) + 3 * d1 x * d2 x - d3 x)
    HasDerivAt (fun x => Real.exp (-F x)) (g1 w) w ∧
    HasDerivAt g1 (g2 w) w ∧
    HasDerivAt g2 (g3 w) w ∧
    |g1 w| ≤ B1 ∧ |g2 w| ≤ B1 ^ 2 + B2 ∧ |g3 w| ≤ B1 ^ 3 + 3 * B1 * B2 + B3 := by
  intro g1 g2 g3
  have hexp_deriv : ∀ x : ℝ, HasDerivAt (fun t => Real.exp (-F t)) (g1 x) x := fun x => by
    have hneg : HasDerivAt (fun t => -F t) (-d1 x) x := (hF x).neg
    exact hneg.exp
  have hg1_deriv : HasDerivAt g1 (g2 w) w := by
    have hnegd1 : HasDerivAt (fun t => -d1 t) (-d2 w) w := (hd1 w).neg
    have hmul : HasDerivAt (fun t => Real.exp (-F t) * (-d1 t))
        (g1 w * (-d1 w) + Real.exp (-F w) * (-d2 w)) w := (hexp_deriv w).mul hnegd1
    convert hmul using 1
    simp only [g1, g2]
    ring
  have hg2_deriv : HasDerivAt g2 (g3 w) w := by
    have hsq : HasDerivAt (fun t => d1 t ^ 2) (2 * d1 w * d2 w) w := by
      have hm := (hd1 w).mul (hd1 w)
      have hfun : d1 * d1 = (fun t => d1 t ^ 2) := by
        funext t
        simp [Pi.mul_apply, sq]
      rw [hfun] at hm
      convert hm using 1
      ring
    have hinner : HasDerivAt (fun t => d1 t ^ 2 - d2 t) (2 * d1 w * d2 w - d3 w) w :=
      hsq.sub (hd2 w)
    have hmul : HasDerivAt (fun t => Real.exp (-F t) * (d1 t ^ 2 - d2 t))
        (g1 w * (d1 w ^ 2 - d2 w) + Real.exp (-F w) * (2 * d1 w * d2 w - d3 w)) w :=
      (hexp_deriv w).mul hinner
    convert hmul using 1
    simp only [g1, g3]
    ring
  have hexp_pos : 0 < Real.exp (-F w) := Real.exp_pos (-F w)
  have hexp_le1 : Real.exp (-F w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hB1 : 0 ≤ B1 := le_trans (abs_nonneg _) h1
  have hB2 : 0 ≤ B2 := le_trans (abs_nonneg _) h2
  have hb1 : |g1 w| ≤ B1 := by
    simp only [g1, abs_mul, abs_neg, abs_of_pos hexp_pos]
    calc Real.exp (-F w) * |d1 w| ≤ 1 * B1 :=
          mul_le_mul hexp_le1 h1 (abs_nonneg _) zero_le_one
      _ = B1 := one_mul B1
  have hb2 : |g2 w| ≤ B1 ^ 2 + B2 := by
    simp only [g2, abs_mul, abs_of_pos hexp_pos]
    have hinner : |d1 w ^ 2 - d2 w| ≤ B1 ^ 2 + B2 := by
      calc |d1 w ^ 2 - d2 w| ≤ |d1 w ^ 2| + |d2 w| := abs_sub _ _
        _ = |d1 w| ^ 2 + |d2 w| := by rw [abs_pow]
        _ ≤ B1 ^ 2 + B2 := by nlinarith [abs_nonneg (d1 w)]
    calc Real.exp (-F w) * |d1 w ^ 2 - d2 w| ≤ 1 * (B1 ^ 2 + B2) :=
          mul_le_mul hexp_le1 hinner (abs_nonneg _) zero_le_one
      _ = B1 ^ 2 + B2 := one_mul _
  have hb3 : |g3 w| ≤ B1 ^ 3 + 3 * B1 * B2 + B3 := by
    simp only [g3, abs_mul, abs_of_pos hexp_pos]
    have hinner : |-(d1 w ^ 3) + 3 * d1 w * d2 w - d3 w| ≤ B1 ^ 3 + 3 * B1 * B2 + B3 := by
      have h12 : |-(d1 w ^ 3) + 3 * d1 w * d2 w| ≤ B1 ^ 3 + 3 * B1 * B2 := by
        calc |-(d1 w ^ 3) + 3 * d1 w * d2 w|
            ≤ |-(d1 w ^ 3)| + |3 * d1 w * d2 w| := abs_add_le _ _
          _ = |d1 w| ^ 3 + 3 * |d1 w| * |d2 w| := by
                rw [abs_neg, abs_pow, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          _ ≤ B1 ^ 3 + 3 * B1 * B2 := by
                have hcube : |d1 w| ^ 3 ≤ B1 ^ 3 :=
                  pow_le_pow_left₀ (abs_nonneg _) h1 3
                have hprod : |d1 w| * |d2 w| ≤ B1 * B2 :=
                  mul_le_mul h1 h2 (abs_nonneg _) hB1
                linarith
      calc |-(d1 w ^ 3) + 3 * d1 w * d2 w - d3 w|
          ≤ |-(d1 w ^ 3) + 3 * d1 w * d2 w| + |d3 w| := abs_sub _ _
        _ ≤ (B1 ^ 3 + 3 * B1 * B2) + B3 := add_le_add h12 h3
    calc Real.exp (-F w) * |-(d1 w ^ 3) + 3 * d1 w * d2 w - d3 w|
        ≤ 1 * (B1 ^ 3 + 3 * B1 * B2 + B3) :=
          mul_le_mul hexp_le1 hinner (abs_nonneg _) zero_le_one
      _ = B1 ^ 3 + 3 * B1 * B2 + B3 := one_mul _
  exact ⟨hexp_deriv w, hg1_deriv, hg2_deriv, hb1, hb2, hb3⟩

private lemma one_measure_taylor_bound
    (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ]
    (φ : ℝ → ℝ) (a0 a1 a2 r B3 : ℝ) (hB3 : 0 ≤ B3)
    (hIntφ : MeasureTheory.Integrable φ μ)
    (hInt1 : MeasureTheory.Integrable (fun w : ℝ => w) μ)
    (hInt2 : MeasureTheory.Integrable (fun w : ℝ => w ^ 2) μ)
    (hInt3 : MeasureTheory.Integrable (fun w : ℝ => |w| ^ 3) μ)
    (hBound : ∀ w : ℝ, |φ w| ≤ 1)
    (hTaylor : ∀ w : ℝ, |w| ≤ r → |φ w - (a0 + a1 * w + a2 * w ^ 2)| ≤ B3 * |w| ^ 3) :
    |∫ w : ℝ, (φ w - (a0 + a1 * w + a2 * w ^ 2)) ∂μ| ≤
      B3 * (∫ w : ℝ, |w| ^ 3 ∂μ) +
      (∫ w in {w : ℝ | r < |w|}, (1 + |a0| + |a1| * |w| + |a2| * w ^ 2) ∂μ) := by
  set Q : ℝ → ℝ := fun w => a0 + a1 * w + a2 * w ^ 2
  set g : ℝ → ℝ := fun w => 1 + |a0| + |a1| * |w| + |a2| * w ^ 2
  set S : Set ℝ := {w : ℝ | r < |w|}
  have hS : MeasurableSet S := (isOpen_lt continuous_const continuous_abs).measurableSet
  have hIntQ : MeasureTheory.Integrable Q μ :=
    ((MeasureTheory.integrable_const a0).add (hInt1.const_mul a1)).add (hInt2.const_mul a2)
  have hIntAbs : MeasureTheory.Integrable (fun w => |φ w - Q w|) μ :=
    (hIntφ.sub hIntQ).abs
  have hIntg : MeasureTheory.Integrable g μ :=
    (((MeasureTheory.integrable_const (1 + |a0|)).add
      (hInt1.abs.const_mul |a1|)).add (hInt2.const_mul |a2|))
  have hIntRHS : MeasureTheory.Integrable (fun w => B3 * |w| ^ 3 + S.indicator g w) μ :=
    (hInt3.const_mul B3).add (hIntg.indicator hS)
  have hpt : ∀ w : ℝ, |φ w - Q w| ≤ B3 * |w| ^ 3 + S.indicator g w := by
    intro w
    by_cases hwr : |w| ≤ r
    · have hnot : w ∉ S := by simp [S, not_lt.mpr hwr]
      rw [Set.indicator_of_notMem hnot, add_zero]
      exact hTaylor w hwr
    · have hmem : w ∈ S := by simp [S, lt_of_not_ge hwr]
      rw [Set.indicator_of_mem hmem]
      have hQle : |Q w| ≤ |a0| + |a1| * |w| + |a2| * w ^ 2 := by
        calc |a0 + a1 * w + a2 * w ^ 2|
            ≤ |a0 + a1 * w| + |a2 * w ^ 2| := abs_add_le _ _
          _ ≤ (|a0| + |a1 * w|) + |a2 * w ^ 2| := add_le_add (abs_add_le _ _) le_rfl
          _ = |a0| + |a1| * |w| + |a2| * w ^ 2 := by
                rw [abs_mul, abs_mul, abs_pow, sq_abs]
      have hsub : |φ w - Q w| ≤ g w := by
        calc |φ w - Q w| ≤ |φ w| + |Q w| := abs_sub _ _
          _ ≤ 1 + (|a0| + |a1| * |w| + |a2| * w ^ 2) := add_le_add (hBound w) hQle
          _ = g w := by simp [g]; ring
      have hB3nonneg : 0 ≤ B3 * |w| ^ 3 := mul_nonneg hB3 (by positivity)
      linarith
  have h1 : |∫ w : ℝ, (φ w - Q w) ∂μ| ≤ ∫ w : ℝ, |φ w - Q w| ∂μ := by
    simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm (fun w => φ w - Q w)
  have h2 : (∫ w : ℝ, |φ w - Q w| ∂μ) ≤ ∫ w : ℝ, (B3 * |w| ^ 3 + S.indicator g w) ∂μ :=
    MeasureTheory.integral_mono hIntAbs hIntRHS hpt
  have h3 : (∫ w : ℝ, (B3 * |w| ^ 3 + S.indicator g w) ∂μ) =
      B3 * (∫ w : ℝ, |w| ^ 3 ∂μ) + (∫ w in S, g w ∂μ) := by
    rw [MeasureTheory.integral_add (hInt3.const_mul B3) (hIntg.indicator hS),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator hS]
  linarith

private lemma integral_quad_poly
    (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ]
    (a0 a1 a2 : ℝ)
    (hInt1 : MeasureTheory.Integrable (fun w : ℝ => w) μ)
    (hInt2 : MeasureTheory.Integrable (fun w : ℝ => w ^ 2) μ) :
    (∫ w : ℝ, (a0 + a1 * w + a2 * w ^ 2) ∂μ) =
      a0 + a1 * (∫ w : ℝ, w ∂μ) + a2 * (∫ w : ℝ, w ^ 2 ∂μ) := by
  have h01 : MeasureTheory.Integrable (fun w : ℝ => a0 + a1 * w) μ :=
    (MeasureTheory.integrable_const a0).add (hInt1.const_mul a1)
  have h2 : MeasureTheory.Integrable (fun w : ℝ => a2 * w ^ 2) μ := hInt2.const_mul a2
  rw [MeasureTheory.integral_add h01 h2,
    MeasureTheory.integral_add (MeasureTheory.integrable_const a0) (hInt1.const_mul a1),
    MeasureTheory.integral_const, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul]
  simp [MeasureTheory.measureReal_def, MeasureTheory.measure_univ]

/-- Section 6 (Proof of Theorem 1.1): Measure-theoretic two-moment-matching cubic Taylor
comparison bound with unbounded-tail truncation. -/
theorem sec_6_taylor_two_moment_matching_measure
    (μ₁ μ₂ : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure μ₁] [MeasureTheory.IsProbabilityMeasure μ₂]
    (φ : ℝ → ℝ) (a0 a1 a2 r B3 : ℝ) (hB3 : 0 ≤ B3)
    (hIntφ₁ : MeasureTheory.Integrable φ μ₁) (hIntφ₂ : MeasureTheory.Integrable φ μ₂)
    (hInt1₁ : MeasureTheory.Integrable (fun w : ℝ => w) μ₁)
    (hInt1₂ : MeasureTheory.Integrable (fun w : ℝ => w) μ₂)
    (hInt2₁ : MeasureTheory.Integrable (fun w : ℝ => w ^ 2) μ₁)
    (hInt2₂ : MeasureTheory.Integrable (fun w : ℝ => w ^ 2) μ₂)
    (hInt3₁ : MeasureTheory.Integrable (fun w : ℝ => |w| ^ 3) μ₁)
    (hInt3₂ : MeasureTheory.Integrable (fun w : ℝ => |w| ^ 3) μ₂)
    (hM1 : (∫ w : ℝ, w ∂μ₁) = ∫ w : ℝ, w ∂μ₂)
    (hM2 : (∫ w : ℝ, w ^ 2 ∂μ₁) = ∫ w : ℝ, w ^ 2 ∂μ₂)
    (hBound : ∀ w : ℝ, |φ w| ≤ 1)
    (hTaylor : ∀ w : ℝ, |w| ≤ r → |φ w - (a0 + a1 * w + a2 * w ^ 2)| ≤ B3 * |w| ^ 3) :
    |(∫ w : ℝ, φ w ∂μ₁) - (∫ w : ℝ, φ w ∂μ₂)| ≤
      B3 * ((∫ w : ℝ, |w| ^ 3 ∂μ₁) + (∫ w : ℝ, |w| ^ 3 ∂μ₂)) +
      (∫ w in {w : ℝ | r < |w|}, (1 + |a0| + |a1| * |w| + |a2| * w ^ 2) ∂μ₁) +
      (∫ w in {w : ℝ | r < |w|}, (1 + |a0| + |a1| * |w| + |a2| * w ^ 2) ∂μ₂) := by
  set Q : ℝ → ℝ := fun w => a0 + a1 * w + a2 * w ^ 2
  have hIntQ₁ : MeasureTheory.Integrable Q μ₁ :=
    ((MeasureTheory.integrable_const a0).add (hInt1₁.const_mul a1)).add (hInt2₁.const_mul a2)
  have hIntQ₂ : MeasureTheory.Integrable Q μ₂ :=
    ((MeasureTheory.integrable_const a0).add (hInt1₂.const_mul a1)).add (hInt2₂.const_mul a2)
  have hMQ : (∫ w : ℝ, Q w ∂μ₁) = ∫ w : ℝ, Q w ∂μ₂ := by
    rw [integral_quad_poly μ₁ a0 a1 a2 hInt1₁ hInt2₁,
        integral_quad_poly μ₂ a0 a1 a2 hInt1₂ hInt2₂, hM1, hM2]
  have hsub : (∫ w : ℝ, φ w ∂μ₁) - (∫ w : ℝ, φ w ∂μ₂) =
      (∫ w : ℝ, (φ w - Q w) ∂μ₁) - (∫ w : ℝ, (φ w - Q w) ∂μ₂) := by
    rw [MeasureTheory.integral_sub hIntφ₁ hIntQ₁, MeasureTheory.integral_sub hIntφ₂ hIntQ₂, hMQ]
    ring
  rw [hsub]
  have hb1 := one_measure_taylor_bound μ₁ φ a0 a1 a2 r B3 hB3 hIntφ₁ hInt1₁ hInt2₁ hInt3₁ hBound hTaylor
  have hb2 := one_measure_taylor_bound μ₂ φ a0 a1 a2 r B3 hB3 hIntφ₂ hInt1₂ hInt2₂ hInt3₂ hBound hTaylor
  have htri : |(∫ w : ℝ, (φ w - Q w) ∂μ₁) - (∫ w : ℝ, (φ w - Q w) ∂μ₂)| ≤
      |∫ w : ℝ, (φ w - Q w) ∂μ₁| + |∫ w : ℝ, (φ w - Q w) ∂μ₂| := abs_sub _ _
  linarith

/-- Section 6 (Proof of Theorem 1.1): Telescopic `N`-site replacement bound. -/
theorem sec_6_telescopic_replacement_bound (N : ℕ) (a : ℕ → ℝ) (B : ℝ)
    (hstep : ∀ m : ℕ, m < N → |a (m + 1) - a m| ≤ B) :
    |a N - a 0| ≤ (N : ℝ) * B := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hprev : |a n - a 0| ≤ (n : ℝ) * B := ih (fun m hm => hstep m (Nat.lt_succ_of_lt hm))
    have hlast : |a (n + 1) - a n| ≤ B := hstep n (Nat.lt_succ_self n)
    have htri : |a (n + 1) - a 0| ≤ |a (n + 1) - a n| + |a n - a 0| := by
      have : a (n + 1) - a 0 = (a (n + 1) - a n) + (a n - a 0) := by ring
      rw [this]
      exact abs_add_le _ _
    push_cast
    linarith

end Anderson3DGOE.Proofs
