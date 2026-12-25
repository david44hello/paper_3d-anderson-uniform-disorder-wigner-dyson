-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Concrete.Section6GapsBase
public import Anderson3DGOE.Concrete.Section6GapsB
public import Anderson3DGOE.Concrete.Section6GapsA
import Mathlib.Tactic

@[expose] public section

namespace Anderson3DGOE.Concrete

open scoped BigOperators ENNReal
open MeasureTheory

/-! #### 5. Main Corollary 1.2(b) and Corollary 1.2(a) -/

/-- **CONCRETE COROLLARY 1.2(b) (`cor:gaps` part 2 — straddling gap containing zero):**
For every `0 < lam < lam₀`, every `E ∈ I_3(e_2)`, every arbitrary `missingVal : ℝ`, and every
bounded continuous `φ : ℝ → ℝ`:
`𝔼[φ(g_0(𝒳_N))] → ∫ s φ(s) ν(ds)` as `L → ∞`! -/
theorem concrete_corollary_1_2_b
    (P31 : Prop31Concrete) (S1 : ConcreteSine1)
    (ext : ExternalRMTInputs S1) (aux : Sec5AuxCouplingConcrete P31 S1) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ (lam E missingVal : ℝ) (φ : ℝ → ℝ),
        0 < lam → lam < lam₀ → E ∈ I3 P31.e₂ → IsBoundedCont φ →
        TendstoAtTopReal
          (concreteUnifStraddlingGap lam E (P31.rho lam E) missingVal φ)
          (S1.nuWeightedIntegral id φ) := by
  obtain ⟨lam₁, hlam₁_pos, hthm⟩ := concrete_theorem_1_1_a P31 S1 ext aux
  refine ⟨min lam₁ P31.lam₀, lt_min hlam₁_pos P31.hlam₀, ?_⟩
  intro lam E missingVal φ hlam0 hlam hE hφ
  have hlam_1 : lam < lam₁ := lt_of_lt_of_le hlam (min_le_left _ _)
  have hlam_0 : lam < P31.lam₀ := lt_of_lt_of_le hlam (min_le_right _ _)
  obtain ⟨_, hrho_pos, hvague⟩ := hthm lam hlam0 hlam_1
  have hconv := straddlingGap_tendsto_of_vague P31 S1 lam E missingVal φ
    hlam0 hlam_0 hE (hrho_pos E hE) (hvague E hE) hφ
  rwa [S1.expected_straddlingGap_eq_length_biased missingVal φ hφ] at hconv

/-- **CONCRETE COROLLARY 1.2(a) (`cor:gaps` part 1 — window consecutive level spacings):**
For every `0 < lam < lam₀`, every `E ∈ I_3(e_2)`, every bounded interval `J` of positive length,
and every bounded continuous `φ : ℝ → ℝ`:
`𝔼[∑_{x ∈ 𝒳_N ∩ J} φ(g(x, 𝒳_N))] / 𝔼[#{x ∈ 𝒳_N ∩ J with successor}] → ∫ φ(s) ν(ds)` as `L → ∞`! -/
theorem concrete_corollary_1_2_a
    (P31 : Prop31Concrete) (S1 : ConcreteSine1)
    (ext : ExternalRMTInputs S1) (aux : Sec5AuxCouplingConcrete P31 S1) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧
      ∀ (lam E : ℝ) (J : BoundedInterval) (φ : ℝ → ℝ),
        0 < lam → lam < lam₀ → E ∈ I3 P31.e₂ → 0 < J.length → IsBoundedCont φ →
        TendstoAtTopReal
          (fun L => concreteUnifWindowGapSum lam E (P31.rho lam E) J φ L /
            concreteUnifWindowGapCount lam E (P31.rho lam E) J L)
          (S1.nuIntegral φ) := by
  obtain ⟨lam₁, hlam₁_pos, hthm⟩ := concrete_theorem_1_1_a P31 S1 ext aux
  refine ⟨min lam₁ P31.lam₀, lt_min hlam₁_pos P31.hlam₀, ?_⟩
  intro lam E J φ hlam0 hlam hE hJ hφ
  have hlam_1 : lam < lam₁ := lt_of_lt_of_le hlam (min_le_left _ _)
  have hlam_0 : lam < P31.lam₀ := lt_of_lt_of_le hlam (min_le_right _ _)
  obtain ⟨_, hrho_pos, hvague⟩ := hthm lam hlam0 hlam_1
  have hsum := windowGapSum_tendsto_of_vague P31 S1 lam E J φ
    hlam0 hlam_0 hE (hrho_pos E hE) (hvague E hE) hJ hφ
  rw [S1.expected_windowGapSum_eq J φ hφ] at hsum
  have hcnt := windowGapCount_tendsto_of_vague P31 S1 lam E J
    hlam0 hlam_0 hE (hrho_pos E hE) (hvague E hE)
  have hquot := tendstoAtTopReal_div hsum hcnt hJ
  have h_eq : J.length * S1.nuIntegral φ / J.length = S1.nuIntegral φ :=
    mul_div_cancel_left₀ (S1.nuIntegral φ) (ne_of_gt hJ)
  rwa [h_eq] at hquot

end Anderson3DGOE.Concrete
