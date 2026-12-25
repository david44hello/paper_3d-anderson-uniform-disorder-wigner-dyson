-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Defs.ConcreteModel
public import Anderson3DGOE.Concrete.StageInterfaces
public import Anderson3DGOE.Proofs.ModelScales
import Mathlib.Tactic

@[expose] public section

namespace Anderson3DGOE.Concrete

open scoped BigOperators

/-! ### Concrete Lemma 5.2 (`lem:aux`): Microscopic Bulk Limit for `H^{[0]}` -/

theorem isResidualScale_residualIndexSeq {lam : ℝ} (hlam : 0 < lam)
    (L : ℕ) (hscale : HasValidComparisonScale L lam) :
    IsResidualScale (torusSites L) lam (residualIndexSeq lam L) := by
  have hex : ∃ J : ℕ, IsResidualScale (torusSites L) lam J :=
    Proofs.sec_1_1_exists_residual_index (torusSites L) lam hlam
      (by simp only [torusSites]; exact one_le_pow₀ hscale.1) hscale.2.1
  unfold residualIndexSeq
  rw [dite_cond_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

/-- **CONCRETE LEMMA 5.2 (`lem:aux`)**: Under the all-Gaussian-residual comparison law
`allGaussianProductLaw L lam (J_seq L)`, the concrete unfolded eigenvalue Laplace functionals
converge to `S1.laplace` for every `f ∈ C_c^+(ℝ)` and every `E ∈ I_3(e_2)`. -/
theorem concrete_lem_5_2_aux_gaussian_limit
    (P31 : Prop31Concrete) (S1 : ConcreteSine1)
    (ext : ExternalRMTInputs S1) (aux : Sec5AuxCouplingConcrete P31 S1)
    (lam E : ℝ) (hlam0 : 0 < lam) (hlam : lam < P31.lam₀) (hE : E ∈ I3 P31.e₂)
    (J_seq : ℕ → ℕ)
    (hJ_seq : ∀ L : ℕ, HasValidComparisonScale L lam → IsResidualScale (torusSites L) lam (J_seq L)) :
    VagueConvViaLaplace (concreteGaussLaplace lam E (P31.rho lam E) J_seq) S1.laplace := by
  intro f hf ε hε
  have hε3 : 0 < ε / 3 := by linarith
  rcases aux.gauss_to_deformed_goe lam E f J_seq hlam0 hlam hE hf hJ_seq (ε / 3) hε3 with ⟨L₁, hL₁⟩
  rcases aux.deformed_goe_to_goe ext lam E f hlam0 hlam hE hf (ε / 3) hε3 with ⟨L₂, hL₂⟩
  rcases ext.vv_apsss_goe_limit f hf (ε / 3) hε3 with ⟨L₃, hL₃⟩
  refine ⟨max 1 (max L₁ (max L₂ L₃)), fun L hL => ?_⟩
  have hL_ne : L ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) hL))
  have h1 := hL₁ L (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL)
  have h2 := hL₂ L (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL)
  have h3 := hL₃ L (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL)
  simp only [sub_zero, hL_ne, ↓reduceDIte] at h1 h2
  have hgl : concreteGaussLaplace lam E (P31.rho lam E) J_seq L f =
      haveI : NeZero L := ⟨hL_ne⟩
      concreteLaplace L (allGaussianProductLaw L lam (J_seq L)) E (P31.rho lam E) f := by
    simp [concreteGaussLaplace, hL_ne]
  dsimp only
  rw [hgl]
  haveI : NeZero L := ⟨hL_ne⟩
  have htri :
      |concreteLaplace L (allGaussianProductLaw L lam (J_seq L)) E (P31.rho lam E) f - S1.laplace f| ≤
      |concreteLaplace L (allGaussianProductLaw L lam (J_seq L)) E (P31.rho lam E) f - aux.lapDeformedGOE lam E L f| +
      |aux.lapDeformedGOE lam E L f - ext.lapGOE L f| +
      |ext.lapGOE L f - S1.laplace f| := by
    calc _ = |(concreteLaplace L (allGaussianProductLaw L lam (J_seq L)) E (P31.rho lam E) f - aux.lapDeformedGOE lam E L f) +
              ((aux.lapDeformedGOE lam E L f - ext.lapGOE L f) + (ext.lapGOE L f - S1.laplace f))| := by ring_nf
      _ ≤ |concreteLaplace L (allGaussianProductLaw L lam (J_seq L)) E (P31.rho lam E) f - aux.lapDeformedGOE lam E L f| +
          |(aux.lapDeformedGOE lam E L f - ext.lapGOE L f) + (ext.lapGOE L f - S1.laplace f)| := abs_add_le _ _
      _ ≤ _ := by linarith [abs_add_le (aux.lapDeformedGOE lam E L f - ext.lapGOE L f) (ext.lapGOE L f - S1.laplace f)]
  linarith

end Anderson3DGOE.Concrete
