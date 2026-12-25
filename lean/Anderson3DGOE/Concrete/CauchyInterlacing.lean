-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Anderson3DGOE.Defs.ConcreteModel
import Anderson3DGOE.Proofs.MainDeductions
import Mathlib.Tactic

@[expose] public section

namespace Anderson3DGOE.Concrete

open scoped BigOperators

/-! ### Concrete Cauchy Interlacing and Deterministic Falling-Factorial Bound (Section 6, Lemma 6.1) -/

private lemma toEuclideanLin_eigenvectorBasis {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (hB : B.IsHermitian) (i : κ) :
    B.toEuclideanLin (hB.eigenvectorBasis i) =
      hB.eigenvalues i • hB.eigenvectorBasis i := by
  ext k
  exact congr_fun (hB.mulVec_eigenvectorBasis i) k

private lemma norm_sq_eq_sum_repr {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (hB : B.IsHermitian) (u : EuclideanSpace ℝ κ) :
    ‖u‖ ^ 2 = ∑ i : κ, (hB.eigenvectorBasis.repr u i) ^ 2 := by
  rw [← hB.eigenvectorBasis.repr.norm_map u, EuclideanSpace.real_norm_sq_eq]

private lemma inner_toEuclideanLin_eq_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (hB : B.IsHermitian) (u : EuclideanSpace ℝ κ) :
    inner ℝ u (B.toEuclideanLin u) =
      ∑ i : κ, hB.eigenvalues i * (hB.eigenvectorBasis.repr u i) ^ 2 := by
  have hSymm : B.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  rw [← hB.eigenvectorBasis.sum_inner_mul_inner u (B.toEuclideanLin u)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : inner ℝ u (hB.eigenvectorBasis i) = hB.eigenvectorBasis.repr u i := by
    rw [real_inner_comm, ← hB.eigenvectorBasis.repr_apply_apply]
  have h2 : inner ℝ (hB.eigenvectorBasis i) (B.toEuclideanLin u) =
      hB.eigenvalues i * hB.eigenvectorBasis.repr u i := by
    rw [← hSymm (hB.eigenvectorBasis i) u, toEuclideanLin_eigenvectorBasis B hB i,
      real_inner_smul_left, ← hB.eigenvectorBasis.repr_apply_apply]
  rw [h1, h2]
  ring

private noncomputable def eigenSubspace {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (hB : B.IsHermitian) (P : ℝ → Prop) [DecidablePred P] :
    Submodule ℝ (EuclideanSpace ℝ κ) :=
  Submodule.span ℝ
    (Set.range fun j : (Finset.univ.filter fun i : κ => P (hB.eigenvalues i)) =>
      hB.eigenvectorBasis j.1)

private lemma finrank_eigenSubspace {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (hB : B.IsHermitian) (P : ℝ → Prop) [DecidablePred P] :
    Module.finrank ℝ (eigenSubspace B hB P) =
      (Finset.univ.filter fun i : κ => P (hB.eigenvalues i)).card := by
  unfold eigenSubspace
  have hlin : LinearIndependent ℝ
      (fun j : (Finset.univ.filter fun i : κ => P (hB.eigenvalues i)) =>
        hB.eigenvectorBasis j.1) :=
    hB.eigenvectorBasis.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [finrank_span_eq_card hlin, Fintype.card_coe]

private lemma repr_eq_zero_of_mem_eigenSubspace {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (hB : B.IsHermitian) (P : ℝ → Prop) [DecidablePred P]
    {u : EuclideanSpace ℝ κ} (hu : u ∈ eigenSubspace B hB P)
    {i : κ} (hi : ¬ P (hB.eigenvalues i)) :
    hB.eigenvectorBasis.repr u i = 0 := by
  let W : Submodule ℝ (EuclideanSpace ℝ κ) :=
    { carrier := {v | hB.eigenvectorBasis.repr v i = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} (ha : hB.eigenvectorBasis.repr a i = 0)
        (hb : hB.eigenvectorBasis.repr b i = 0) => by simp [ha, hb]
      smul_mem' := fun c {a} (ha : hB.eigenvectorBasis.repr a i = 0) => by simp [ha] }
  have hle : eigenSubspace B hB P ≤ W := by
    rw [eigenSubspace, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change hB.eigenvectorBasis.repr (hB.eigenvectorBasis j.1) i = 0
    have hne : i ≠ j.1 := fun h => hi (h ▸ (Finset.mem_filter.mp j.2).2)
    rw [hB.eigenvectorBasis.repr_apply_apply, hB.eigenvectorBasis.inner_eq_zero hne]
  exact hle hu

private lemma norm_sq_eq_sum_filter_of_mem_eigenSubspace {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (hB : B.IsHermitian) (P : ℝ → Prop) [DecidablePred P]
    {u : EuclideanSpace ℝ κ} (hu : u ∈ eigenSubspace B hB P) :
    ‖u‖ ^ 2 = ∑ i ∈ Finset.univ.filter (fun i : κ => P (hB.eigenvalues i)),
      (hB.eigenvectorBasis.repr u i) ^ 2 := by
  rw [norm_sq_eq_sum_repr B hB u]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  have hi' : ¬ P (hB.eigenvalues i) := fun hP => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hP⟩)
  rw [repr_eq_zero_of_mem_eigenSubspace B hB P hu hi', sq, mul_zero]

private lemma inner_eq_sum_filter_of_mem_eigenSubspace {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (hB : B.IsHermitian) (P : ℝ → Prop) [DecidablePred P]
    {u : EuclideanSpace ℝ κ} (hu : u ∈ eigenSubspace B hB P) :
    inner ℝ u (B.toEuclideanLin u) =
      ∑ i ∈ Finset.univ.filter (fun i : κ => P (hB.eigenvalues i)),
        hB.eigenvalues i * (hB.eigenvectorBasis.repr u i) ^ 2 := by
  rw [inner_toEuclideanLin_eq_sum B hB u]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  have hi' : ¬ P (hB.eigenvalues i) := fun hP => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hP⟩)
  rw [repr_eq_zero_of_mem_eigenSubspace B hB P hu hi', sq, mul_zero, mul_zero]

private lemma rayleigh_le_of_mem_eigenSubspace {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (hB : B.IsHermitian) (c : ℝ)
    {u : EuclideanSpace ℝ κ} (hu : u ∈ eigenSubspace B hB (· ≤ c)) :
    inner ℝ u (B.toEuclideanLin u) ≤ c * ‖u‖ ^ 2 := by
  rw [inner_eq_sum_filter_of_mem_eigenSubspace B hB (· ≤ c) hu,
    norm_sq_eq_sum_filter_of_mem_eigenSubspace B hB (· ≤ c) hu, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hi).2 (sq_nonneg _)

private lemma rayleigh_ge_of_mem_eigenSubspace {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (hB : B.IsHermitian) (c : ℝ)
    {u : EuclideanSpace ℝ κ} (hu : u ∈ eigenSubspace B hB (c ≤ ·)) :
    c * ‖u‖ ^ 2 ≤ inner ℝ u (B.toEuclideanLin u) := by
  rw [inner_eq_sum_filter_of_mem_eigenSubspace B hB (c ≤ ·) hu,
    norm_sq_eq_sum_filter_of_mem_eigenSubspace B hB (c ≤ ·) hu, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hi).2 (sq_nonneg _)

private lemma rayleigh_lt_of_mem_eigenSubspace {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (hB : B.IsHermitian) (c : ℝ)
    {u : EuclideanSpace ℝ κ} (hu : u ∈ eigenSubspace B hB (· < c)) (huz : u ≠ 0) :
    inner ℝ u (B.toEuclideanLin u) < c * ‖u‖ ^ 2 := by
  have hnorm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr huz)
  rw [norm_sq_eq_sum_filter_of_mem_eigenSubspace B hB (· < c) hu] at hnorm_pos
  obtain ⟨i₀, hi₀, hw₀⟩ :=
    (Finset.sum_pos_iff_of_nonneg fun i _ => sq_nonneg _).mp hnorm_pos
  rw [← sub_pos, inner_eq_sum_filter_of_mem_eigenSubspace B hB (· < c) hu,
    norm_sq_eq_sum_filter_of_mem_eigenSubspace B hB (· < c) hu, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  have hdiff :
      (∑ x ∈ Finset.univ.filter (fun i : κ => (· < c) (hB.eigenvalues i)),
        (c * (hB.eigenvectorBasis.repr u x) ^ 2 -
          hB.eigenvalues x * (hB.eigenvectorBasis.repr u x) ^ 2)) =
      ∑ x ∈ Finset.univ.filter (fun i : κ => (· < c) (hB.eigenvalues i)),
        (c - hB.eigenvalues x) * (hB.eigenvectorBasis.repr u x) ^ 2 :=
    Finset.sum_congr rfl fun x _ => (sub_mul c (hB.eigenvalues x) _).symm
  rw [hdiff]
  refine (Finset.sum_pos_iff_of_nonneg fun i hi =>
    mul_nonneg (sub_nonneg.mpr (le_of_lt (Finset.mem_filter.mp hi).2)) (sq_nonneg _)).mpr ?_
  exact ⟨i₀, hi₀, mul_pos (sub_pos.mpr (Finset.mem_filter.mp hi₀).2) hw₀⟩

private lemma rayleigh_gt_of_mem_eigenSubspace {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (hB : B.IsHermitian) (c : ℝ)
    {u : EuclideanSpace ℝ κ} (hu : u ∈ eigenSubspace B hB (c < ·)) (huz : u ≠ 0) :
    c * ‖u‖ ^ 2 < inner ℝ u (B.toEuclideanLin u) := by
  have hnorm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr huz)
  rw [norm_sq_eq_sum_filter_of_mem_eigenSubspace B hB (c < ·) hu] at hnorm_pos
  obtain ⟨i₀, hi₀, hw₀⟩ :=
    (Finset.sum_pos_iff_of_nonneg fun i _ => sq_nonneg _).mp hnorm_pos
  rw [← sub_pos, inner_eq_sum_filter_of_mem_eigenSubspace B hB (c < ·) hu,
    norm_sq_eq_sum_filter_of_mem_eigenSubspace B hB (c < ·) hu, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  have hdiff :
      (∑ x ∈ Finset.univ.filter (fun i : κ => (c < ·) (hB.eigenvalues i)),
        (hB.eigenvalues x * (hB.eigenvectorBasis.repr u x) ^ 2 -
          c * (hB.eigenvectorBasis.repr u x) ^ 2)) =
      ∑ x ∈ Finset.univ.filter (fun i : κ => (c < ·) (hB.eigenvalues i)),
        (hB.eigenvalues x - c) * (hB.eigenvectorBasis.repr u x) ^ 2 :=
    Finset.sum_congr rfl fun x _ => (sub_mul (hB.eigenvalues x) c _).symm
  rw [hdiff]
  refine (Finset.sum_pos_iff_of_nonneg fun i hi =>
    mul_nonneg (sub_nonneg.mpr (le_of_lt (Finset.mem_filter.mp hi).2)) (sq_nonneg _)).mpr ?_
  exact ⟨i₀, hi₀, mul_pos (sub_pos.mpr (Finset.mem_filter.mp hi₀).2) hw₀⟩

private noncomputable def submatrixEmbed {ι : Type*} [DecidableEq ι] (x : ι) :
    EuclideanSpace ℝ {y : ι // y ≠ x} →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun v := WithLp.toLp 2 fun y : ι => if h : y ≠ x then v ⟨y, h⟩ else 0
  map_add' v₁ v₂ := by
    ext y
    simp only [PiLp.add_apply, PiLp.toLp_apply]
    split_ifs <;> simp
  map_smul' r v := by
    ext y
    simp only [PiLp.smul_apply, PiLp.toLp_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp

private lemma submatrixEmbed_apply {ι : Type*} [DecidableEq ι] (x : ι)
    (v : EuclideanSpace ℝ {y : ι // y ≠ x}) (y : ι) :
    submatrixEmbed x v y = if h : y ≠ x then v ⟨y, h⟩ else 0 :=
  rfl

private lemma submatrixEmbed_apply_self {ι : Type*} [DecidableEq ι] (x : ι)
    (v : EuclideanSpace ℝ {y : ι // y ≠ x}) :
    submatrixEmbed x v x = 0 :=
  dif_neg (fun h => h rfl)

private lemma submatrixEmbed_apply_coe {ι : Type*} [DecidableEq ι] (x : ι)
    (v : EuclideanSpace ℝ {y : ι // y ≠ x}) (z : {y : ι // y ≠ x}) :
    submatrixEmbed x v z.1 = v z :=
  dif_pos z.2

private lemma submatrixEmbed_injective {ι : Type*} [DecidableEq ι] (x : ι) :
    Function.Injective (submatrixEmbed x) := by
  intro v₁ v₂ h
  ext ⟨y, hy⟩
  have hy' := congr_arg (fun w : EuclideanSpace ℝ ι => w y) h
  simpa [submatrixEmbed_apply, hy] using hy'

private lemma sum_over_ne_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι)
    (f : ι → ℝ) (hf : f x = 0) :
    (∑ y : ι, f y) = ∑ z : {y : ι // y ≠ x}, f z.1 := by
  let s : Finset ι := Finset.univ.filter fun y => y ≠ x
  rw [← Finset.sum_subset (Finset.subset_univ s)]
  · exact Finset.sum_subtype s (fun y => by simp [s]) f
  · intro y _ hy
    have hyx : y = x := by
      by_contra hne
      exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩)
    rw [hyx, hf]

private lemma norm_sq_submatrixEmbed {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι)
    (v : EuclideanSpace ℝ {y : ι // y ≠ x}) :
    ‖submatrixEmbed x v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    sum_over_ne_eq x (fun y => (submatrixEmbed x v y) ^ 2)
      (by rw [submatrixEmbed_apply_self, sq, mul_zero])]
  exact Finset.sum_congr rfl fun z _ => by rw [submatrixEmbed_apply_coe]

private lemma inner_toEuclideanLin_apply_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℝ) (u : EuclideanSpace ℝ κ) :
    inner ℝ u (M.toEuclideanLin u) = ∑ i : κ, (∑ j : κ, M i j * u j) * u i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
  rfl

private lemma inner_toEuclideanLin_submatrixEmbed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x : ι) (v : EuclideanSpace ℝ {y : ι // y ≠ x}) :
    inner ℝ (submatrixEmbed x v) (A.toEuclideanLin (submatrixEmbed x v)) =
      inner ℝ v ((A.submatrix Subtype.val Subtype.val).toEuclideanLin v) := by
  rw [inner_toEuclideanLin_apply_eq, inner_toEuclideanLin_apply_eq]
  rw [sum_over_ne_eq x _ (by rw [submatrixEmbed_apply_self, mul_zero])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [submatrixEmbed_apply_coe,
    sum_over_ne_eq x (fun j => A i.1 j * submatrixEmbed x v j)
      (by rw [submatrixEmbed_apply_self, mul_zero])]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [submatrixEmbed_apply_coe, Matrix.submatrix_apply]

private lemma hermitian_disjoint_card_add_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (x : ι)
    (P Q : ℝ → Prop) [DecidablePred P] [DecidablePred Q]
    (hdisj : ∀ (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ {y : ι // y ≠ x}),
      u ∈ eigenSubspace A hA P →
      v ∈ eigenSubspace (A.submatrix Subtype.val Subtype.val) (hA.submatrix Subtype.val) Q →
      u = submatrixEmbed x v → u ≠ 0 → v ≠ 0 → False) :
    (Finset.univ.filter fun i : ι => P (hA.eigenvalues i)).card +
      (Finset.univ.filter fun j : {y : ι // y ≠ x} =>
        Q ((hA.submatrix Subtype.val).eigenvalues j)).card ≤ Fintype.card ι := by
  let A' : Matrix {y : ι // y ≠ x} {y : ι // y ≠ x} ℝ := A.submatrix Subtype.val Subtype.val
  let hA' : A'.IsHermitian := hA.submatrix (Subtype.val : {y : ι // y ≠ x} → ι)
  let V := eigenSubspace A hA P
  let W := eigenSubspace A' hA' Q
  have hd : Disjoint V (W.map (submatrixEmbed x)) := by
    rw [Submodule.disjoint_def]
    intro u huV huU
    rcases Submodule.mem_map.mp huU with ⟨v, hvW, rfl⟩
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hu0 : submatrixEmbed x v ≠ 0 :=
        fun h => hv0 (submatrixEmbed_injective x (h.trans (map_zero (submatrixEmbed x)).symm))
      exact False.elim (hdisj (submatrixEmbed x v) v huV hvW rfl hu0 hv0)
  have hle := Submodule.finrank_add_finrank_le_of_disjoint hd
  have hW_map : Module.finrank ℝ (W.map (submatrixEmbed x)) = Module.finrank ℝ W := by
    have hrange : W.map (submatrixEmbed x) =
        LinearMap.range ((submatrixEmbed x).comp W.subtype) := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [hrange]
    exact LinearMap.finrank_range_of_inj ((submatrixEmbed_injective x).comp W.injective_subtype)
  rw [hW_map, finrank_eigenSubspace A hA P, finrank_eigenSubspace A' hA' Q,
    finrank_euclideanSpace] at hle
  exact hle

private lemma card_subtype_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι) :
    Fintype.card {y : ι // y ≠ x} = Fintype.card ι - 1 := by
  rw [Fintype.card_subtype]
  have h : Finset.univ.filter (fun y : ι => y ≠ x) = (Finset.univ : Finset ι).erase x := by
    ext y
    simp
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]

/-- Upper-tail Cauchy interlacing for a one-site principal submatrix of a real Hermitian matrix:
deleting one site reduces the count of eigenvalues `≤ c` by at most `1`. -/
theorem hermitian_card_le_submatrix_ge_sub_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (x : ι) (c : ℝ) :
    (Finset.univ.filter fun i : ι => hA.eigenvalues i ≤ c).card - 1 ≤
      (Finset.univ.filter fun j : {y : ι // y ≠ x} =>
        (hA.submatrix Subtype.val).eigenvalues j ≤ c).card := by
  let A' : Matrix {y : ι // y ≠ x} {y : ι // y ≠ x} ℝ := A.submatrix Subtype.val Subtype.val
  let hA' : A'.IsHermitian := hA.submatrix (Subtype.val : {y : ι // y ≠ x} → ι)
  have hsum :
      (Finset.univ.filter fun i : ι => hA.eigenvalues i ≤ c).card +
        (Finset.univ.filter fun j : {y : ι // y ≠ x} => c < hA'.eigenvalues j).card ≤
      Fintype.card ι := by
    have hraw := hermitian_disjoint_card_add_le A hA x (· ≤ c) (c < ·)
      fun u v hu hv huv _ hv0 => by
        have h1 := rayleigh_le_of_mem_eigenSubspace A hA c hu
        have h2 := rayleigh_gt_of_mem_eigenSubspace A' hA' c hv hv0
        rw [huv, inner_toEuclideanLin_submatrixEmbed, norm_sq_submatrixEmbed] at h1
        exact not_le_of_gt h2 h1
    have hEq₁ : (Finset.univ.filter fun i : ι => hA.eigenvalues i ≤ c) =
        (Finset.univ.filter fun i : ι => (· ≤ c) (hA.eigenvalues i)) :=
      Finset.filter_congr fun _ _ => Iff.rfl
    have hEq₂ : (Finset.univ.filter fun j : {y : ι // y ≠ x} => c < hA'.eigenvalues j) =
        (Finset.univ.filter fun j : {y : ι // y ≠ x} => (c < ·) (hA'.eigenvalues j)) :=
      Finset.filter_congr fun _ _ => Iff.rfl
    rw [hEq₁, hEq₂]
    exact hraw
  have hcompl :
      (Finset.univ.filter fun j : {y : ι // y ≠ x} => hA'.eigenvalues j ≤ c).card +
        (Finset.univ.filter fun j : {y : ι // y ≠ x} => c < hA'.eigenvalues j).card =
      Fintype.card {y : ι // y ≠ x} := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset {y : ι // y ≠ x}))
      (fun j => hA'.eigenvalues j ≤ c)
    have h2 : (Finset.univ.filter fun j : {y : ι // y ≠ x} => ¬ hA'.eigenvalues j ≤ c) =
        (Finset.univ.filter fun j : {y : ι // y ≠ x} => c < hA'.eigenvalues j) :=
      Finset.filter_congr fun _ _ => not_le
    rw [h2, Finset.card_univ] at h1
    exact h1
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨x⟩
  have hcard : Fintype.card {y : ι // y ≠ x} = Fintype.card ι - 1 := card_subtype_ne x
  omega

/-- Strict upper-tail Cauchy interlacing for a one-site principal submatrix:
deleting one site reduces the count of eigenvalues `< c` by at most `1`. -/
theorem hermitian_card_lt_submatrix_ge_sub_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (x : ι) (c : ℝ) :
    (Finset.univ.filter fun i : ι => hA.eigenvalues i < c).card - 1 ≤
      (Finset.univ.filter fun j : {y : ι // y ≠ x} =>
        (hA.submatrix Subtype.val).eigenvalues j < c).card := by
  let A' : Matrix {y : ι // y ≠ x} {y : ι // y ≠ x} ℝ := A.submatrix Subtype.val Subtype.val
  let hA' : A'.IsHermitian := hA.submatrix (Subtype.val : {y : ι // y ≠ x} → ι)
  have hsum :
      (Finset.univ.filter fun i : ι => hA.eigenvalues i < c).card +
        (Finset.univ.filter fun j : {y : ι // y ≠ x} => c ≤ hA'.eigenvalues j).card ≤
      Fintype.card ι := by
    have hraw := hermitian_disjoint_card_add_le A hA x (· < c) (c ≤ ·)
      fun u v hu hv huv hu0 _ => by
        have h1 := rayleigh_lt_of_mem_eigenSubspace A hA c hu hu0
        have h2 := rayleigh_ge_of_mem_eigenSubspace A' hA' c hv
        rw [huv, inner_toEuclideanLin_submatrixEmbed, norm_sq_submatrixEmbed] at h1
        exact not_le_of_gt h1 h2
    have hEq₁ : (Finset.univ.filter fun i : ι => hA.eigenvalues i < c) =
        (Finset.univ.filter fun i : ι => (· < c) (hA.eigenvalues i)) :=
      Finset.filter_congr fun _ _ => Iff.rfl
    have hEq₂ : (Finset.univ.filter fun j : {y : ι // y ≠ x} => c ≤ hA'.eigenvalues j) =
        (Finset.univ.filter fun j : {y : ι // y ≠ x} => (c ≤ ·) (hA'.eigenvalues j)) :=
      Finset.filter_congr fun _ _ => Iff.rfl
    rw [hEq₁, hEq₂]
    exact hraw
  have hcompl :
      (Finset.univ.filter fun j : {y : ι // y ≠ x} => hA'.eigenvalues j < c).card +
        (Finset.univ.filter fun j : {y : ι // y ≠ x} => c ≤ hA'.eigenvalues j).card =
      Fintype.card {y : ι // y ≠ x} := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset {y : ι // y ≠ x}))
      (fun j => hA'.eigenvalues j < c)
    have h2 : (Finset.univ.filter fun j : {y : ι // y ≠ x} => ¬ hA'.eigenvalues j < c) =
        (Finset.univ.filter fun j : {y : ι // y ≠ x} => c ≤ hA'.eigenvalues j) :=
      Finset.filter_congr fun _ _ => not_lt
    rw [h2, Finset.card_univ] at h1
    exact h1
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨x⟩
  have hcard : Fintype.card {y : ι // y ≠ x} = Fintype.card ι - 1 := card_subtype_ne x
  omega

/-- Lower-tail Cauchy interlacing: deleting one site cannot increase the count of eigenvalues `≤ c`. -/
theorem hermitian_card_le_submatrix_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (x : ι) (c : ℝ) :
    (Finset.univ.filter fun j : {y : ι // y ≠ x} =>
      (hA.submatrix Subtype.val).eigenvalues j ≤ c).card ≤
      (Finset.univ.filter fun i : ι => hA.eigenvalues i ≤ c).card := by
  let A' : Matrix {y : ι // y ≠ x} {y : ι // y ≠ x} ℝ := A.submatrix Subtype.val Subtype.val
  let hA' : A'.IsHermitian := hA.submatrix (Subtype.val : {y : ι // y ≠ x} → ι)
  have hsum :
      (Finset.univ.filter fun i : ι => c < hA.eigenvalues i).card +
        (Finset.univ.filter fun j : {y : ι // y ≠ x} => hA'.eigenvalues j ≤ c).card ≤
      Fintype.card ι := by
    have hraw := hermitian_disjoint_card_add_le A hA x (c < ·) (· ≤ c)
      fun u v hu hv huv hu0 _ => by
        have h1 := rayleigh_gt_of_mem_eigenSubspace A hA c hu hu0
        have h2 := rayleigh_le_of_mem_eigenSubspace A' hA' c hv
        rw [huv, inner_toEuclideanLin_submatrixEmbed, norm_sq_submatrixEmbed] at h1
        exact not_le_of_gt h1 h2
    have hEq₁ : (Finset.univ.filter fun i : ι => c < hA.eigenvalues i) =
        (Finset.univ.filter fun i : ι => (c < ·) (hA.eigenvalues i)) :=
      Finset.filter_congr fun _ _ => Iff.rfl
    have hEq₂ : (Finset.univ.filter fun j : {y : ι // y ≠ x} => hA'.eigenvalues j ≤ c) =
        (Finset.univ.filter fun j : {y : ι // y ≠ x} => (· ≤ c) (hA'.eigenvalues j)) :=
      Finset.filter_congr fun _ _ => Iff.rfl
    rw [hEq₁, hEq₂]
    exact hraw
  have hcompl :
      (Finset.univ.filter fun i : ι => hA.eigenvalues i ≤ c).card +
        (Finset.univ.filter fun i : ι => c < hA.eigenvalues i).card =
      Fintype.card ι := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ι))
      (fun i => hA.eigenvalues i ≤ c)
    have h2 : (Finset.univ.filter fun i : ι => ¬ hA.eigenvalues i ≤ c) =
        (Finset.univ.filter fun i : ι => c < hA.eigenvalues i) :=
      Finset.filter_congr fun _ _ => not_le
    rw [h2, Finset.card_univ] at h1
    exact h1
  omega

/-- Strict lower-tail Cauchy interlacing: deleting one site cannot increase the count of eigenvalues `< c`. -/
theorem hermitian_card_lt_submatrix_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (x : ι) (c : ℝ) :
    (Finset.univ.filter fun j : {y : ι // y ≠ x} =>
      (hA.submatrix Subtype.val).eigenvalues j < c).card ≤
      (Finset.univ.filter fun i : ι => hA.eigenvalues i < c).card := by
  let A' : Matrix {y : ι // y ≠ x} {y : ι // y ≠ x} ℝ := A.submatrix Subtype.val Subtype.val
  let hA' : A'.IsHermitian := hA.submatrix (Subtype.val : {y : ι // y ≠ x} → ι)
  have hsum :
      (Finset.univ.filter fun i : ι => c ≤ hA.eigenvalues i).card +
        (Finset.univ.filter fun j : {y : ι // y ≠ x} => hA'.eigenvalues j < c).card ≤
      Fintype.card ι := by
    have hraw := hermitian_disjoint_card_add_le A hA x (c ≤ ·) (· < c)
      fun u v hu hv huv _ hv0 => by
        have h1 := rayleigh_ge_of_mem_eigenSubspace A hA c hu
        have h2 := rayleigh_lt_of_mem_eigenSubspace A' hA' c hv hv0
        rw [huv, inner_toEuclideanLin_submatrixEmbed, norm_sq_submatrixEmbed] at h1
        exact not_le_of_gt h2 h1
    have hEq₁ : (Finset.univ.filter fun i : ι => c ≤ hA.eigenvalues i) =
        (Finset.univ.filter fun i : ι => (c ≤ ·) (hA.eigenvalues i)) :=
      Finset.filter_congr fun _ _ => Iff.rfl
    have hEq₂ : (Finset.univ.filter fun j : {y : ι // y ≠ x} => hA'.eigenvalues j < c) =
        (Finset.univ.filter fun j : {y : ι // y ≠ x} => (· < c) (hA'.eigenvalues j)) :=
      Finset.filter_congr fun _ _ => Iff.rfl
    rw [hEq₁, hEq₂]
    exact hraw
  have hcompl :
      (Finset.univ.filter fun i : ι => hA.eigenvalues i < c).card +
        (Finset.univ.filter fun i : ι => c ≤ hA.eigenvalues i).card =
      Fintype.card ι := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ι))
      (fun i => hA.eigenvalues i < c)
    have h2 : (Finset.univ.filter fun i : ι => ¬ hA.eigenvalues i < c) =
        (Finset.univ.filter fun i : ι => c ≤ hA.eigenvalues i) :=
      Finset.filter_congr fun _ _ => not_lt
    rw [h2, Finset.card_univ] at h1
    exact h1
  omega

private lemma card_filter_add_card_filter_eq
    {α : Type*} [Fintype α]
    (P Q R : α → Prop) [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (hdisj : ∀ i : α, ¬ (P i ∧ Q i))
    (hiff : ∀ i : α, P i ∨ Q i ↔ R i) :
    (Finset.univ.filter P).card + (Finset.univ.filter Q).card =
      (Finset.univ.filter R).card := by
  classical
  have hd : Disjoint (Finset.univ.filter P) (Finset.univ.filter Q) := by
    rw [Finset.disjoint_left]
    intro i hP hQ
    exact hdisj i ⟨(Finset.mem_filter.mp hP).2, (Finset.mem_filter.mp hQ).2⟩
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext i
  simp [hiff i]

private lemma hermitian_card_Icc_submatrix_ge_sub_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (x : ι)
    (a' b' : ℝ) (hab' : a' ≤ b') :
    (Finset.univ.filter fun i : ι =>
      a' ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ b').card - 1 ≤
      (Finset.univ.filter fun j : {y : ι // y ≠ x} =>
        a' ≤ (hA.submatrix Subtype.val).eigenvalues j ∧
        (hA.submatrix Subtype.val).eigenvalues j ≤ b').card := by
  let hA' := hA.submatrix (Subtype.val : {y : ι // y ≠ x} → ι)
  have h1 :
      (Finset.univ.filter fun i : ι => hA.eigenvalues i < a').card +
        (Finset.univ.filter fun i : ι => a' ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ b').card =
      (Finset.univ.filter fun i : ι => hA.eigenvalues i ≤ b').card := by
    refine card_filter_add_card_filter_eq _ _ _ (fun i ⟨hlo, hhi, _⟩ => by linarith) fun i => ?_
    constructor
    · rintro (hlo | ⟨_, hhi⟩)
      · linarith
      · exact hhi
    · intro hhi
      rcases lt_or_ge (hA.eigenvalues i) a' with hlo | hlo
      · exact Or.inl hlo
      · exact Or.inr ⟨hlo, hhi⟩
  have h2 :
      (Finset.univ.filter fun j : {y : ι // y ≠ x} => hA'.eigenvalues j < a').card +
        (Finset.univ.filter fun j : {y : ι // y ≠ x} =>
          a' ≤ hA'.eigenvalues j ∧ hA'.eigenvalues j ≤ b').card =
      (Finset.univ.filter fun j : {y : ι // y ≠ x} => hA'.eigenvalues j ≤ b').card := by
    refine card_filter_add_card_filter_eq _ _ _ (fun j ⟨hlo, hhi, _⟩ => by linarith) fun j => ?_
    constructor
    · rintro (hlo | ⟨_, hhi⟩)
      · linarith
      · exact hhi
    · intro hhi
      rcases lt_or_ge (hA'.eigenvalues j) a' with hlo | hlo
      · exact Or.inl hlo
      · exact Or.inr ⟨hlo, hhi⟩
  have hhi := hermitian_card_le_submatrix_ge_sub_one A hA x b'
  have hlo := hermitian_card_lt_submatrix_le A hA x a'
  omega

private lemma hermitian_card_Ico_submatrix_ge_sub_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (x : ι)
    (a' b' : ℝ) (hab' : a' ≤ b') :
    (Finset.univ.filter fun i : ι =>
      a' ≤ hA.eigenvalues i ∧ hA.eigenvalues i < b').card - 1 ≤
      (Finset.univ.filter fun j : {y : ι // y ≠ x} =>
        a' ≤ (hA.submatrix Subtype.val).eigenvalues j ∧
        (hA.submatrix Subtype.val).eigenvalues j < b').card := by
  let hA' := hA.submatrix (Subtype.val : {y : ι // y ≠ x} → ι)
  have h1 :
      (Finset.univ.filter fun i : ι => hA.eigenvalues i < a').card +
        (Finset.univ.filter fun i : ι => a' ≤ hA.eigenvalues i ∧ hA.eigenvalues i < b').card =
      (Finset.univ.filter fun i : ι => hA.eigenvalues i < b').card := by
    refine card_filter_add_card_filter_eq _ _ _ (fun i ⟨hlo, hhi, _⟩ => by linarith) fun i => ?_
    constructor
    · rintro (hlo | ⟨_, hhi⟩)
      · linarith
      · exact hhi
    · intro hhi
      rcases lt_or_ge (hA.eigenvalues i) a' with hlo | hlo
      · exact Or.inl hlo
      · exact Or.inr ⟨hlo, hhi⟩
  have h2 :
      (Finset.univ.filter fun j : {y : ι // y ≠ x} => hA'.eigenvalues j < a').card +
        (Finset.univ.filter fun j : {y : ι // y ≠ x} =>
          a' ≤ hA'.eigenvalues j ∧ hA'.eigenvalues j < b').card =
      (Finset.univ.filter fun j : {y : ι // y ≠ x} => hA'.eigenvalues j < b').card := by
    refine card_filter_add_card_filter_eq _ _ _ (fun j ⟨hlo, hhi, _⟩ => by linarith) fun j => ?_
    constructor
    · rintro (hlo | ⟨_, hhi⟩)
      · linarith
      · exact hhi
    · intro hhi
      rcases lt_or_ge (hA'.eigenvalues j) a' with hlo | hlo
      · exact Or.inl hlo
      · exact Or.inr ⟨hlo, hhi⟩
  have hhi := hermitian_card_lt_submatrix_ge_sub_one A hA x b'
  have hlo := hermitian_card_lt_submatrix_le A hA x a'
  omega

private lemma hermitian_card_Ioc_submatrix_ge_sub_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (x : ι)
    (a' b' : ℝ) (hab' : a' ≤ b') :
    (Finset.univ.filter fun i : ι =>
      a' < hA.eigenvalues i ∧ hA.eigenvalues i ≤ b').card - 1 ≤
      (Finset.univ.filter fun j : {y : ι // y ≠ x} =>
        a' < (hA.submatrix Subtype.val).eigenvalues j ∧
        (hA.submatrix Subtype.val).eigenvalues j ≤ b').card := by
  let hA' := hA.submatrix (Subtype.val : {y : ι // y ≠ x} → ι)
  have h1 :
      (Finset.univ.filter fun i : ι => hA.eigenvalues i ≤ a').card +
        (Finset.univ.filter fun i : ι => a' < hA.eigenvalues i ∧ hA.eigenvalues i ≤ b').card =
      (Finset.univ.filter fun i : ι => hA.eigenvalues i ≤ b').card := by
    refine card_filter_add_card_filter_eq _ _ _ (fun i ⟨hlo, hhi, _⟩ => by linarith) fun i => ?_
    constructor
    · rintro (hlo | ⟨_, hhi⟩)
      · linarith
      · exact hhi
    · intro hhi
      rcases le_or_gt (hA.eigenvalues i) a' with hlo | hlo
      · exact Or.inl hlo
      · exact Or.inr ⟨hlo, hhi⟩
  have h2 :
      (Finset.univ.filter fun j : {y : ι // y ≠ x} => hA'.eigenvalues j ≤ a').card +
        (Finset.univ.filter fun j : {y : ι // y ≠ x} =>
          a' < hA'.eigenvalues j ∧ hA'.eigenvalues j ≤ b').card =
      (Finset.univ.filter fun j : {y : ι // y ≠ x} => hA'.eigenvalues j ≤ b').card := by
    refine card_filter_add_card_filter_eq _ _ _ (fun j ⟨hlo, hhi, _⟩ => by linarith) fun j => ?_
    constructor
    · rintro (hlo | ⟨_, hhi⟩)
      · linarith
      · exact hhi
    · intro hhi
      rcases le_or_gt (hA'.eigenvalues j) a' with hlo | hlo
      · exact Or.inl hlo
      · exact Or.inr ⟨hlo, hhi⟩
  have hhi := hermitian_card_le_submatrix_ge_sub_one A hA x b'
  have hlo := hermitian_card_le_submatrix_le A hA x a'
  omega

private lemma hermitian_card_Ioo_submatrix_ge_sub_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (x : ι)
    (a' b' : ℝ) (hab' : a' ≤ b') :
    (Finset.univ.filter fun i : ι =>
      a' < hA.eigenvalues i ∧ hA.eigenvalues i < b').card - 1 ≤
      (Finset.univ.filter fun j : {y : ι // y ≠ x} =>
        a' < (hA.submatrix Subtype.val).eigenvalues j ∧
        (hA.submatrix Subtype.val).eigenvalues j < b').card := by
  by_cases hlt : a' < b'
  · let hA' := hA.submatrix (Subtype.val : {y : ι // y ≠ x} → ι)
    have h1 :
        (Finset.univ.filter fun i : ι => hA.eigenvalues i ≤ a').card +
          (Finset.univ.filter fun i : ι => a' < hA.eigenvalues i ∧ hA.eigenvalues i < b').card =
        (Finset.univ.filter fun i : ι => hA.eigenvalues i < b').card := by
      refine card_filter_add_card_filter_eq _ _ _ (fun i ⟨hlo, hhi, _⟩ => by linarith) fun i => ?_
      constructor
      · rintro (hlo | ⟨_, hhi⟩)
        · linarith
        · exact hhi
      · intro hhi
        rcases le_or_gt (hA.eigenvalues i) a' with hlo | hlo
        · exact Or.inl hlo
        · exact Or.inr ⟨hlo, hhi⟩
    have h2 :
        (Finset.univ.filter fun j : {y : ι // y ≠ x} => hA'.eigenvalues j ≤ a').card +
          (Finset.univ.filter fun j : {y : ι // y ≠ x} =>
            a' < hA'.eigenvalues j ∧ hA'.eigenvalues j < b').card =
        (Finset.univ.filter fun j : {y : ι // y ≠ x} => hA'.eigenvalues j < b').card := by
      refine card_filter_add_card_filter_eq _ _ _ (fun j ⟨hlo, hhi, _⟩ => by linarith) fun j => ?_
      constructor
      · rintro (hlo | ⟨_, hhi⟩)
        · linarith
        · exact hhi
      · intro hhi
        rcases le_or_gt (hA'.eigenvalues j) a' with hlo | hlo
        · exact Or.inl hlo
        · exact Or.inr ⟨hlo, hhi⟩
    have hhi := hermitian_card_lt_submatrix_ge_sub_one A hA x b'
    have hlo := hermitian_card_le_submatrix_le A hA x a'
    omega
  · have hemp :
        (Finset.univ.filter fun i : ι =>
          a' < hA.eigenvalues i ∧ hA.eigenvalues i < b') = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨h1, h2⟩
      linarith
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

private lemma hermitian_card_filter_eq_of_charpoly_eq
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {M₁ : Matrix α α ℝ} {M₂ : Matrix β β ℝ}
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian)
    (hchar : M₁.charpoly = M₂.charpoly)
    (P : ℝ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i : α => P (hM₁.eigenvalues i)).card =
      (Finset.univ.filter fun j : β => P (hM₂.eigenvalues j)).card := by
  have hroots :
      Multiset.map hM₁.eigenvalues (Finset.univ : Finset α).val =
        Multiset.map hM₂.eigenvalues (Finset.univ : Finset β).val := by
    have h1 := hM₁.roots_charpoly_eq_eigenvalues
    have h2 := hM₂.roots_charpoly_eq_eigenvalues
    rw [RCLike.ofReal_real_eq_id, Function.id_comp] at h1 h2
    rw [← h1, hchar, h2]
  have hcard := congr_arg (fun m : Multiset ℝ => Multiset.card (Multiset.filter P m)) hroots
  rw [Multiset.filter_map, Multiset.filter_map, Multiset.card_map, Multiset.card_map,
    ← Finset.filter_val, ← Finset.filter_val, Finset.card_val, Finset.card_val] at hcard
  have heq₁ : (Finset.univ : Finset α).filter (fun i => P (hM₁.eigenvalues i)) =
      (Finset.univ : Finset α).filter (P ∘ hM₁.eigenvalues) :=
    Finset.filter_congr fun _ _ => Iff.rfl
  have heq₂ : (Finset.univ : Finset β).filter (fun j => P (hM₂.eigenvalues j)) =
      (Finset.univ : Finset β).filter (P ∘ hM₂.eigenvalues) :=
    Finset.filter_congr fun _ _ => Iff.rfl
  rw [heq₁, heq₂, hcard]

/-- Concrete Cauchy interlacing for any bounded interval `J` on the unfolded eigenvalues of a
principal minor `H_S` of `andersonMatrix L V`: deleting one site `x ∈ S` lowers the count
in `J` by at most `1`. -/
theorem unfoldedMinorCount_erase_ge_sub_one (L : ℕ) [NeZero L] (V : Torus3 L → ℝ)
    (S : Finset (Torus3 L)) (x : Torus3 L) (hx : x ∈ S)
    (E rhoE : ℝ) (hrho : 0 < rhoE) (J : BoundedInterval) :
    unfoldedMinorCount L S E rhoE J V - 1 ≤
      unfoldedMinorCount L (S.erase x) E rhoE J V := by
  let A := principalMinorMatrix L V S
  let hA := principalMinorMatrix_isHermitian L V S
  let x₀ : {z : Torus3 L // z ∈ S} := ⟨x, hx⟩
  let A' : Matrix {y : {z : Torus3 L // z ∈ S} // y ≠ x₀}
      {y : {z : Torus3 L // z ∈ S} // y ≠ x₀} ℝ :=
    A.submatrix Subtype.val Subtype.val
  let hA' : A'.IsHermitian := hA.submatrix
    (Subtype.val : {y : {z : Torus3 L // z ∈ S} // y ≠ x₀} → {z : Torus3 L // z ∈ S})
  let B := principalMinorMatrix L V (S.erase x)
  let hB := principalMinorMatrix_isHermitian L V (S.erase x)
  let e : {y : {z : Torus3 L // z ∈ S} // y ≠ x₀} ≃ {z : Torus3 L // z ∈ S.erase x} :=
    { toFun := fun y =>
        ⟨y.1.1, Finset.mem_erase.mpr ⟨fun h => y.2 (Subtype.ext h), y.1.2⟩⟩
      invFun := fun z =>
        ⟨⟨z.1, Finset.mem_of_mem_erase z.2⟩,
          fun h => (Finset.mem_erase.mp z.2).1 (congr_arg Subtype.val h)⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  have hreindex : Matrix.reindex e e A' = B := by
    ext z₁ z₂
    rfl
  have hchar : A'.charpoly = B.charpoly := by
    rw [← hreindex, Matrix.charpoly_reindex]
  let scale : ℝ := (torusSites L : ℝ) * rhoE
  have hLpos : 0 < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hNpos : 0 < (torusSites L : ℝ) := by
    unfold torusSites
    rw [Nat.cast_pow]
    exact pow_pos hLpos 3
  have hscale : 0 < scale := mul_pos hNpos hrho
  have hscale_ne : scale ≠ 0 := ne_of_gt hscale
  let a' : ℝ := E + J.a / scale
  let b' : ℝ := E + J.b / scale
  have ha0 : scale * (J.a / scale) = J.a := mul_div_cancel₀ J.a hscale_ne
  have hb0 : scale * (J.b / scale) = J.b := mul_div_cancel₀ J.b hscale_ne
  have ha_id (lam : ℝ) : scale * (lam - a') = scale * (lam - E) - J.a := by
    calc scale * (lam - a')
      _ = scale * (lam - E) - scale * (J.a / scale) := by dsimp only [a']; ring
      _ = scale * (lam - E) - J.a := by rw [ha0]
  have hb_id (lam : ℝ) : scale * (b' - lam) = J.b - scale * (lam - E) := by
    calc scale * (b' - lam)
      _ = scale * (J.b / scale) - scale * (lam - E) := by dsimp only [b']; ring
      _ = J.b - scale * (lam - E) := by rw [hb0]
  have hab' : a' ≤ b' := by
    by_contra hlt
    have hpos : 0 < scale * (a' - b') := mul_pos hscale (by linarith)
    have hid : scale * (a' - b') = J.a - J.b := by
      calc scale * (a' - b')
        _ = scale * (J.a / scale) - scale * (J.b / scale) := by dsimp only [a', b']; ring
        _ = J.a - J.b := by rw [ha0, hb0]
    linarith [J.hab]
  have ha_le (lam : ℝ) : J.a ≤ scale * (lam - E) ↔ a' ≤ lam := by
    constructor
    · intro h
      by_contra hlt
      have hpos : 0 < scale * (a' - lam) := mul_pos hscale (by linarith)
      have hid : scale * (a' - lam) = -(scale * (lam - a')) := by ring
      linarith [ha_id lam]
    · intro h
      have hnn : 0 ≤ scale * (lam - a') := mul_nonneg (le_of_lt hscale) (by linarith)
      linarith [ha_id lam]
  have ha_lt (lam : ℝ) : J.a < scale * (lam - E) ↔ a' < lam := by
    constructor
    · intro h
      by_contra hle
      have hnn : 0 ≤ scale * (a' - lam) := mul_nonneg (le_of_lt hscale) (by linarith)
      have hid : scale * (a' - lam) = -(scale * (lam - a')) := by ring
      linarith [ha_id lam]
    · intro h
      have hpos : 0 < scale * (lam - a') := mul_pos hscale (by linarith)
      linarith [ha_id lam]
  have hb_le (lam : ℝ) : scale * (lam - E) ≤ J.b ↔ lam ≤ b' := by
    constructor
    · intro h
      by_contra hlt
      have hpos : 0 < scale * (lam - b') := mul_pos hscale (by linarith)
      have hid : scale * (lam - b') = -(scale * (b' - lam)) := by ring
      linarith [hb_id lam]
    · intro h
      have hnn : 0 ≤ scale * (b' - lam) := mul_nonneg (le_of_lt hscale) (by linarith)
      linarith [hb_id lam]
  have hb_lt (lam : ℝ) : scale * (lam - E) < J.b ↔ lam < b' := by
    constructor
    · intro h
      by_contra hle
      have hnn : 0 ≤ scale * (lam - b') := mul_nonneg (le_of_lt hscale) (by linarith)
      have hid : scale * (lam - b') = -(scale * (b' - lam)) := by ring
      linarith [hb_id lam]
    · intro h
      have hpos : 0 < scale * (b' - lam) := mul_pos hscale (by linarith)
      linarith [hb_id lam]
  let I_J : Set ℝ := {lam : ℝ | (torusSites L : ℝ) * rhoE * (lam - E) ∈ J.toSet}
  have hcount_eq :
      ∀ (T : Finset (Torus3 L)) (P : ℝ → Prop) [DecidablePred P],
        (∀ lam : ℝ, lam ∈ I_J ↔ P lam) →
        unfoldedMinorCount L T E rhoE J V =
          (Finset.univ.filter fun i : {z : Torus3 L // z ∈ T} =>
            P ((principalMinorMatrix_isHermitian L V T).eigenvalues i)).card := by
    intro T P _ hP
    unfold unfoldedMinorCount minorEigenvalueCount minorEigenvalues
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hP _
  have hErase_eq :
      ∀ (P : ℝ → Prop) [DecidablePred P],
        (∀ lam : ℝ, lam ∈ I_J ↔ P lam) →
        unfoldedMinorCount L (S.erase x) E rhoE J V =
          (Finset.univ.filter fun j : {y : {z : Torus3 L // z ∈ S} // y ≠ x₀} =>
            P (hA'.eigenvalues j)).card := by
    intro P _ hP
    rw [hcount_eq (S.erase x) P hP]
    exact (hermitian_card_filter_eq_of_charpoly_eq hA' hB hchar P).symm
  cases hlc : J.leftClosed <;> cases hrc : J.rightClosed
  · have hmem (lam : ℝ) : lam ∈ I_J ↔ a' < lam ∧ lam < b' := by
      change (if J.leftClosed = true then J.a ≤ scale * (lam - E) else J.a < scale * (lam - E)) ∧
        (if J.rightClosed = true then scale * (lam - E) ≤ J.b else scale * (lam - E) < J.b) ↔ _
      rw [if_neg (by rw [hlc]; decide), if_neg (by rw [hrc]; decide), ha_lt, hb_lt]
    rw [hcount_eq S (fun r => a' < r ∧ r < b') hmem,
      hErase_eq (fun r => a' < r ∧ r < b') hmem]
    have h1 : (Finset.univ.filter fun i : {z : Torus3 L // z ∈ S} =>
        (fun r => a' < r ∧ r < b') (hA.eigenvalues i)) =
        (Finset.univ.filter fun i : {z : Torus3 L // z ∈ S} =>
          a' < hA.eigenvalues i ∧ hA.eigenvalues i < b') :=
      Finset.filter_congr fun _ _ => Iff.rfl
    have h2 : (Finset.univ.filter fun j : {y : {z : Torus3 L // z ∈ S} // y ≠ x₀} =>
        (fun r => a' < r ∧ r < b') (hA'.eigenvalues j)) =
        (Finset.univ.filter fun j : {y : {z : Torus3 L // z ∈ S} // y ≠ x₀} =>
          a' < hA'.eigenvalues j ∧ hA'.eigenvalues j < b') :=
      Finset.filter_congr fun _ _ => Iff.rfl
    rw [h1, h2]
    exact hermitian_card_Ioo_submatrix_ge_sub_one A hA x₀ a' b' hab'
  · have hmem (lam : ℝ) : lam ∈ I_J ↔ a' < lam ∧ lam ≤ b' := by
      change (if J.leftClosed = true then J.a ≤ scale * (lam - E) else J.a < scale * (lam - E)) ∧
        (if J.rightClosed = true then scale * (lam - E) ≤ J.b else scale * (lam - E) < J.b) ↔ _
      rw [if_neg (by rw [hlc]; decide), if_pos hrc, ha_lt, hb_le]
    rw [hcount_eq S (fun r => a' < r ∧ r ≤ b') hmem,
      hErase_eq (fun r => a' < r ∧ r ≤ b') hmem]
    have h1 : (Finset.univ.filter fun i : {z : Torus3 L // z ∈ S} =>
        (fun r => a' < r ∧ r ≤ b') (hA.eigenvalues i)) =
        (Finset.univ.filter fun i : {z : Torus3 L // z ∈ S} =>
          a' < hA.eigenvalues i ∧ hA.eigenvalues i ≤ b') :=
      Finset.filter_congr fun _ _ => Iff.rfl
    have h2 : (Finset.univ.filter fun j : {y : {z : Torus3 L // z ∈ S} // y ≠ x₀} =>
        (fun r => a' < r ∧ r ≤ b') (hA'.eigenvalues j)) =
        (Finset.univ.filter fun j : {y : {z : Torus3 L // z ∈ S} // y ≠ x₀} =>
          a' < hA'.eigenvalues j ∧ hA'.eigenvalues j ≤ b') :=
      Finset.filter_congr fun _ _ => Iff.rfl
    rw [h1, h2]
    exact hermitian_card_Ioc_submatrix_ge_sub_one A hA x₀ a' b' hab'
  · have hmem (lam : ℝ) : lam ∈ I_J ↔ a' ≤ lam ∧ lam < b' := by
      change (if J.leftClosed = true then J.a ≤ scale * (lam - E) else J.a < scale * (lam - E)) ∧
        (if J.rightClosed = true then scale * (lam - E) ≤ J.b else scale * (lam - E) < J.b) ↔ _
      rw [if_pos hlc, if_neg (by rw [hrc]; decide), ha_le, hb_lt]
    rw [hcount_eq S (fun r => a' ≤ r ∧ r < b') hmem,
      hErase_eq (fun r => a' ≤ r ∧ r < b') hmem]
    have h1 : (Finset.univ.filter fun i : {z : Torus3 L // z ∈ S} =>
        (fun r => a' ≤ r ∧ r < b') (hA.eigenvalues i)) =
        (Finset.univ.filter fun i : {z : Torus3 L // z ∈ S} =>
          a' ≤ hA.eigenvalues i ∧ hA.eigenvalues i < b') :=
      Finset.filter_congr fun _ _ => Iff.rfl
    have h2 : (Finset.univ.filter fun j : {y : {z : Torus3 L // z ∈ S} // y ≠ x₀} =>
        (fun r => a' ≤ r ∧ r < b') (hA'.eigenvalues j)) =
        (Finset.univ.filter fun j : {y : {z : Torus3 L // z ∈ S} // y ≠ x₀} =>
          a' ≤ hA'.eigenvalues j ∧ hA'.eigenvalues j < b') :=
      Finset.filter_congr fun _ _ => Iff.rfl
    rw [h1, h2]
    exact hermitian_card_Ico_submatrix_ge_sub_one A hA x₀ a' b' hab'
  · have hmem (lam : ℝ) : lam ∈ I_J ↔ a' ≤ lam ∧ lam ≤ b' := by
      change (if J.leftClosed = true then J.a ≤ scale * (lam - E) else J.a < scale * (lam - E)) ∧
        (if J.rightClosed = true then scale * (lam - E) ≤ J.b else scale * (lam - E) < J.b) ↔ _
      rw [if_pos hlc, if_pos hrc, ha_le, hb_le]
    rw [hcount_eq S (fun r => a' ≤ r ∧ r ≤ b') hmem,
      hErase_eq (fun r => a' ≤ r ∧ r ≤ b') hmem]
    have h1 : (Finset.univ.filter fun i : {z : Torus3 L // z ∈ S} =>
        (fun r => a' ≤ r ∧ r ≤ b') (hA.eigenvalues i)) =
        (Finset.univ.filter fun i : {z : Torus3 L // z ∈ S} =>
          a' ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ b') :=
      Finset.filter_congr fun _ _ => Iff.rfl
    have h2 : (Finset.univ.filter fun j : {y : {z : Torus3 L // z ∈ S} // y ≠ x₀} =>
        (fun r => a' ≤ r ∧ r ≤ b') (hA'.eigenvalues j)) =
        (Finset.univ.filter fun j : {y : {z : Torus3 L // z ∈ S} // y ≠ x₀} =>
          a' ≤ hA'.eigenvalues j ∧ hA'.eigenvalues j ≤ b') :=
      Finset.filter_congr fun _ _ => Iff.rfl
    rw [h1, h2]
    exact hermitian_card_Icc_submatrix_ge_sub_one A hA x₀ a' b' hab'

/-- Diagonal spectral mass summed over all retained sites `x ∈ S` equals the total eigenvalue
count of `H_S` in `I`. -/
theorem sum_siteSpectralMass_eq_minorEigenvalueCount (L : ℕ) (V : Torus3 L → ℝ)
    (S : Finset (Torus3 L)) (I : Set ℝ) :
    ∑ x : {y : Torus3 L // y ∈ S}, siteSpectralMass L V S x I =
      (minorEigenvalueCount L V S I : ℝ) := by
  letI := Classical.decPred (· ∈ I)
  unfold siteSpectralMass minorEigenvalueCount siteSpectralWeight
  rw [Finset.sum_comm]
  have hunit (i : {x // x ∈ S}) :
      ∑ x : {y : Torus3 L // y ∈ S},
        ((principalMinorMatrix_isHermitian L V S).eigenvectorBasis i x) ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq,
      (principalMinorMatrix_isHermitian L V S).eigenvectorBasis.norm_eq_one, one_pow]
  have hinner (i : {x // x ∈ S}) :
      (∑ x : {y : Torus3 L // y ∈ S},
        if minorEigenvalues L V S i ∈ I then
          ((principalMinorMatrix_isHermitian L V S).eigenvectorBasis i x) ^ 2
        else 0) =
      if minorEigenvalues L V S i ∈ I then (1 : ℝ) else 0 := by
    by_cases hi : minorEigenvalues L V S i ∈ I
    · simp only [if_pos hi, hunit i]
    · simp only [if_neg hi, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun i _ => hinner i,
    Finset.sum_boole (fun i : {x // x ∈ S} => minorEigenvalues L V S i ∈ I)]

private lemma siteSpectralMass_nonneg (L : ℕ) (V : Torus3 L → ℝ)
    (S : Finset (Torus3 L)) (x : {y : Torus3 L // y ∈ S}) (I : Set ℝ) :
    0 ≤ siteSpectralMass L V S x I := by
  unfold siteSpectralMass siteSpectralWeight
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

private lemma fallingFactorial_succ_eq (m k : ℕ) :
    fallingFactorial m (k + 1) = m * fallingFactorial (m - 1) k := by
  cases m with
  | zero =>
      rw [fallingFactorial, Nat.zero_descFactorial_succ, Nat.zero_mul]
  | succ n =>
      rw [fallingFactorial, fallingFactorial, Nat.add_sub_cancel, Nat.succ_descFactorial_succ]

private lemma fallingFactorial_mono_left {a b : ℕ} (h : a ≤ b) :
    ∀ k : ℕ, fallingFactorial a k ≤ fallingFactorial b k
  | 0 => le_rfl
  | k + 1 => Nat.mul_le_mul (Nat.sub_le_sub_right h k) (fallingFactorial_mono_left h k)

/-- Pointwise deterministic falling-factorial interlacing bound for Lemma 6.1:
`(M_J(H_S))_{k+1} ≤ ∑_{x ∈ S} μ_{S,x}(I_J) · (M_J(H_{S \ {x}}))_k`. -/
theorem fallingFactorial_unfoldedMinorCount_le_sum (L : ℕ) [NeZero L] (V : Torus3 L → ℝ)
    (S : Finset (Torus3 L)) (E rhoE : ℝ) (hrho : 0 < rhoE) (J : BoundedInterval) (k : ℕ) :
    (fallingFactorial (unfoldedMinorCount L S E rhoE J V) (k + 1) : ℝ) ≤
      ∑ x : {y : Torus3 L // y ∈ S},
        siteSpectralMass L V S x
          {lam : ℝ | (torusSites L : ℝ) * rhoE * (lam - E) ∈ J.toSet} *
          (fallingFactorial (unfoldedMinorCount L (S.erase x.1) E rhoE J V) k : ℝ) := by
  let I_J : Set ℝ := {lam : ℝ | (torusSites L : ℝ) * rhoE * (lam - E) ∈ J.toSet}
  let M : ℕ := unfoldedMinorCount L S E rhoE J V
  have hM_eq : (M : ℝ) = ∑ x : {y : Torus3 L // y ∈ S}, siteSpectralMass L V S x I_J :=
    (sum_siteSpectralMass_eq_minorEigenvalueCount L V S I_J).symm
  calc
    (fallingFactorial M (k + 1) : ℝ)
      = (M : ℝ) * (fallingFactorial (M - 1) k : ℝ) := by
          rw [fallingFactorial_succ_eq, Nat.cast_mul]
    _ = (∑ x : {y : Torus3 L // y ∈ S}, siteSpectralMass L V S x I_J) *
          (fallingFactorial (M - 1) k : ℝ) := by
          rw [hM_eq]
    _ = ∑ x : {y : Torus3 L // y ∈ S},
          siteSpectralMass L V S x I_J * (fallingFactorial (M - 1) k : ℝ) := by
          rw [Finset.sum_mul]
    _ ≤ ∑ x : {y : Torus3 L // y ∈ S},
          siteSpectralMass L V S x I_J *
            (fallingFactorial (unfoldedMinorCount L (S.erase x.1) E rhoE J V) k : ℝ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hinter : M - 1 ≤ unfoldedMinorCount L (S.erase x.1) E rhoE J V :=
            unfoldedMinorCount_erase_ge_sub_one L V S x.1 x.2 E rhoE hrho J
          have hff : (fallingFactorial (M - 1) k : ℝ) ≤
              (fallingFactorial (unfoldedMinorCount L (S.erase x.1) E rhoE J V) k : ℝ) :=
            Nat.cast_le.mpr (fallingFactorial_mono_left hinter k)
          exact mul_le_mul_of_nonneg_left hff (siteSpectralMass_nonneg L V S x I_J)

end Anderson3DGOE.Concrete
