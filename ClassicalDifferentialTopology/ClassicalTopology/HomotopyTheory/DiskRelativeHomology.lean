import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.RelativeHomologyFunctoriality
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.RelativeHomologyEmptyAndHomeomorph
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.CylinderProjectionHomology
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.DiskSphereHomology

universe v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Metric Topology
open scoped unitInterval Topology
open ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)
  {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
  {A₁ U₁ : Set X₁} {A₂ U₂ : Set X₂}
  (hA₁ : IsClosed A₁) (hU₁ : IsOpen U₁) (hAU₁ : A₁ ⊆ U₁)
  (hH₁ : ∀ k, IsIso (singularHomologyMap C R (subspaceInclusionOfSubset (X := TopCat.of X₁) hAU₁) k))
  (hA₂ : IsClosed A₂) (hU₂ : IsOpen U₂) (hAU₂ : A₂ ⊆ U₂)
  (hH₂ : ∀ k, IsIso (singularHomologyMap C R (subspaceInclusionOfSubset (X := TopCat.of X₂) hAU₂) k))
  (m : C(X₁, X₂)) (hmA : MapsTo m A₁ A₂) (hmU : MapsTo m U₁ U₂) (hmc : ∀ y, y ∉ A₁ → m y ∉ A₂)

def complMap : TopCat.of ↥(A₁ᶜ) ⟶ TopCat.of ↥(A₂ᶜ) :=
  TopCat.ofHom ⟨fun y => ⟨m y.1, hmc y.1 y.2⟩, (m.continuous.comp continuous_subtype_val).subtype_mk _⟩

def interComplMap : TopCat.of ↥(U₁ ∩ A₁ᶜ) ⟶ TopCat.of ↥(U₂ ∩ A₂ᶜ) :=
  TopCat.ofHom ⟨fun y => ⟨m y.1, hmU y.2.1, hmc y.1 y.2.2⟩,
    (m.continuous.comp continuous_subtype_val).subtype_mk _⟩

lemma interInclusionRight_comp_complMap :
    interInclusionRight (X := TopCat.of X₁) U₁ A₁ᶜ ≫ complMap m hmc =
      interComplMap m hmU hmc ≫ interInclusionRight (X := TopCat.of X₂) U₂ A₂ᶜ := rfl

theorem relativeSingularHomologyLocalizationIso_hom_naturality (k : ℕ) :
    (relativeSingularHomologyLocalizationIso C R (TopCat.of X₁) hA₁ hU₁ hAU₁ hH₁ k).hom ≫
        relativeSingularHomologyMap C R _ _ (interComplMap m hmU hmc) (complMap m hmc) (interInclusionRight_comp_complMap m hmU hmc) k =
      relativeSingularHomologyMapOfMapsTo C R m hmA k ≫
        (relativeSingularHomologyLocalizationIso C R (TopCat.of X₂) hA₂ hU₂ hAU₂ hH₂ k).hom := by
  let E₁ := relativeSingularHomologyMap C R (interInclusionRight (X := TopCat.of X₁) U₁ A₁ᶜ) (subspaceInclusion (TopCat.of X₁) U₁)
    (subspaceInclusionOfSubset Set.inter_subset_left) (subspaceInclusion (TopCat.of X₁) A₁ᶜ) rfl k
  let E₂ := relativeSingularHomologyMap C R (interInclusionRight (X := TopCat.of X₂) U₂ A₂ᶜ) (subspaceInclusion (TopCat.of X₂) U₂)
    (subspaceInclusionOfSubset Set.inter_subset_left) (subspaceInclusion (TopCat.of X₂) A₂ᶜ) rfl k
  haveI : IsIso E₂ := by
    change IsIso (relativeSingularHomologyMap C R _ _ _ _ _ k)
    rw [← excisionIso_hom C R (TopCat.of X₂) U₂ A₂ᶜ hU₂ hA₂.isOpen_compl
      (union_compl_eq_univ_of_subset (TopCat.of X₂) hAU₂) k]
    infer_instance
  rw [← cancel_mono E₂, Category.assoc, Category.assoc]
  have h₂ : (relativeSingularHomologyLocalizationIso C R (TopCat.of X₂) hA₂ hU₂ hAU₂ hH₂ k).hom ≫ E₂ =
      relativeSingularHomologyMapOfSubset C R (TopCat.of X₂) hAU₂ k :=
    relativeSingularHomologyLocalizationIso_hom_comp_excision C R (TopCat.of X₂) hA₂ hU₂ hAU₂ hH₂ k
  have h₁ : (relativeSingularHomologyLocalizationIso C R (TopCat.of X₁) hA₁ hU₁ hAU₁ hH₁ k).hom ≫ E₁ =
      relativeSingularHomologyMapOfSubset C R (TopCat.of X₁) hAU₁ k :=
    relativeSingularHomologyLocalizationIso_hom_comp_excision C R (TopCat.of X₁) hA₁ hU₁ hAU₁ hH₁ k
  have h₃ : relativeSingularHomologyMap C R _ _ (interComplMap m hmU hmc) (complMap m hmc) (interInclusionRight_comp_complMap m hmU hmc) k ≫ E₂ =
      E₁ ≫ relativeSingularHomologyMapOfMapsTo C R m hmU k := by
    change relativeSingularHomologyMap C R _ _ _ _ _ k ≫ relativeSingularHomologyMap C R _ _ _ _ _ k =
      relativeSingularHomologyMap C R _ _ _ _ _ k ≫ relativeSingularHomologyMap C R _ _ _ _ _ k
    rw [relativeSingularHomologyMap_comp, relativeSingularHomologyMap_comp]
    · exact relativeSingularHomologyMap_congr C R _ _ rfl rfl _ _ k
    all_goals rfl
  rw [h₂, h₃, reassoc_of% h₁, relativeSingularHomologyMapOfSubset, relativeSingularHomologyMapOfSubset, relativeSingularHomologyMapOfMapsTo,
    relativeSingularHomologyMapOfMapsTo, relativeSingularHomologyMap_comp, relativeSingularHomologyMap_comp]
  · exact relativeSingularHomologyMap_congr C R _ _ rfl rfl _ _ k
  all_goals rfl

end

section

variable (N : ℕ)

def puncturedDisk : Set (disk N) := {x | (x : EuclideanSpace ℝ (Fin N)) ≠ 0}

@[simp] lemma mem_puncturedDisk {x : disk N} : x ∈ puncturedDisk N ↔ (x : EuclideanSpace ℝ (Fin N)) ≠ 0 :=
  Iff.rfl

lemma isOpen_puncturedDisk : IsOpen (puncturedDisk N) :=
  isOpen_compl_singleton.preimage continuous_subtype_val

lemma isClosed_diskBoundary : IsClosed (diskBoundary N) :=
  isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const

lemma diskBoundary_subset_puncturedDisk : diskBoundary N ⊆ puncturedDisk N := fun x hx => by
  rw [mem_diskBoundary] at hx
  rw [mem_puncturedDisk, ← norm_ne_zero_iff, hx]; exact one_ne_zero

lemma norm_lt_one_of_notMem_diskBoundary {x : disk N} (hx : x ∉ diskBoundary N) :
    ‖(x : EuclideanSpace ℝ (Fin N))‖ < 1 :=
  lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.2) hx

def puncturedDiskRetraction : C(↥(puncturedDisk N), ↥(diskBoundary N)) where
  toFun x := ⟨⟨‖(x.1 : EuclideanSpace ℝ (Fin N))‖⁻¹ • (x.1 : EuclideanSpace ℝ (Fin N)), by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2)]⟩,
    by rw [mem_diskBoundary, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2)]⟩
  continuous_toFun := by
    refine ((Continuous.fun_smul ?_ (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
    exact (continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)).inv₀
      fun x => norm_ne_zero_iff.mpr x.2

def diskBoundaryHomotopyEquivPuncturedDisk : ContinuousMap.HomotopyEquiv ↥(diskBoundary N) ↥(puncturedDisk N) where
  toFun := ⟨Set.inclusion (diskBoundary_subset_puncturedDisk N), continuous_inclusion _⟩
  invFun := puncturedDiskRetraction N
  left_inv := by
    have : (puncturedDiskRetraction N).comp ⟨Set.inclusion (diskBoundary_subset_puncturedDisk N), continuous_inclusion _⟩ =
        ContinuousMap.id _ := by
      ext x : 1
      apply Subtype.ext; apply Subtype.ext
      change ‖(x.1 : EuclideanSpace ℝ (Fin N))‖⁻¹ • (x.1 : EuclideanSpace ℝ (Fin N)) = x.1
      rw [mem_diskBoundary.mp x.2, inv_one, one_smul]
    rw [this]
  right_inv :=
    ⟨{ toFun := fun p => ⟨⟨((1 - (p.1 : ℝ)) * ‖(p.2.1 : EuclideanSpace ℝ (Fin N))‖⁻¹ + p.1) •
            (p.2.1 : EuclideanSpace ℝ (Fin N)), by
          have hx : (p.2.1 : EuclideanSpace ℝ (Fin N)) ≠ 0 := p.2.2
          have hn : 0 < ‖(p.2.1 : EuclideanSpace ℝ (Fin N))‖ := norm_pos_iff.mpr hx
          have h1 : ‖(p.2.1 : EuclideanSpace ℝ (Fin N))‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.1.2
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg
            (add_nonneg (mul_nonneg (sub_nonneg.mpr p.1.2.2) (inv_nonneg.mpr (norm_nonneg _))) p.1.2.1)]
          rw [add_mul, mul_assoc, inv_mul_cancel₀ hn.ne', mul_one]
          nlinarith [p.1.2.1, p.1.2.2]⟩, by
          have hx : (p.2.1 : EuclideanSpace ℝ (Fin N)) ≠ 0 := p.2.2
          have hn : 0 < ‖(p.2.1 : EuclideanSpace ℝ (Fin N))‖ := norm_pos_iff.mpr hx
          rw [mem_puncturedDisk]
          refine smul_ne_zero (ne_of_gt ?_) hx
          rcases eq_or_lt_of_le p.1.2.1 with h0 | h0
          · rw [← h0]; simp [hn]
          · exact add_pos_of_nonneg_of_pos
              (mul_nonneg (sub_nonneg.mpr p.1.2.2) (inv_nonneg.mpr (norm_nonneg _))) h0⟩
       continuous_toFun := by
         refine ((Continuous.fun_smul ?_ (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _).subtype_mk _
         refine ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul ?_).add
           (continuous_subtype_val.comp continuous_fst)
         exact (continuous_norm.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).inv₀
           fun p => norm_ne_zero_iff.mpr p.2.2
       map_zero_left := fun x => by
         apply Subtype.ext; apply Subtype.ext
         change ((1 - (0 : ℝ)) * ‖(x.1 : EuclideanSpace ℝ (Fin N))‖⁻¹ + 0) • (x.1 : EuclideanSpace ℝ (Fin N)) =
           ‖(x.1 : EuclideanSpace ℝ (Fin N))‖⁻¹ • (x.1 : EuclideanSpace ℝ (Fin N))
         rw [sub_zero, one_mul, add_zero]
       map_one_left := fun x => by
         apply Subtype.ext; apply Subtype.ext
         change ((1 - (1 : ℝ)) * ‖(x.1 : EuclideanSpace ℝ (Fin N))‖⁻¹ + 1) • (x.1 : EuclideanSpace ℝ (Fin N)) =
           (x.1 : EuclideanSpace ℝ (Fin N))
         rw [sub_self, zero_mul, zero_add, one_smul] }⟩

@[simp] lemma diskBoundaryHomotopyEquivPuncturedDisk_apply_coe (x : diskBoundary N) :
    ((diskBoundaryHomotopyEquivPuncturedDisk N x : puncturedDisk N) : disk N) = x := rfl

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

lemma isIso_singularHomologyMap_diskBoundary_puncturedDisk (k : ℕ) :
    IsIso (singularHomologyMap C R (subspaceInclusionOfSubset (X := TopCat.of (disk N)) (diskBoundary_subset_puncturedDisk N)) k) :=
  isIso_singularHomologyMap_inclusion_of_homotopyEquiv C R (diskBoundary_subset_puncturedDisk N)
    (diskBoundaryHomotopyEquivPuncturedDisk N) (fun _ => rfl) k

def relativeSingularHomologyDiskLocalizationIso (k : ℕ) :
    relativeSingularHomologyDisk C R N k ≅ relativeSingularHomology C R (interInclusionRight (X := TopCat.of (disk N)) (puncturedDisk N) (diskBoundary N)ᶜ) k :=
  relativeSingularHomologyLocalizationIso C R (TopCat.of (disk N)) (isClosed_diskBoundary N) (isOpen_puncturedDisk N)
    (diskBoundary_subset_puncturedDisk N) (isIso_singularHomologyMap_diskBoundary_puncturedDisk N C R) k

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

instance instIsEmptyDiskBoundaryZero : IsEmpty ↥(diskBoundary 0) :=
  ⟨fun x => by
    have h1 : ‖(x.1 : EuclideanSpace ℝ (Fin 0))‖ = 1 := x.2
    have h0 : ‖(x.1 : EuclideanSpace ℝ (Fin 0))‖ = 0 := by rw [EuclideanSpace.norm_eq]; simp
    rw [h0] at h1; exact zero_ne_one h1⟩

def relativeSingularHomologyDiskZeroIso (k : ℕ) : relativeSingularHomologyDisk C R 0 k ≅ singularHomology C R (TopCat.of (disk 0)) k :=
  (singularHomologyIsoRelativeOfIsEmpty C R (subspaceInclusion (TopCat.of (disk 0)) (diskBoundary 0))
    (subspaceInclusion_injective _ _) k).symm

theorem isZero_relativeSingularHomologyDisk_of_ne (n k : ℕ) (hkn : k ≠ n) : IsZero (relativeSingularHomologyDisk C R n k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (isZero_singularHomology_disk C R 0 hkn).of_iso (relativeSingularHomologyDiskZeroIso C R k)
  · exact isZero_relativeSingularHomologyDisk C R n k hn hkn

def relativeTopHomologyDiskIso : (n : ℕ) → (relativeSingularHomologyDisk C R n n ≅ R)
  | 0 => relativeSingularHomologyDiskZeroIso C R 0 ≪≫ singularHomologyZeroDiskIso C R 0
  | n + 1 => relativeSingularHomologyDiskSelfIso C R (n + 1) (Nat.succ_pos n)

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{0} C] (R : C)

lemma isIso_pairConnectingHom_of_contractibleSpace {A X : TopCat.{0}} [ContractibleSpace X] (i : A ⟶ X)
    (hi : Function.Injective i) (k : ℕ) : IsIso (pairConnectingHom C R i hi (k + 2) (k + 1) rfl) := by
  haveI : Mono (pairConnectingHom C R i hi (k + 2) (k + 1) rfl) :=
    (exact_toRelativeSingularHomology_pairConnectingHom C R i hi (k + 2) (k + 1) rfl).mono_g
      ((isZero_singularHomology_of_contractibleSpace C R X (Nat.succ_ne_zero _)).eq_of_src _ _)
  haveI : Epi (pairConnectingHom C R i hi (k + 2) (k + 1) rfl) :=
    (exact_pairConnectingHom_singularHomologyMap C R i hi (k + 2) (k + 1) rfl).epi_f
      ((isZero_singularHomology_of_contractibleSpace C R X (Nat.succ_ne_zero _)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
