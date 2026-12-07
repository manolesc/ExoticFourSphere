import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.MappingTorusBandCover
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.BiprodEndExactness
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SmallChainsQuasiIso
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.ClopenSumAdditivity

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits ContinuousMap Set

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace MappingTorusExactSequence

open MappingTorusOpenCover ClassicalDifferentialTopology.ClassicalTopology.MappingTorusOrbitSpace BiprodEndExactness

variable {F : Type w} [TopologicalSpace F] (φ : F ≃ₜ F)
  (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)

abbrev mappingTorusObj : TopCat.{w} := TopCat.of (TwistedProductQuotient φ)

abbrev fibreHomology (n : ℕ) : C := singularHomology C R (TopCat.of F) n

abbrev mappingTorusHomology (n : ℕ) : C := singularHomology C R (mappingTorusObj φ) n

abbrev monodromyHomologyMap (n : ℕ) : fibreHomology C R (F := F) n ⟶ fibreHomology C R (F := F) n := singularHomologyMap C R (TopCat.ofHom (φ : C(F, F))) n

abbrev fibreInclusionHomologyMap (c : ℝ) (n : ℕ) : fibreHomology C R (F := F) n ⟶ mappingTorusHomology φ C R n := singularHomologyMap C R (TopCat.ofHom (fibreInclusion φ c)) n

lemma fibreInclusionHomologyMap_level_indep (c c' : ℝ) (n : ℕ) : fibreInclusionHomologyMap φ C R c n = fibreInclusionHomologyMap φ C R c' n :=
  singularHomologyMap_eq_of_homotopic C R (fibreInclusion_homotopic φ c c') n

def bandAwayFromHalfHomologyIso (n : ℕ) : singularHomology C R (TopCat.of ↥(bandAwayFromHalf φ)) n ≅ fibreHomology C R (F := F) n := singularHomologyIsoOfHomotopyEquiv C R (offHalfIntegersHomotopyEquivFibre φ) n

def bandAwayFromZeroHomologyIso (n : ℕ) : singularHomology C R (TopCat.of ↥(bandAwayFromZero φ)) n ≅ fibreHomology C R (F := F) n := singularHomologyIsoOfHomotopyEquiv C R (offIntegersHomotopyEquivFibre φ) n

def lowerHalfInterHomologyIso (n : ℕ) : singularHomology C R (TopCat.of ↥(lowerHalfInter φ)) n ≅ fibreHomology C R (F := F) n := singularHomologyIsoOfHomotopyEquiv C R (interLowerPartHomotopyEquivFibre φ) n

def upperHalfInterHomologyIso (n : ℕ) : singularHomology C R (TopCat.of ↥((lowerHalfInter φ)ᶜ)) n ≅ fibreHomology C R (F := F) n := singularHomologyIsoOfHomotopyEquiv C R (interUpperPartHomotopyEquivFibre φ) n

lemma bandAwayFromHalfHomologyIso_hom (n : ℕ) : (bandAwayFromHalfHomologyIso φ C R n).hom = singularHomologyMap C R (TopCat.ofHom (offHalfIntegersHomotopyEquivFibre φ).toFun) n := rfl
lemma bandAwayFromZeroHomologyIso_hom (n : ℕ) : (bandAwayFromZeroHomologyIso φ C R n).hom = singularHomologyMap C R (TopCat.ofHom (offIntegersHomotopyEquivFibre φ).toFun) n := rfl
lemma lowerHalfInterHomologyIso_hom (n : ℕ) : (lowerHalfInterHomologyIso φ C R n).hom = singularHomologyMap C R (TopCat.ofHom (interLowerPartHomotopyEquivFibre φ).toFun) n := rfl
lemma upperHalfInterHomologyIso_hom (n : ℕ) : (upperHalfInterHomologyIso φ C R n).hom = singularHomologyMap C R (TopCat.ofHom (interUpperPartHomotopyEquivFibre φ).toFun) n := rfl

lemma bandAwayFromHalfHomologyIso_inv_comp_inclusion (n : ℕ) :
    (bandAwayFromHalfHomologyIso φ C R n).inv ≫ singularHomologyMap C R (subspaceInclusion (mappingTorusObj φ) (bandAwayFromHalf φ)) n = fibreInclusionHomologyMap φ C R (1 / 4) n := by
  rw [bandAwayFromHalfHomologyIso, singularHomologyIsoOfHomotopyEquiv_inv, ← singularHomologyMap_comp]; rfl

lemma bandAwayFromZeroHomologyIso_inv_comp_inclusion (n : ℕ) :
    (bandAwayFromZeroHomologyIso φ C R n).inv ≫ singularHomologyMap C R (subspaceInclusion (mappingTorusObj φ) (bandAwayFromZero φ)) n = fibreInclusionHomologyMap φ C R (1 / 4) n := by
  rw [bandAwayFromZeroHomologyIso, singularHomologyIsoOfHomotopyEquiv_inv, ← singularHomologyMap_comp]; rfl

lemma singularHomologyMap_lowerHalfInter_bandAwayFromHalf (n : ℕ) :
    singularHomologyMap C R (subspaceInclusion (TopCat.of ↥(bandAwayFromHalf φ ∩ bandAwayFromZero φ)) (lowerHalfInter φ)) n ≫
      singularHomologyMap C R (subspaceInclusionOfSubset (X := mappingTorusObj φ) inter_subset_left) n ≫ (bandAwayFromHalfHomologyIso φ C R n).hom =
        (lowerHalfInterHomologyIso φ C R n).hom := by
  rw [bandAwayFromHalfHomologyIso_hom, lowerHalfInterHomologyIso_hom, ← singularHomologyMap_comp, ← singularHomologyMap_comp, ← offHalfIntegersHomotopyEquivFibre_comp_lowerHalfInter]; rfl

lemma singularHomologyMap_lowerHalfInter_bandAwayFromZero (n : ℕ) :
    singularHomologyMap C R (subspaceInclusion (TopCat.of ↥(bandAwayFromHalf φ ∩ bandAwayFromZero φ)) (lowerHalfInter φ)) n ≫
      singularHomologyMap C R (subspaceInclusionOfSubset (X := mappingTorusObj φ) inter_subset_right) n ≫ (bandAwayFromZeroHomologyIso φ C R n).hom =
        (lowerHalfInterHomologyIso φ C R n).hom := by
  rw [bandAwayFromZeroHomologyIso_hom, lowerHalfInterHomologyIso_hom, ← singularHomologyMap_comp, ← singularHomologyMap_comp]; rfl

lemma homologyMap_upperHalfInter_bandAwayFromHalf_eq_monodromy (n : ℕ) :
    singularHomologyMap C R (subspaceInclusion (TopCat.of ↥(bandAwayFromHalf φ ∩ bandAwayFromZero φ)) (lowerHalfInter φ)ᶜ) n ≫
      singularHomologyMap C R (subspaceInclusionOfSubset (X := mappingTorusObj φ) inter_subset_left) n ≫ (bandAwayFromHalfHomologyIso φ C R n).hom =
        (upperHalfInterHomologyIso φ C R n).hom ≫ monodromyHomologyMap φ C R n := by
  rw [bandAwayFromHalfHomologyIso_hom, upperHalfInterHomologyIso_hom, ← singularHomologyMap_comp, ← singularHomologyMap_comp, ← singularHomologyMap_comp]
  congr 1
  apply TopCat.ext; intro x
  exact liftToCover_neg_half_fst_of_mem_upperHalfBand φ ((not_mem_lowerHalfInter_iff φ x.1).mp x.2)

lemma homologyMap_upperHalfInter_bandAwayFromZero_eq_iso (n : ℕ) :
    singularHomologyMap C R (subspaceInclusion (TopCat.of ↥(bandAwayFromHalf φ ∩ bandAwayFromZero φ)) (lowerHalfInter φ)ᶜ) n ≫
      singularHomologyMap C R (subspaceInclusionOfSubset (X := mappingTorusObj φ) inter_subset_right) n ≫ (bandAwayFromZeroHomologyIso φ C R n).hom =
        (upperHalfInterHomologyIso φ C R n).hom := by
  rw [bandAwayFromZeroHomologyIso_hom, upperHalfInterHomologyIso_hom, ← singularHomologyMap_comp, ← singularHomologyMap_comp]; rfl

def interHomologyIsoBiprod (n : ℕ) : singularHomology C R (TopCat.of ↥(bandAwayFromHalf φ ∩ bandAwayFromZero φ)) n ≅ fibreHomology C R (F := F) n ⊞ fibreHomology C R (F := F) n :=
  singularHomologyIsoBiprodOfIsClopen C R (TopCat.of ↥(bandAwayFromHalf φ ∩ bandAwayFromZero φ)) (lowerHalfInter φ) (isClopen_lowerHalfInter φ) n ≪≫
    biprod.mapIso (lowerHalfInterHomologyIso φ C R n) (upperHalfInterHomologyIso φ C R n)

lemma interHomologyIsoBiprod_inv (n : ℕ) : (interHomologyIsoBiprod φ C R n).inv =
    biprod.desc ((lowerHalfInterHomologyIso φ C R n).inv ≫ singularHomologyMap C R (subspaceInclusion (TopCat.of ↥(bandAwayFromHalf φ ∩ bandAwayFromZero φ)) (lowerHalfInter φ)) n)
      ((upperHalfInterHomologyIso φ C R n).inv ≫ singularHomologyMap C R (subspaceInclusion (TopCat.of ↥(bandAwayFromHalf φ ∩ bandAwayFromZero φ)) (lowerHalfInter φ)ᶜ) n) := by
  change (biprod.mapIso _ _).inv ≫ (singularHomologyIsoBiprodOfIsClopen C R (TopCat.of ↥(bandAwayFromHalf φ ∩ bandAwayFromZero φ)) (lowerHalfInter φ) (isClopen_lowerHalfInter φ) n).inv = _
  apply biprod.hom_ext'
  · rw [biprod.inl_desc, biprod.mapIso_inv, biprod.inl_map_assoc, inl_singularHomologyIsoBiprodOfIsClopen_inv]
  · rw [biprod.inr_desc, biprod.mapIso_inv, biprod.inr_map_assoc, inr_singularHomologyIsoBiprodOfIsClopen_inv]

def bandsHomologyIsoBiprod (n : ℕ) :
    singularHomology C R (TopCat.of ↥(bandAwayFromHalf φ)) n ⊞ singularHomology C R (TopCat.of ↥(bandAwayFromZero φ)) n ≅ fibreHomology C R (F := F) n ⊞ fibreHomology C R (F := F) n :=
  biprod.mapIso (bandAwayFromHalfHomologyIso φ C R n) (bandAwayFromZeroHomologyIso φ C R n)

theorem conj_interHomologyToBiprod_eq_biprodEndOfEnd (n : ℕ) :
    (interHomologyIsoBiprod φ C R n).inv ≫ interHomologyToBiprod C R (X := mappingTorusObj φ) (bandAwayFromHalf φ) (bandAwayFromZero φ) n ≫ (bandsHomologyIsoBiprod φ C R n).hom =
      biprodEndOfEnd (monodromyHomologyMap φ C R n) := by
  rw [interHomologyIsoBiprod_inv, bandsHomologyIsoBiprod, biprod.mapIso_hom, biprodEndOfEnd]
  change biprod.desc _ _ ≫
    biprod.lift (singularHomologyMap C R (subspaceInclusionOfSubset (X := mappingTorusObj φ) inter_subset_left) n)
      (-singularHomologyMap C R (subspaceInclusionOfSubset (X := mappingTorusObj φ) inter_subset_right) n) ≫ biprod.map _ _ = _
  apply biprod.hom_ext <;> apply biprod.hom_ext' <;>
    simp only [Category.assoc, biprod.lift_fst_assoc, biprod.lift_snd_assoc, biprod.map_fst,
      biprod.map_snd, biprod.inl_desc_assoc, biprod.inr_desc_assoc, biprod.lift_fst,
      biprod.lift_snd, biprod.inl_desc, biprod.inr_desc, Preadditive.comp_neg]
  · rw [singularHomologyMap_lowerHalfInter_bandAwayFromHalf, Iso.inv_hom_id]
  · rw [homologyMap_upperHalfInter_bandAwayFromHalf_eq_monodromy, Iso.inv_hom_id_assoc]
  · rw [Preadditive.neg_comp, Preadditive.comp_neg, Preadditive.comp_neg, singularHomologyMap_lowerHalfInter_bandAwayFromZero,
      Iso.inv_hom_id]
  · rw [Preadditive.neg_comp, Preadditive.comp_neg, Preadditive.comp_neg, homologyMap_upperHalfInter_bandAwayFromZero_eq_iso,
      Iso.inv_hom_id]

theorem bandsHomologyIsoBiprod_inv_comp_biprodHomologyToHomology (n : ℕ) [QuasiIso (smallChainsInclusion C R (mappingTorusObj φ) (pairCover (bandAwayFromHalf φ) (bandAwayFromZero φ)))] :
    (bandsHomologyIsoBiprod φ C R n).inv ≫ biprodHomologyToHomology C R (mappingTorusObj φ) (bandAwayFromHalf φ) (bandAwayFromZero φ) n =
      biprod.desc (fibreInclusionHomologyMap φ C R (1 / 4) n) (fibreInclusionHomologyMap φ C R (1 / 4) n) := by
  rw [bandsHomologyIsoBiprod, biprod.mapIso_inv]
  apply biprod.hom_ext'
  · rw [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc]; exact bandAwayFromHalfHomologyIso_inv_comp_inclusion φ C R n
  · rw [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc]; exact bandAwayFromZeroHomologyIso_inv_comp_inclusion φ C R n

section

theorem quasiIso_smallChainsInclusion_mappingTorusCover : QuasiIso (smallChainsInclusion C R (mappingTorusObj φ) (pairCover (bandAwayFromHalf φ) (bandAwayFromZero φ))) :=
  quasiIso_smallChainsInclusion_pairCover (X := mappingTorusObj φ) (bandAwayFromHalf φ) (bandAwayFromZero φ) C R (isOpen_bandAwayFromHalf φ) (isOpen_bandAwayFromZero φ) (bandAwayFromHalf_union_bandAwayFromZero φ)

attribute [local instance] quasiIso_smallChainsInclusion_mappingTorusCover

def coverConnectingHomToBiprod (n m : ℕ) (h : m + 1 = n) : mappingTorusHomology φ C R n ⟶ fibreHomology C R (F := F) m ⊞ fibreHomology C R (F := F) m :=
  coverConnectingHom C R (mappingTorusObj φ) (bandAwayFromHalf φ) (bandAwayFromZero φ) n m h ≫ (interHomologyIsoBiprod φ C R m).hom

lemma biprodEndOfEnd_comp_biprodDesc_eq_zero (n : ℕ) :
    biprodEndOfEnd (monodromyHomologyMap φ C R n) ≫ biprod.desc (fibreInclusionHomologyMap φ C R (1 / 4) n) (fibreInclusionHomologyMap φ C R (1 / 4) n) = 0 := by
  rw [← conj_interHomologyToBiprod_eq_biprodEndOfEnd, ← bandsHomologyIsoBiprod_inv_comp_biprodHomologyToHomology]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, interHomologyToBiprod_biprodHomologyToHomology, comp_zero]

lemma biprodDesc_comp_coverConnectingHomToBiprod_eq_zero (n m : ℕ) (h : m + 1 = n) :
    biprod.desc (fibreInclusionHomologyMap φ C R (1 / 4) n) (fibreInclusionHomologyMap φ C R (1 / 4) n) ≫ coverConnectingHomToBiprod φ C R n m h = 0 := by
  rw [← bandsHomologyIsoBiprod_inv_comp_biprodHomologyToHomology, coverConnectingHomToBiprod]
  simp only [Category.assoc, biprodHomologyToHomology_coverConnectingHom_assoc, zero_comp, comp_zero]

lemma coverConnectingHomToBiprod_comp_biprodEndOfEnd_eq_zero (n m : ℕ) (h : m + 1 = n) :
    coverConnectingHomToBiprod φ C R n m h ≫ biprodEndOfEnd (monodromyHomologyMap φ C R m) = 0 := by
  rw [← conj_interHomologyToBiprod_eq_biprodEndOfEnd, coverConnectingHomToBiprod]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, coverConnectingHom_interHomologyToBiprod_assoc, zero_comp]

theorem exact_biprodEndOfEnd_biprodDesc (n : ℕ) :
    (ShortComplex.mk (biprodEndOfEnd (monodromyHomologyMap φ C R n))
      (biprod.desc (fibreInclusionHomologyMap φ C R (1 / 4) n) (fibreInclusionHomologyMap φ C R (1 / 4) n)) (biprodEndOfEnd_comp_biprodDesc_eq_zero φ C R n)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (homology_exact_at_biprod C R (mappingTorusObj φ) (bandAwayFromHalf φ) (bandAwayFromZero φ) n)
  exact ShortComplex.isoMk (interHomologyIsoBiprod φ C R n) (bandsHomologyIsoBiprod φ C R n) (Iso.refl _)
    (show (interHomologyIsoBiprod φ C R n).hom ≫ biprodEndOfEnd (monodromyHomologyMap φ C R n) =
        interHomologyToBiprod C R (X := mappingTorusObj φ) (bandAwayFromHalf φ) (bandAwayFromZero φ) n ≫ (bandsHomologyIsoBiprod φ C R n).hom by
      rw [← conj_interHomologyToBiprod_eq_biprodEndOfEnd, Iso.hom_inv_id_assoc])
    (show (bandsHomologyIsoBiprod φ C R n).hom ≫ biprod.desc (fibreInclusionHomologyMap φ C R (1 / 4) n) (fibreInclusionHomologyMap φ C R (1 / 4) n) =
        biprodHomologyToHomology C R (mappingTorusObj φ) (bandAwayFromHalf φ) (bandAwayFromZero φ) n ≫ 𝟙 _ by
      rw [Category.comp_id, ← bandsHomologyIsoBiprod_inv_comp_biprodHomologyToHomology, Iso.hom_inv_id_assoc])

theorem exact_biprodDesc_coverConnectingHomToBiprod (n m : ℕ) (h : m + 1 = n) :
    (ShortComplex.mk (biprod.desc (fibreInclusionHomologyMap φ C R (1 / 4) n) (fibreInclusionHomologyMap φ C R (1 / 4) n))
      (coverConnectingHomToBiprod φ C R n m h) (biprodDesc_comp_coverConnectingHomToBiprod_eq_zero φ C R n m h)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (homology_exact_at_space C R (mappingTorusObj φ) (bandAwayFromHalf φ) (bandAwayFromZero φ) n m h)
  exact ShortComplex.isoMk (bandsHomologyIsoBiprod φ C R n) (Iso.refl _) (interHomologyIsoBiprod φ C R m)
    (show (bandsHomologyIsoBiprod φ C R n).hom ≫ biprod.desc (fibreInclusionHomologyMap φ C R (1 / 4) n) (fibreInclusionHomologyMap φ C R (1 / 4) n) =
        biprodHomologyToHomology C R (mappingTorusObj φ) (bandAwayFromHalf φ) (bandAwayFromZero φ) n ≫ 𝟙 _ by
      rw [Category.comp_id, ← bandsHomologyIsoBiprod_inv_comp_biprodHomologyToHomology, Iso.hom_inv_id_assoc])
    (show 𝟙 _ ≫ coverConnectingHomToBiprod φ C R n m h = coverConnectingHom C R (mappingTorusObj φ) (bandAwayFromHalf φ) (bandAwayFromZero φ) n m h ≫ (interHomologyIsoBiprod φ C R m).hom by
      rw [Category.id_comp]; rfl)

theorem exact_coverConnectingHomToBiprod_biprodEndOfEnd (n m : ℕ) (h : m + 1 = n) :
    (ShortComplex.mk (coverConnectingHomToBiprod φ C R n m h) (biprodEndOfEnd (monodromyHomologyMap φ C R m)) (coverConnectingHomToBiprod_comp_biprodEndOfEnd_eq_zero φ C R n m h)).Exact := by
  refine ShortComplex.exact_of_iso ?_ (homology_exact_at_inter C R (mappingTorusObj φ) (bandAwayFromHalf φ) (bandAwayFromZero φ) n m h)
  exact ShortComplex.isoMk (Iso.refl _) (interHomologyIsoBiprod φ C R m) (bandsHomologyIsoBiprod φ C R m)
    (show 𝟙 _ ≫ coverConnectingHomToBiprod φ C R n m h = coverConnectingHom C R (mappingTorusObj φ) (bandAwayFromHalf φ) (bandAwayFromZero φ) n m h ≫ (interHomologyIsoBiprod φ C R m).hom by
      rw [Category.id_comp]; rfl)
    (show (interHomologyIsoBiprod φ C R m).hom ≫ biprodEndOfEnd (monodromyHomologyMap φ C R m) =
        interHomologyToBiprod C R (X := mappingTorusObj φ) (bandAwayFromHalf φ) (bandAwayFromZero φ) m ≫ (bandsHomologyIsoBiprod φ C R m).hom by
      rw [← conj_interHomologyToBiprod_eq_biprodEndOfEnd, Iso.hom_inv_id_assoc])

end

def connectingHom (n m : ℕ) (h : m + 1 = n) : mappingTorusHomology φ C R n ⟶ fibreHomology C R (F := F) m :=
  coverConnectingHomToBiprod φ C R n m h ≫ biprod.snd

lemma monodromy_sub_id_comp_fibreInclusion_eq_zero (c : ℝ) (n : ℕ) : (monodromyHomologyMap φ C R n - 𝟙 _) ≫ fibreInclusionHomologyMap φ C R c n = 0 := by
  rw [fibreInclusionHomologyMap_level_indep φ C R c (1 / 4)]
  exact sub_id_comp_eq_zero_of_comp_desc_eq_zero _ _ (biprodEndOfEnd_comp_biprodDesc_eq_zero φ C R n)

lemma fibreInclusion_comp_connectingHom_eq_zero (c : ℝ) (n m : ℕ) (h : m + 1 = n) : fibreInclusionHomologyMap φ C R c n ≫ connectingHom φ C R n m h = 0 := by
  rw [fibreInclusionHomologyMap_level_indep φ C R c (1 / 4)]
  exact comp_snd_eq_zero_of_desc_comp_eq_zero _ _ (biprodDesc_comp_coverConnectingHomToBiprod_eq_zero φ C R n m h)

lemma connectingHom_comp_monodromy_sub_id_eq_zero (n m : ℕ) (h : m + 1 = n) :
    connectingHom φ C R n m h ≫ (monodromyHomologyMap φ C R m - 𝟙 _) = 0 :=
  snd_comp_sub_id_eq_zero_of_comp_biprodEndOfEnd_eq_zero _ _ (coverConnectingHomToBiprod_comp_biprodEndOfEnd_eq_zero φ C R n m h)

theorem exact_monodromy_sub_id_fibreInclusion (c : ℝ) (n : ℕ) :
    (ShortComplex.mk (monodromyHomologyMap φ C R n - 𝟙 _) (fibreInclusionHomologyMap φ C R c n) (monodromy_sub_id_comp_fibreInclusion_eq_zero φ C R c n)).Exact := by
  have H := exact_sub_id_of_exact_biprodEndOfEnd (monodromyHomologyMap φ C R n) (fibreInclusionHomologyMap φ C R (1 / 4) n) (biprodEndOfEnd_comp_biprodDesc_eq_zero φ C R n)
    (exact_biprodEndOfEnd_biprodDesc φ C R n)
  refine ShortComplex.exact_of_iso ?_ H
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id])
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; exact fibreInclusionHomologyMap_level_indep φ C R c (1 / 4) n)

theorem exact_fibreInclusion_connectingHom (c : ℝ) (n m : ℕ) (h : m + 1 = n) :
    (ShortComplex.mk (fibreInclusionHomologyMap φ C R c n) (connectingHom φ C R n m h) (fibreInclusion_comp_connectingHom_eq_zero φ C R c n m h)).Exact := by
  have H := exact_comp_snd_of_exact_desc (fibreInclusionHomologyMap φ C R (1 / 4) n) (coverConnectingHomToBiprod φ C R n m h) (monodromyHomologyMap φ C R m)
    (biprodDesc_comp_coverConnectingHomToBiprod_eq_zero φ C R n m h) (exact_biprodDesc_coverConnectingHomToBiprod φ C R n m h) (coverConnectingHomToBiprod_comp_biprodEndOfEnd_eq_zero φ C R n m h)
  refine ShortComplex.exact_of_iso ?_ H
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; exact fibreInclusionHomologyMap_level_indep φ C R c (1 / 4) n)
    (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl)

theorem exact_connectingHom_monodromy_sub_id (n m : ℕ) (h : m + 1 = n) :
    (ShortComplex.mk (connectingHom φ C R n m h) (monodromyHomologyMap φ C R m - 𝟙 _) (connectingHom_comp_monodromy_sub_id_eq_zero φ C R n m h)).Exact :=
  exact_comp_snd_sub_id_of_exact_biprodEndOfEnd (coverConnectingHomToBiprod φ C R n m h) (monodromyHomologyMap φ C R m) (coverConnectingHomToBiprod_comp_biprodEndOfEnd_eq_zero φ C R n m h) (exact_coverConnectingHomToBiprod_biprodEndOfEnd φ C R n m h)

end MappingTorusExactSequence

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
