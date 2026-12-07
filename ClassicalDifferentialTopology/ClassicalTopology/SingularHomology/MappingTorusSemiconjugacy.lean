import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.MappingTorusExactSequence
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.OpenCoverNaturality
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.MappingTorusFibrewiseMaps

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits ContinuousMap Set

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace MappingTorusExactSequence

open MappingTorusOpenCover ClassicalDifferentialTopology.ClassicalTopology.MappingTorusOrbitSpace BiprodEndExactness

variable {F F' : Type w} [TopologicalSpace F] [TopologicalSpace F'] (φ : F ≃ₜ F) (φ' : F' ≃ₜ F')
  (f : C(F, F')) (hf : Function.Semiconj f φ φ')
  (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)

attribute [local instance] quasiIso_smallChainsInclusion_mappingTorusCover

abbrev mapOfSemiconjHom : mappingTorusObj φ ⟶ mappingTorusObj φ' := TopCat.ofHom (mapOfSemiconj φ φ' f hf)

abbrev fibreHomologyMap (n : ℕ) : fibreHomology C R (F := F) n ⟶ fibreHomology C R (F := F') n := singularHomologyMap C R (TopCat.ofHom f) n

lemma bandAwayFromHalf_subset_preimage : bandAwayFromHalf φ ⊆ (mapOfSemiconjHom φ φ' f hf) ⁻¹' bandAwayFromHalf φ' := band_subset_preimage_mapOfSemiconj φ φ' f hf _ _ _
lemma bandAwayFromZero_subset_preimage : bandAwayFromZero φ ⊆ (mapOfSemiconjHom φ φ' f hf) ⁻¹' bandAwayFromZero φ' := band_subset_preimage_mapOfSemiconj φ φ' f hf _ _ _

abbrev mapOfSemiconjInter : TopCat.of ↥(bandAwayFromHalf φ ∩ bandAwayFromZero φ) ⟶ TopCat.of ↥(bandAwayFromHalf φ' ∩ bandAwayFromZero φ') :=
  restrictHom (mapOfSemiconjHom φ φ' f hf) (inter_subset_preimage_inter (mapOfSemiconjHom φ φ' f hf) _ _ _ _ (bandAwayFromHalf_subset_preimage φ φ' f hf) (bandAwayFromZero_subset_preimage φ φ' f hf))

lemma lowerHalfInter_subset_preimage : lowerHalfInter φ ⊆ (mapOfSemiconjInter φ φ' f hf) ⁻¹' lowerHalfInter φ' :=
  fun x hx => (mapOfSemiconj_mem_band_iff φ φ' f hf _ _ _ x.1).mpr hx

lemma compl_lowerHalfInter_subset_preimage : (lowerHalfInter φ)ᶜ ⊆ (mapOfSemiconjInter φ φ' f hf) ⁻¹' (lowerHalfInter φ')ᶜ :=
  fun x hx hx' => hx ((mapOfSemiconj_mem_band_iff φ φ' f hf _ _ _ x.1).mp hx')

abbrev mapOfSemiconjLowerHalf : TopCat.of ↥(lowerHalfInter φ) ⟶ TopCat.of ↥(lowerHalfInter φ') := restrictHom (mapOfSemiconjInter φ φ' f hf) (lowerHalfInter_subset_preimage φ φ' f hf)
abbrev mapOfSemiconjLowerHalfCompl : TopCat.of ↥((lowerHalfInter φ)ᶜ) ⟶ TopCat.of ↥((lowerHalfInter φ')ᶜ) := restrictHom (mapOfSemiconjInter φ φ' f hf) (compl_lowerHalfInter_subset_preimage φ φ' f hf)

lemma upperHalfInterHomologyIso_semiconj (n : ℕ) :
    singularHomologyMap C R (mapOfSemiconjLowerHalfCompl φ φ' f hf) n ≫ (upperHalfInterHomologyIso φ' C R n).hom = (upperHalfInterHomologyIso φ C R n).hom ≫ fibreHomologyMap f C R n := by
  rw [upperHalfInterHomologyIso_hom, upperHalfInterHomologyIso_hom, ← singularHomologyMap_comp, ← singularHomologyMap_comp]
  congr 1
  apply TopCat.ext; intro x
  exact liftToCover_mapOfSemiconj_fst φ φ' f hf 0 x.1.1

lemma lowerHalfInterHomologyIso_semiconj (n : ℕ) :
    singularHomologyMap C R (mapOfSemiconjLowerHalf φ φ' f hf) n ≫ (lowerHalfInterHomologyIso φ' C R n).hom = (lowerHalfInterHomologyIso φ C R n).hom ≫ fibreHomologyMap f C R n := by
  rw [lowerHalfInterHomologyIso_hom, lowerHalfInterHomologyIso_hom, ← singularHomologyMap_comp, ← singularHomologyMap_comp]
  congr 1
  apply TopCat.ext; intro x
  exact liftToCover_mapOfSemiconj_fst φ φ' f hf 0 x.1.1

@[reassoc]
lemma singularHomologyIsoBiprodOfIsClopen_semiconj (n : ℕ) :
    singularHomologyMap C R (mapOfSemiconjInter φ φ' f hf) n ≫ (singularHomologyIsoBiprodOfIsClopen C R (TopCat.of ↥(bandAwayFromHalf _ ∩ bandAwayFromZero _)) (lowerHalfInter φ') (isClopen_lowerHalfInter _) n).hom =
      (singularHomologyIsoBiprodOfIsClopen C R (TopCat.of ↥(bandAwayFromHalf φ ∩ bandAwayFromZero φ)) (lowerHalfInter φ) (isClopen_lowerHalfInter φ) n).hom ≫
        biprod.map (singularHomologyMap C R (mapOfSemiconjLowerHalf φ φ' f hf) n) (singularHomologyMap C R (mapOfSemiconjLowerHalfCompl φ φ' f hf) n) := by
  rw [← cancel_epi (singularHomologyIsoBiprodOfIsClopen C R (TopCat.of ↥(bandAwayFromHalf φ ∩ bandAwayFromZero φ)) (lowerHalfInter φ) (isClopen_lowerHalfInter φ) n).inv,
    Iso.inv_hom_id_assoc, ← cancel_mono (singularHomologyIsoBiprodOfIsClopen C R (TopCat.of ↥(bandAwayFromHalf _ ∩ bandAwayFromZero _))
      (lowerHalfInter φ') (isClopen_lowerHalfInter _) n).inv, Category.assoc, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, singularHomologyIsoBiprodOfIsClopen_inv, singularHomologyIsoBiprodOfIsClopen_inv]
  apply biprod.hom_ext'
  · rw [biprod.inl_desc_assoc, biprod.inl_map_assoc, biprod.inl_desc, ← singularHomologyMap_comp, ← singularHomologyMap_comp]; rfl
  · rw [biprod.inr_desc_assoc, biprod.inr_map_assoc, biprod.inr_desc, ← singularHomologyMap_comp, ← singularHomologyMap_comp]; rfl

@[reassoc]
lemma interHomologyIsoBiprod_semiconj (n : ℕ) :
    singularHomologyMap C R (mapOfSemiconjInter φ φ' f hf) n ≫ (interHomologyIsoBiprod φ' C R n).hom =
      (interHomologyIsoBiprod φ C R n).hom ≫ biprod.map (fibreHomologyMap f C R n) (fibreHomologyMap f C R n) := by
  simp only [interHomologyIsoBiprod, Iso.trans_hom, biprod.mapIso_hom, Category.assoc]
  rw [singularHomologyIsoBiprodOfIsClopen_semiconj_assoc]
  congr 1
  apply biprod.hom_ext'
  · rw [biprod.inl_map_assoc, biprod.inl_map, biprod.inl_map_assoc, biprod.inl_map, ← Category.assoc,
      ← Category.assoc, lowerHalfInterHomologyIso_semiconj]
  · rw [biprod.inr_map_assoc, biprod.inr_map, biprod.inr_map_assoc, biprod.inr_map, ← Category.assoc,
      ← Category.assoc, upperHalfInterHomologyIso_semiconj]

theorem connectingHom_semiconj (n m : ℕ) (h : m + 1 = n) :
    connectingHom φ C R n m h ≫ fibreHomologyMap f C R m = singularHomologyMap C R (mapOfSemiconjHom φ φ' f hf) n ≫ connectingHom φ' C R n m h := by
  simp only [connectingHom, coverConnectingHomToBiprod, Category.assoc]
  rw [← biprod.map_snd (f := fibreHomologyMap f C R m), ← interHomologyIsoBiprod_semiconj_assoc,
    ← coverConnectingHom_naturality_assoc C R (mapOfSemiconjHom φ φ' f hf) (bandAwayFromHalf φ) (bandAwayFromZero φ) (bandAwayFromHalf _) (bandAwayFromZero _) (bandAwayFromHalf_subset_preimage φ φ' f hf) (bandAwayFromZero_subset_preimage φ φ' f hf)]

end MappingTorusExactSequence

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
