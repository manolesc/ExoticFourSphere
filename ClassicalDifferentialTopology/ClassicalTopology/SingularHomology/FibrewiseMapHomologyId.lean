import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.MappingTorusProductSplitting

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits ContinuousMap Set

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace MappingTorusExactSequence

open MappingTorusOpenCover ClassicalDifferentialTopology.ClassicalTopology.MappingTorusOrbitSpace BiprodEndExactness

attribute [local instance] quasiIso_smallChainsInclusion_mappingTorusCover

section

variable {F : Type w} [TopologicalSpace F] (φ : F ≃ₜ F)
  (G : C(TwistedProductQuotient φ, TwistedProductQuotient φ)) (hGU : bandAwayFromHalf φ ⊆ G ⁻¹' bandAwayFromHalf φ) (hGV : bandAwayFromZero φ ⊆ G ⁻¹' bandAwayFromZero φ)
  (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)

abbrev homRestrictInter : TopCat.of ↥(bandAwayFromHalf φ ∩ bandAwayFromZero φ) ⟶ TopCat.of ↥(bandAwayFromHalf φ ∩ bandAwayFromZero φ) :=
  restrictHom (TopCat.ofHom G) (inter_subset_preimage_inter (TopCat.ofHom G) _ _ _ _ hGU hGV)

theorem singularHomologyMap_eq_id_of_homRestrictInter (n m : ℕ) (h : m + 1 = n) (hG : singularHomologyMap C R (homRestrictInter φ G hGU hGV) m = 𝟙 _)
    (hF : IsZero (fibreHomology C R (F := F) n)) : singularHomologyMap C R (TopCat.ofHom G) n = 𝟙 _ := by
  have hG' : singularHomologyMap C R (restrictHom (TopCat.ofHom G)
      (inter_subset_preimage_inter (TopCat.ofHom G) _ _ _ _ hGU hGV)) m = 𝟙 _ := hG
  have hz : IsZero (singularHomology C R (TopCat.of ↥(bandAwayFromHalf φ)) n ⊞ singularHomology C R (TopCat.of ↥(bandAwayFromZero φ)) n) :=
    (biprod_isZero_iff _ _).mpr ⟨hF.of_iso (bandAwayFromHalfHomologyIso φ C R n), hF.of_iso (bandAwayFromZeroHomologyIso φ C R n)⟩
  haveI : Mono (coverConnectingHom C R (mappingTorusObj φ) (bandAwayFromHalf φ) (bandAwayFromZero φ) n m h) :=
    (homology_exact_at_space C R (mappingTorusObj φ) (bandAwayFromHalf φ) (bandAwayFromZero φ) n m h).mono_g (hz.eq_of_src _ _)
  rw [← cancel_mono (coverConnectingHom C R (mappingTorusObj φ) (bandAwayFromHalf φ) (bandAwayFromZero φ) n m h), Category.id_comp,
    ← coverConnectingHom_naturality C R (TopCat.ofHom G) (bandAwayFromHalf φ) (bandAwayFromZero φ) (bandAwayFromHalf φ) (bandAwayFromZero φ) hGU hGV, hG', Category.comp_id]

lemma singularHomologyMap_eq_id_of_homotopic_id {X : Type w} [TopologicalSpace X] {G' : C(X, X)}
    (hG : G'.Homotopic (ContinuousMap.id X)) (n : ℕ) : singularHomologyMap C R (TopCat.ofHom G') n = 𝟙 _ := by
  rw [singularHomologyMap_eq_of_homotopic C R hG, TopCat.ofHom_id, singularHomologyMap_id]

end

section

variable {F : Type w} [TopologicalSpace F] (g : C(AddCircle (1 : ℝ) × F, F)) (hg : ∀ x, g (0, x) = x)
  (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)

lemma bandAwayFromHalf_subset_preimage_fibrewiseMap : bandAwayFromHalf (Homeomorph.refl F) ⊆ fibrewiseMap g ⁻¹' bandAwayFromHalf (Homeomorph.refl F) := band_subset_preimage_fibrewiseMap g _ _ _
lemma bandAwayFromZero_subset_preimage_fibrewiseMap : bandAwayFromZero (Homeomorph.refl F) ⊆ fibrewiseMap g ⁻¹' bandAwayFromZero (Homeomorph.refl F) := band_subset_preimage_fibrewiseMap g _ _ _

include hg in
lemma singularHomologyMap_fibrewiseMap_restrictInter_eq_id (n : ℕ) : singularHomologyMap C R (homRestrictInter (Homeomorph.refl F) (fibrewiseMap g) (bandAwayFromHalf_subset_preimage_fibrewiseMap g) (bandAwayFromZero_subset_preimage_fibrewiseMap g)) n = 𝟙 _ :=
  singularHomologyMap_eq_id_of_homotopic_id C R (fibrewiseMapRestrict_homotopic_id g hg fibreSaturated_bandAwayFromHalf_inter_bandAwayFromZero bandAwayFromHalf_inter_bandAwayFromZero_subset_band) n

include hg in
theorem singularHomologyMap_fibrewiseMap_eq_id (n m : ℕ) (h : m + 1 = n) (hF : IsZero (fibreHomology C R (F := F) n)) :
    singularHomologyMap C R (TopCat.ofHom (fibrewiseMap g)) n = 𝟙 _ :=
  singularHomologyMap_eq_id_of_homRestrictInter _ _ (bandAwayFromHalf_subset_preimage_fibrewiseMap g) (bandAwayFromZero_subset_preimage_fibrewiseMap g) C R n m h (singularHomologyMap_fibrewiseMap_restrictInter_eq_id g hg C R m) hF

abbrev shear : C(F × AddCircle (1 : ℝ), F × AddCircle (1 : ℝ)) := (g.comp ContinuousMap.prodSwap).prodMk ContinuousMap.snd

@[simp] lemma shear_apply (x : F) (τ : AddCircle (1 : ℝ)) : shear g (x, τ) = (g (τ, x), τ) := rfl

include hg in
theorem singularHomologyMap_shear_eq_id (n m : ℕ) (h : m + 1 = n) (hF : IsZero (fibreHomology C R (F := F) n)) :
    singularHomologyMap C R (TopCat.ofHom (shear g)) n = 𝟙 (singularHomology C R (prodAddCircle F) n) := by
  have e : TopCat.ofHom (shear g) = (TopCat.isoOfHomeo (prodAddCircleHomeomorph F)).hom ≫
      TopCat.ofHom (fibrewiseMap g) ≫ (TopCat.isoOfHomeo (prodAddCircleHomeomorph F)).inv := by
    apply TopCat.ext; rintro ⟨x, τ⟩
    induction τ using QuotientAddGroup.induction_on with
    | H t => rfl
  rw [e, singularHomologyMap_comp, singularHomologyMap_comp, singularHomologyMap_fibrewiseMap_eq_id g hg C R n m h hF, Category.id_comp, ← singularHomologyMap_comp,
    Iso.hom_inv_id, singularHomologyMap_id]

end

end MappingTorusExactSequence

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
