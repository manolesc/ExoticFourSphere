import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.OpenCoverExactSequence
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Homology.HomologySequenceLemmas

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial Opposite AlgebraicTopology

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

open SingularSimplex

section

variable {X Y : TopCat.{w}} (f : X ⟶ Y)

abbrev restrictHom {A : Set X} {B : Set Y} (h : A ⊆ f ⁻¹' B) : TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom ⟨fun a => ⟨f a.1, h a.2⟩, (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

@[reassoc]
lemma restrictHom_subspaceInclusion {A : Set X} {B : Set Y} (h : A ⊆ f ⁻¹' B) :
    restrictHom f h ≫ subspaceInclusion Y B = subspaceInclusion X A ≫ f := rfl

@[reassoc]
lemma subspaceInclusionOfSubset_restrictHom {A A' : Set X} {B B' : Set Y} (hA : A ⊆ A') (hB : B ⊆ B')
    (h : A ⊆ f ⁻¹' B) (h' : A' ⊆ f ⁻¹' B') :
    subspaceInclusionOfSubset hA ≫ restrictHom f h' = restrictHom f h ≫ subspaceInclusionOfSubset hB := rfl

end

section

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)
  {X Y : TopCat.{w}} (f : X ⟶ Y) {ι : Type*} (U : ι → Set X) (U' : ι → Set Y)
  (hU : ∀ j, U j ⊆ f ⁻¹' U' j)

def smallSimplicialSetMap : smallSimplicialSet X U ⟶ smallSimplicialSet Y U' :=
  Subfunctor.lift (smallSimplicialSetInclusion X U ≫ TopCat.toSSet.map f) (by
    rintro Δ _ ⟨s, rfl⟩
    obtain ⟨j, hj⟩ := s.2
    refine ⟨j, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact hU j (hj ⟨p, rfl⟩))

omit C R in
@[reassoc (attr := simp)]
lemma smallSimplicialSetMap_smallSimplicialSetInclusion : smallSimplicialSetMap f U U' hU ≫ smallSimplicialSetInclusion Y U' = smallSimplicialSetInclusion X U ≫ TopCat.toSSet.map f := rfl

omit C R in
@[reassoc]
lemma subspaceToSmallSimplicialSet_smallSimplicialSetMap (A : Set X) (B : Set Y) (hA : ∃ j, A ⊆ U j)
    (hB : ∃ j, B ⊆ U' j) (hAB : A ⊆ f ⁻¹' B) :
    subspaceToSmallSimplicialSet X U A hA ≫ smallSimplicialSetMap f U U' hU =
      TopCat.toSSet.map (restrictHom f hAB) ≫ subspaceToSmallSimplicialSet Y U' B hB := by
  rw [← cancel_mono (smallSimplicialSetInclusion Y U'), Category.assoc, smallSimplicialSetMap_smallSimplicialSetInclusion, subspaceToSmallSimplicialSet_smallSimplicialSetInclusion_assoc,
    Category.assoc, subspaceToSmallSimplicialSet_smallSimplicialSetInclusion, ← Functor.map_comp, ← Functor.map_comp]
  rfl

abbrev smallChainsMap : smallChains C R X U ⟶ smallChains C R Y U' :=
  ((SSet.singularChainComplexFunctor C).obj R).map (smallSimplicialSetMap f U U' hU)

@[reassoc]
lemma smallChainsMap_smallChainsInclusion :
    smallChainsMap C R f U U' hU ≫ smallChainsInclusion C R Y U' = smallChainsInclusion C R X U ≫ singularChainsMap C R f := by
  change ((SSet.singularChainComplexFunctor C).obj R).map _ ≫ ((SSet.singularChainComplexFunctor C).obj R).map _ =
    ((SSet.singularChainComplexFunctor C).obj R).map _ ≫
      ((SSet.singularChainComplexFunctor C).obj R).map (TopCat.toSSet.map f)
  rw [← Functor.map_comp, ← Functor.map_comp, smallSimplicialSetMap_smallSimplicialSetInclusion]

@[reassoc]
lemma subspaceToSmallChains_smallChainsMap (A : Set X) (B : Set Y) (hA : ∃ j, A ⊆ U j)
    (hB : ∃ j, B ⊆ U' j) (hAB : A ⊆ f ⁻¹' B) :
    subspaceToSmallChains C R X U A hA ≫ smallChainsMap C R f U U' hU =
      singularChainsMap C R (restrictHom f hAB) ≫ subspaceToSmallChains C R Y U' B hB := by
  change ((SSet.singularChainComplexFunctor C).obj R).map _ ≫ ((SSet.singularChainComplexFunctor C).obj R).map _ =
    ((SSet.singularChainComplexFunctor C).obj R).map (TopCat.toSSet.map (restrictHom f hAB)) ≫
      ((SSet.singularChainComplexFunctor C).obj R).map _
  rw [← Functor.map_comp, ← Functor.map_comp, subspaceToSmallSimplicialSet_smallSimplicialSetMap]

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  {X Y : TopCat.{w}} (f : X ⟶ Y) (U V : Set X) (U' V' : Set Y)
  (hU : U ⊆ f ⁻¹' U') (hV : V ⊆ f ⁻¹' V')

include hU hV in
lemma pairCover_subset_preimage : ∀ j, pairCover U V j ⊆ f ⁻¹' pairCover U' V' j := by
  intro j; fin_cases j
  · exact hU
  · exact hV

include hU hV in
lemma inter_subset_preimage_inter : U ∩ V ⊆ f ⁻¹' (U' ∩ V') := fun _ hx => ⟨hU hx.1, hV hx.2⟩

lemma singularChainsMap_comp {X₁ X₂ X₃ : TopCat.{w}} (g₁ : X₁ ⟶ X₂) (g₂ : X₂ ⟶ X₃) :
    singularChainsMap C R g₁ ≫ singularChainsMap C R g₂ = singularChainsMap C R (g₁ ≫ g₂) :=
  (((singularChainComplexFunctor C).obj R).map_comp g₁ g₂).symm

def coverChainsShortComplexMap : coverChainsShortComplex C R U V ⟶ coverChainsShortComplex C R U' V' where
  τ₁ := singularChainsMap C R (restrictHom f (inter_subset_preimage_inter f U V U' V' hU hV))
  τ₂ := biprod.map (singularChainsMap C R (restrictHom f hU)) (singularChainsMap C R (restrictHom f hV))
  τ₃ := smallChainsMap C R f (pairCover U V) (pairCover U' V') (pairCover_subset_preimage f U V U' V' hU hV)
  comm₁₂ := by
    change singularChainsMap C R _ ≫ interChainsToBiprod C R U' V' = interChainsToBiprod C R U V ≫ biprod.map _ _
    apply biprod.hom_ext
    · simp only [interChainsToBiprod, Category.assoc, biprod.lift_fst, biprod.map_fst, biprod.lift_fst_assoc,
        singularChainsMap_comp]
      rfl
    · simp only [interChainsToBiprod, Category.assoc, biprod.lift_snd, biprod.map_snd, biprod.lift_snd_assoc,
        Preadditive.comp_neg, Preadditive.neg_comp, singularChainsMap_comp]
      rfl
  comm₂₃ := by
    change biprod.map _ _ ≫ biprodChainsToSmallChains C R U' V' = biprodChainsToSmallChains C R U V ≫ smallChainsMap C R f _ _ _
    apply biprod.hom_ext'
    · simp only [biprodChainsToSmallChains, biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc]
      exact (subspaceToSmallChains_smallChainsMap C R f (pairCover U V) (pairCover U' V') _ U U' _ _ hU).symm
    · simp only [biprodChainsToSmallChains, biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc]
      exact (subspaceToSmallChains_smallChainsMap C R f (pairCover U V) (pairCover U' V') _ V V' _ _ hV).symm

@[simp] lemma coverChainsShortComplexMap_interComponent : (coverChainsShortComplexMap C R f U V U' V' hU hV).τ₁ =
    singularChainsMap C R (restrictHom f (inter_subset_preimage_inter f U V U' V' hU hV)) := rfl
@[simp] lemma coverChainsShortComplexMap_smallChainsComponent : (coverChainsShortComplexMap C R f U V U' V' hU hV).τ₃ =
    smallChainsMap C R f (pairCover U V) (pairCover U' V') (pairCover_subset_preimage f U V U' V' hU hV) := rfl

theorem smallHomologyConnectingHom_naturality (n m : ℕ) (h : m + 1 = n) :
    smallHomologyConnectingHom C R U V n m h ≫ singularHomologyMap C R (restrictHom f (inter_subset_preimage_inter f U V U' V' hU hV)) m =
      HomologicalComplex.homologyMap
          (smallChainsMap C R f (pairCover U V) (pairCover U' V') (pairCover_subset_preimage f U V U' V' hU hV)) n ≫
        smallHomologyConnectingHom C R U' V' n m h :=
  HomologicalComplex.HomologySequence.δ_naturality (coverChainsShortComplexMap C R f U V U' V' hU hV)
    (coverChainsShortComplex_shortExact C R U V) (coverChainsShortComplex_shortExact C R U' V') n m (down_rel_of_add_one_eq h)

variable [QuasiIso (smallChainsInclusion C R X (pairCover U V))] [QuasiIso (smallChainsInclusion C R Y (pairCover U' V'))]

theorem smallHomologyIso_hom_naturality (n : ℕ) :
    (smallHomologyIso C R X U V n).hom ≫ singularHomologyMap C R f n =
      HomologicalComplex.homologyMap
          (smallChainsMap C R f (pairCover U V) (pairCover U' V') (pairCover_subset_preimage f U V U' V' hU hV)) n ≫
        (smallHomologyIso C R Y U' V' n).hom := by
  rw [isoOfQuasiIsoAt_hom, isoOfQuasiIsoAt_hom, singularHomologyMap_eq_homologyMap]
  change (HomologicalComplex.homologyFunctor C _ n).map _ ≫ (HomologicalComplex.homologyFunctor C _ n).map _ =
    (HomologicalComplex.homologyFunctor C _ n).map _ ≫ (HomologicalComplex.homologyFunctor C _ n).map _
  rw [← Functor.map_comp, ← Functor.map_comp, smallChainsMap_smallChainsInclusion]

@[reassoc]
theorem coverConnectingHom_naturality (n m : ℕ) (h : m + 1 = n) :
    coverConnectingHom C R X U V n m h ≫ singularHomologyMap C R (restrictHom f (inter_subset_preimage_inter f U V U' V' hU hV)) m =
      singularHomologyMap C R f n ≫ coverConnectingHom C R Y U' V' n m h := by
  change ((smallHomologyIso C R X U V n).inv ≫ smallHomologyConnectingHom C R U V n m h) ≫ _ =
    _ ≫ (smallHomologyIso C R Y U' V' n).inv ≫ smallHomologyConnectingHom C R U' V' n m h
  rw [Category.assoc, smallHomologyConnectingHom_naturality C R f U V U' V' hU hV n m h, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [Iso.inv_comp_eq, ← Category.assoc, smallHomologyIso_hom_naturality C R f U V U' V' hU hV n, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
