import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SmallChainsQuasiIso
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.PairExactSequence
import Mathlib.Algebra.Homology.HomologySequenceLemmas
set_option backward.isDefEq.respectTransparency false

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial Opposite AlgebraicTopology

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

open SingularSimplex

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  {A X A' X' : TopCat.{w}} (i : A ⟶ X) (i' : A' ⟶ X') (fA : A ⟶ A') (fX : X ⟶ X')
  (w : i ≫ fX = fA ≫ i')

omit [Abelian C] in
lemma singularChainsMap_comp_eq [Preadditive C] (w : i ≫ fX = fA ≫ i') :
    singularChainsMap C R i ≫ singularChainsMap C R fX =
      singularChainsMap C R fA ≫ singularChainsMap C R i' := by
  change ((singularChainComplexFunctor C).obj R).map i ≫ ((singularChainComplexFunctor C).obj R).map fX =
    ((singularChainComplexFunctor C).obj R).map fA ≫ ((singularChainComplexFunctor C).obj R).map i'
  rw [← Functor.map_comp, w, Functor.map_comp]

def relativeSingularChainsMap :
    cokernel (singularChainsMap C R i) ⟶ cokernel (singularChainsMap C R i') :=
  cokernel.map _ _ (singularChainsMap C R fA) (singularChainsMap C R fX)
    (singularChainsMap_comp_eq C R i i' fA fX w)

@[reassoc (attr := simp)]
lemma cokernelProj_comp_relativeSingularChainsMap :
    cokernel.π (singularChainsMap C R i) ≫ relativeSingularChainsMap C R i i' fA fX w =
      singularChainsMap C R fX ≫ cokernel.π (singularChainsMap C R i') :=
  cokernel.π_desc _ _ _

@[simps]
def pairShortComplexMap : pairShortComplex C R i ⟶ pairShortComplex C R i' where
  τ₁ := singularChainsMap C R fA
  τ₂ := singularChainsMap C R fX
  τ₃ := relativeSingularChainsMap C R i i' fA fX w
  comm₁₂ := (singularChainsMap_comp_eq C R i i' fA fX w).symm
  comm₂₃ := by exact (cokernelProj_comp_relativeSingularChainsMap C R i i' fA fX w).symm

abbrev relativeSingularHomologyMap (n : ℕ) : relativeSingularHomology C R i n ⟶ relativeSingularHomology C R i' n :=
  HomologicalComplex.homologyMap (relativeSingularChainsMap C R i i' fA fX w) n

@[reassoc]
lemma toRelativeSingularHomology_naturality (n : ℕ) :
    toRelativeSingularHomology C R i n ≫ relativeSingularHomologyMap C R i i' fA fX w n =
      inclusionHomologyMap C R fX n ≫ toRelativeSingularHomology C R i' n := by
  have h := congrArg (HomologicalComplex.homologyMap · n)
    (cokernelProj_comp_relativeSingularChainsMap C R i i' fA fX w)
  simp only [HomologicalComplex.homologyMap_comp] at h
  exact h

@[reassoc]
lemma pairConnectingHom_naturality (hi : Function.Injective i) (hi' : Function.Injective i') (n m : ℕ)
    (h : m + 1 = n) :
    pairConnectingHom C R i hi n m h ≫ inclusionHomologyMap C R fA m =
      relativeSingularHomologyMap C R i i' fA fX w n ≫ pairConnectingHom C R i' hi' n m h :=
  HomologicalComplex.HomologySequence.δ_naturality (pairShortComplexMap C R i i' fA fX w)
    (pairShortComplex_shortExact C R i hi) (pairShortComplex_shortExact C R i' hi') n m _

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  (X : TopCat.{w}) (U V : Set X)

abbrev interInclusionRight : TopCat.of ↥(U ∩ V) ⟶ TopCat.of V :=
  subspaceInclusionOfSubset (Set.inter_subset_right : U ∩ V ⊆ V)

lemma interInclusionRight_injective : Function.Injective (interInclusionRight (X := X) U V) :=
  Set.inclusion_injective Set.inter_subset_right

abbrev excisionChainMap :
    cokernel (singularChainsMap C R (interInclusionRight (X := X) U V)) ⟶
      cokernel (singularChainsMap C R (subspaceInclusion X U)) :=
  relativeSingularChainsMap C R (interInclusionRight (X := X) U V) (subspaceInclusion X U)
    (subspaceInclusionOfSubset (Set.inter_subset_left : U ∩ V ⊆ U)) (subspaceInclusion X V) rfl

abbrev leftSubspaceToSmallChains : singularChains C R (TopCat.of U) ⟶ smallChains C R X (pairCover U V) :=
  subspaceToSmallChains C R X (pairCover U V) U (exists_subset_pairCover_left U V)

abbrev rightSubspaceToSmallChains : singularChains C R (TopCat.of V) ⟶ smallChains C R X (pairCover U V) :=
  subspaceToSmallChains C R X (pairCover U V) V (exists_subset_pairCover_right U V)

instance instMonoLeftSubspaceToSmallChains : Mono (leftSubspaceToSmallChains C R X U V) :=
  haveI := mono_singularChainsMap_of_injective C R (subspaceInclusion_injective X U)
  mono_of_mono_fac (subspaceToSmallChains_smallChainsInclusion C R X (pairCover U V) U (exists_subset_pairCover_left U V))

abbrev relativeSmallChains : ChainComplex C ℕ := cokernel (leftSubspaceToSmallChains C R X U V)

lemma shortExact_cokernelSequence_leftSubspaceToSmallChains :
    (ShortComplex.cokernelSequence (leftSubspaceToSmallChains C R X U V)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _) (instMonoLeftSubspaceToSmallChains C R X U V)
    inferInstance

def relativeChainsToRelativeSmallChains :
    cokernel (singularChainsMap C R (interInclusionRight (X := X) U V)) ⟶ relativeSmallChains C R X U V :=
  cokernel.map _ _ (singularChainsMap C R (subspaceInclusionOfSubset (Set.inter_subset_left : U ∩ V ⊆ U)))
    (rightSubspaceToSmallChains C R X U V) (by
      rw [singularChainsMap_subspaceInclusionOfSubset_subspaceToSmallChains C R X (pairCover U V)
          Set.inter_subset_right (exists_inter_subset_pairCover U V) (exists_subset_pairCover_right U V),
        singularChainsMap_subspaceInclusionOfSubset_subspaceToSmallChains C R X (pairCover U V)
          Set.inter_subset_left (exists_inter_subset_pairCover U V) (exists_subset_pairCover_left U V)])

@[reassoc (attr := simp)]
lemma cokernelProj_comp_relativeChainsToRelativeSmallChains :
    cokernel.π _ ≫ relativeChainsToRelativeSmallChains C R X U V = rightSubspaceToSmallChains C R X U V ≫ cokernel.π _ :=
  cokernel.π_desc _ _ _

def biprodToRelative :
    subspaceChains C R U ⊞ subspaceChains C R V ⟶
      cokernel (singularChainsMap C R (interInclusionRight (X := X) U V)) :=
  biprod.desc 0 (cokernel.π _)

lemma interChainsToBiprod_comp_biprodToRelative : interChainsToBiprod C R U V ≫ biprodToRelative C R X U V = 0 := by
  rw [interChainsToBiprod, biprodToRelative, biprod.lift_desc, comp_zero, zero_add, Preadditive.neg_comp,
    neg_eq_zero]
  exact cokernel.condition _

def smallToRelative :
    smallChains C R X (pairCover U V) ⟶ cokernel (singularChainsMap C R (interInclusionRight (X := X) U V)) :=
  (CokernelCofork.IsColimit.desc' (coverChainsShortComplex_shortExact C R U V).gIsCokernel
    (biprodToRelative C R X U V) (interChainsToBiprod_comp_biprodToRelative C R X U V)).1

@[reassoc (attr := simp)]
lemma biprodChainsToSmallChains_smallToRelative :
    biprodChainsToSmallChains C R U V ≫ smallToRelative C R X U V = biprodToRelative C R X U V :=
  (CokernelCofork.IsColimit.desc' (coverChainsShortComplex_shortExact C R U V).gIsCokernel
    (biprodToRelative C R X U V) (interChainsToBiprod_comp_biprodToRelative C R X U V)).2

@[reassoc (attr := simp)]
lemma leftSubspaceToSmallChains_smallToRelative : leftSubspaceToSmallChains C R X U V ≫ smallToRelative C R X U V = 0 := by
  have h : leftSubspaceToSmallChains C R X U V = biprod.inl ≫ biprodChainsToSmallChains C R U V := by simp [biprodChainsToSmallChains]
  rw [h, Category.assoc, biprodChainsToSmallChains_smallToRelative, biprodToRelative, biprod.inl_desc]

@[reassoc (attr := simp)]
lemma rightSubspaceToSmallChains_smallToRelative :
    rightSubspaceToSmallChains C R X U V ≫ smallToRelative C R X U V = cokernel.π _ := by
  have h : rightSubspaceToSmallChains C R X U V = biprod.inr ≫ biprodChainsToSmallChains C R U V := by simp [biprodChainsToSmallChains]
  rw [h, Category.assoc, biprodChainsToSmallChains_smallToRelative, biprodToRelative, biprod.inr_desc]

def relativeSmallChainsToRelative :
    relativeSmallChains C R X U V ⟶ cokernel (singularChainsMap C R (interInclusionRight (X := X) U V)) :=
  cokernel.desc _ (smallToRelative C R X U V) (leftSubspaceToSmallChains_smallToRelative C R X U V)

@[reassoc (attr := simp)]
lemma cokernelProj_comp_relativeSmallChainsToRelative :
    cokernel.π _ ≫ relativeSmallChainsToRelative C R X U V = smallToRelative C R X U V :=
  cokernel.π_desc _ _ _

def relativeChainsIsoRelativeSmallChains :
    cokernel (singularChainsMap C R (interInclusionRight (X := X) U V)) ≅ relativeSmallChains C R X U V where
  hom := relativeChainsToRelativeSmallChains C R X U V
  inv := relativeSmallChainsToRelative C R X U V
  hom_inv_id := by
    apply coequalizer.hom_ext
    rw [cokernelProj_comp_relativeChainsToRelativeSmallChains_assoc, cokernelProj_comp_relativeSmallChainsToRelative, rightSubspaceToSmallChains_smallToRelative, Category.comp_id]
  inv_hom_id := by
    apply coequalizer.hom_ext
    haveI : Epi (biprodChainsToSmallChains C R U V) := (coverChainsShortComplex_shortExact C R U V).epi_g
    rw [cokernelProj_comp_relativeSmallChainsToRelative_assoc, Category.comp_id, ← cancel_epi (biprodChainsToSmallChains C R U V),
      biprodChainsToSmallChains_smallToRelative_assoc]
    apply biprod.hom_ext'
    · rw [biprodToRelative, biprod.inl_desc_assoc, zero_comp, biprodChainsToSmallChains, biprod.inl_desc_assoc]
      exact (cokernel.condition _).symm
    · rw [biprodToRelative, biprod.inr_desc_assoc, cokernelProj_comp_relativeChainsToRelativeSmallChains, biprodChainsToSmallChains,
        biprod.inr_desc_assoc]

def relativeSmallChainsInclusion :
    relativeSmallChains C R X U V ⟶ cokernel (singularChainsMap C R (subspaceInclusion X U)) :=
  cokernel.map _ _ (𝟙 _) (smallChainsInclusion C R X (pairCover U V))
    (by rw [Category.id_comp, subspaceToSmallChains_smallChainsInclusion])

@[reassoc (attr := simp)]
lemma cokernelProj_comp_relativeSmallChainsInclusion :
    cokernel.π _ ≫ relativeSmallChainsInclusion C R X U V = smallChainsInclusion C R X (pairCover U V) ≫ cokernel.π _ :=
  cokernel.π_desc _ _ _

@[simps]
def relativeSmallShortComplexMap :
    ShortComplex.cokernelSequence (leftSubspaceToSmallChains C R X U V) ⟶ pairShortComplex C R (subspaceInclusion X U) where
  τ₁ := 𝟙 _
  τ₂ := smallChainsInclusion C R X (pairCover U V)
  τ₃ := relativeSmallChainsInclusion C R X U V
  comm₁₂ := by
    change 𝟙 _ ≫ singularChainsMap C R (subspaceInclusion X U) = leftSubspaceToSmallChains C R X U V ≫ _
    rw [Category.id_comp, subspaceToSmallChains_smallChainsInclusion]
  comm₂₃ := by exact (cokernelProj_comp_relativeSmallChainsInclusion C R X U V).symm

lemma quasiIso_relativeSmallChainsInclusion [QuasiIso (smallChainsInclusion C R X (pairCover U V))] :
    QuasiIso (relativeSmallChainsInclusion C R X U V) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃ (relativeSmallShortComplexMap C R X U V)
    (shortExact_cokernelSequence_leftSubspaceToSmallChains C R X U V)
    (pairShortComplex_shortExact C R _ (subspaceInclusion_injective X U))
    (by change QuasiIso (𝟙 _); infer_instance)
    (by change QuasiIso (smallChainsInclusion C R X (pairCover U V)); infer_instance)

lemma excisionChainMap_eq_comp :
    excisionChainMap C R X U V = (relativeChainsIsoRelativeSmallChains C R X U V).hom ≫ relativeSmallChainsInclusion C R X U V := by
  apply coequalizer.hom_ext
  change cokernel.π _ ≫ _ = cokernel.π _ ≫ _
  rw [cokernelProj_comp_relativeSingularChainsMap, relativeChainsIsoRelativeSmallChains, cokernelProj_comp_relativeChainsToRelativeSmallChains_assoc, cokernelProj_comp_relativeSmallChainsInclusion,
    subspaceToSmallChains_smallChainsInclusion_assoc]

theorem quasiIso_excisionChainMap (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    QuasiIso (excisionChainMap C R X U V) := by
  haveI := quasiIso_smallChainsInclusion_pairCover U V C R hU hV hUV
  haveI := quasiIso_relativeSmallChainsInclusion C R X U V
  rw [excisionChainMap_eq_comp]
  infer_instance

def excisionIso (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) :
    relativeSingularHomology C R (interInclusionRight (X := X) U V) n ≅ relativeSingularHomology C R (subspaceInclusion X U) n :=
  haveI := quasiIso_excisionChainMap C R X U V hU hV hUV
  isoOfQuasiIsoAt (excisionChainMap C R X U V) n

@[simp] lemma excisionIso_hom (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) :
    (excisionIso C R X U V hU hV hUV n).hom =
      relativeSingularHomologyMap C R (interInclusionRight (X := X) U V) (subspaceInclusion X U)
        (subspaceInclusionOfSubset (Set.inter_subset_left : U ∩ V ⊆ U)) (subspaceInclusion X V) rfl n :=
  rfl

end

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
