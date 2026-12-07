import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.RelativeSmallChains
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.PairExactSequence
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.HomotopyInvariance

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial Opposite AlgebraicTopology

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

open SingularSimplex

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  {A X A' X' A'' X'' : TopCat.{w}} (i : A ⟶ X) (i' : A' ⟶ X') (i'' : A'' ⟶ X'')

@[simp]
lemma relativeSingularChainsMap_id (w : i ≫ 𝟙 X = 𝟙 A ≫ i) :
    relativeSingularChainsMap C R i i (𝟙 A) (𝟙 X) w = 𝟙 _ := by
  apply coequalizer.hom_ext
  change cokernel.π _ ≫ _ = cokernel.π _ ≫ _
  rw [cokernelProj_comp_relativeSingularChainsMap, Category.comp_id]
  change ((singularChainComplexFunctor C).obj R).map (𝟙 X) ≫ _ = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

@[reassoc]
lemma relativeSingularChainsMap_comp (fA : A ⟶ A') (fX : X ⟶ X') (w : i ≫ fX = fA ≫ i')
    (gA : A' ⟶ A'') (gX : X' ⟶ X'') (w' : i' ≫ gX = gA ≫ i'')
    (w'' : i ≫ (fX ≫ gX) = (fA ≫ gA) ≫ i'') :
    relativeSingularChainsMap C R i i' fA fX w ≫ relativeSingularChainsMap C R i' i'' gA gX w' =
      relativeSingularChainsMap C R i i'' (fA ≫ gA) (fX ≫ gX) w'' := by
  apply coequalizer.hom_ext
  change cokernel.π _ ≫ _ = cokernel.π _ ≫ _
  rw [cokernelProj_comp_relativeSingularChainsMap_assoc, cokernelProj_comp_relativeSingularChainsMap, cokernelProj_comp_relativeSingularChainsMap]
  change _ = ((singularChainComplexFunctor C).obj R).map (fX ≫ gX) ≫ _
  rw [CategoryTheory.Functor.map_comp, Category.assoc]

lemma relativeSingularHomologyMap_id (w : i ≫ 𝟙 X = 𝟙 A ≫ i) (k : ℕ) :
    relativeSingularHomologyMap C R i i (𝟙 A) (𝟙 X) w k = 𝟙 _ := by
  rw [relativeSingularHomologyMap, relativeSingularChainsMap_id, HomologicalComplex.homologyMap_id]
  rfl

@[reassoc]
lemma relativeSingularHomologyMap_comp (fA : A ⟶ A') (fX : X ⟶ X') (w : i ≫ fX = fA ≫ i')
    (gA : A' ⟶ A'') (gX : X' ⟶ X'') (w' : i' ≫ gX = gA ≫ i'')
    (w'' : i ≫ (fX ≫ gX) = (fA ≫ gA) ≫ i'') (k : ℕ) :
    relativeSingularHomologyMap C R i i' fA fX w k ≫ relativeSingularHomologyMap C R i' i'' gA gX w' k =
      relativeSingularHomologyMap C R i i'' (fA ≫ gA) (fX ≫ gX) w'' k := by
  have h := congrArg (HomologicalComplex.homologyMap · k)
    (relativeSingularChainsMap_comp C R i i' i'' fA fX w gA gX w' w'')
  simp only [HomologicalComplex.homologyMap_comp] at h
  exact h

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  {A X A' X' : TopCat.{w}} (i : A ⟶ X) (i' : A' ⟶ X') (fA : A ⟶ A') (fX : X ⟶ X')
  (w : i ≫ fX = fA ≫ i')

theorem quasiIso_relativeSingularChainsMap (hi : Function.Injective i)
    (hi' : Function.Injective i') (hA : ∀ k, IsIso (inclusionHomologyMap C R fA k))
    (hX : ∀ k, IsIso (inclusionHomologyMap C R fX k)) :
    QuasiIso (relativeSingularChainsMap C R i i' fA fX w) := by
  have h₁ : QuasiIso (pairShortComplexMap C R i i' fA fX w).τ₁ := by
    rw [quasiIso_iff]; intro k; rw [quasiIsoAt_iff_isIso_homologyMap]; exact hA k
  have h₂ : QuasiIso (pairShortComplexMap C R i i' fA fX w).τ₂ := by
    rw [quasiIso_iff]; intro k; rw [quasiIsoAt_iff_isIso_homologyMap]; exact hX k
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ (pairShortComplexMap C R i i' fA fX w)
    (pairShortComplex_shortExact C R i hi) (pairShortComplex_shortExact C R i' hi') h₁ h₂

theorem isIso_relativeSingularHomologyMap (hi : Function.Injective i) (hi' : Function.Injective i')
    (hA : ∀ k, IsIso (inclusionHomologyMap C R fA k)) (hX : ∀ k, IsIso (inclusionHomologyMap C R fX k)) (k : ℕ) :
    IsIso (relativeSingularHomologyMap C R i i' fA fX w k) := by
  haveI := quasiIso_relativeSingularChainsMap C R i i' fA fX w hi hi' hA hX
  change IsIso (HomologicalComplex.homologyMap (relativeSingularChainsMap C R i i' fA fX w) k)
  infer_instance

def relativeSingularHomologyIsoOfHomologyIso (hi : Function.Injective i) (hi' : Function.Injective i')
    (hA : ∀ k, IsIso (inclusionHomologyMap C R fA k)) (hX : ∀ k, IsIso (inclusionHomologyMap C R fX k)) (k : ℕ) :
    relativeSingularHomology C R i k ≅ relativeSingularHomology C R i' k :=
  haveI := isIso_relativeSingularHomologyMap C R i i' fA fX w hi hi' hA hX k
  asIso (relativeSingularHomologyMap C R i i' fA fX w k)

@[simp]
lemma relativeSingularHomologyIsoOfHomologyIso_hom (hi : Function.Injective i) (hi' : Function.Injective i')
    (hA : ∀ k, IsIso (inclusionHomologyMap C R fA k)) (hX : ∀ k, IsIso (inclusionHomologyMap C R fX k)) (k : ℕ) :
    (relativeSingularHomologyIsoOfHomologyIso C R i i' fA fX w hi hi' hA hX k).hom = relativeSingularHomologyMap C R i i' fA fX w k :=
  rfl

omit w in
lemma isIso_singularHomologyMap_of_isIso [IsIso fX] (k : ℕ) : IsIso (inclusionHomologyMap C R fX k) := by
  change IsIso ((HomologicalComplex.homologyFunctor C _ k).map
    (((singularChainComplexFunctor C).obj R).map fX))
  infer_instance

def relativeSingularHomologyIsoOfIsIsoPair [IsIso fA] [IsIso fX] (hi : Function.Injective i)
    (hi' : Function.Injective i') (k : ℕ) : relativeSingularHomology C R i k ≅ relativeSingularHomology C R i' k :=
  relativeSingularHomologyIsoOfHomologyIso C R i i' fA fX w hi hi' (isIso_singularHomologyMap_of_isIso C R fA)
    (isIso_singularHomologyMap_of_isIso C R fX) k

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  (Y : TopCat.{w}) {A B : Set Y} (hAB : A ⊆ B)

omit C R in
lemma subspaceInclusion_comp_id : subspaceInclusion Y A ≫ 𝟙 Y = subspaceInclusionOfSubset hAB ≫ subspaceInclusion Y B := rfl

abbrev relativeSingularHomologyMapOfSubset (k : ℕ) : relativeSingularHomology C R (subspaceInclusion Y A) k ⟶ relativeSingularHomology C R (subspaceInclusion Y B) k :=
  relativeSingularHomologyMap C R (subspaceInclusion Y A) (subspaceInclusion Y B) (subspaceInclusionOfSubset hAB) (𝟙 Y)
    (subspaceInclusion_comp_id Y hAB) k

def relativeSingularHomologyIsoOfSubset (h : ∀ k, IsIso (singularHomologyMap C R (subspaceInclusionOfSubset hAB) k)) (k : ℕ) :
    relativeSingularHomology C R (subspaceInclusion Y A) k ≅ relativeSingularHomology C R (subspaceInclusion Y B) k :=
  relativeSingularHomologyIsoOfHomologyIso C R (subspaceInclusion Y A) (subspaceInclusion Y B) (subspaceInclusionOfSubset hAB) (𝟙 Y)
    (subspaceInclusion_comp_id Y hAB) (subspaceInclusion_injective Y A) (subspaceInclusion_injective Y B) h
    (isIso_singularHomologyMap_of_isIso C R (𝟙 Y)) k

@[simp]
lemma relativeSingularHomologyIsoOfSubset_hom (h : ∀ k, IsIso (singularHomologyMap C R (subspaceInclusionOfSubset hAB) k)) (k : ℕ) :
    (relativeSingularHomologyIsoOfSubset C R Y hAB h k).hom = relativeSingularHomologyMapOfSubset C R Y hAB k := rfl

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  (Y : TopCat.{w}) {A U : Set Y}

omit C R in
lemma union_compl_eq_univ_of_subset (hAU : A ⊆ U) : U ∪ Aᶜ = Set.univ :=
  Set.eq_univ_of_forall fun y => by
    by_cases hy : y ∈ A
    · exact Or.inl (hAU hy)
    · exact Or.inr hy

def relativeSingularHomologyLocalizationIso (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U)
    (h : ∀ k, IsIso (singularHomologyMap C R (subspaceInclusionOfSubset hAU) k)) (k : ℕ) :
    relativeSingularHomology C R (subspaceInclusion Y A) k ≅ relativeSingularHomology C R (interInclusionRight (X := Y) U Aᶜ) k :=
  relativeSingularHomologyIsoOfSubset C R Y hAU h k ≪≫
    (excisionIso C R Y U Aᶜ hU hA.isOpen_compl (union_compl_eq_univ_of_subset Y hAU) k).symm

@[reassoc]
lemma relativeSingularHomologyLocalizationIso_hom_comp_excision (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U)
    (h : ∀ k, IsIso (singularHomologyMap C R (subspaceInclusionOfSubset hAU) k)) (k : ℕ) :
    (relativeSingularHomologyLocalizationIso C R Y hA hU hAU h k).hom ≫
        relativeSingularHomologyMap C R (interInclusionRight (X := Y) U Aᶜ) (subspaceInclusion Y U)
          (subspaceInclusionOfSubset (Set.inter_subset_left : U ∩ Aᶜ ⊆ U)) (subspaceInclusion Y Aᶜ) rfl k =
      relativeSingularHomologyMapOfSubset C R Y hAU k := by
  rw [relativeSingularHomologyLocalizationIso, Iso.trans_hom, Category.assoc, Iso.symm_hom,
    ← excisionIso_hom C R Y U Aᶜ hU hA.isOpen_compl (union_compl_eq_univ_of_subset Y hAU) k,
    Iso.inv_hom_id, Category.comp_id, relativeSingularHomologyIsoOfSubset_hom]

end

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
