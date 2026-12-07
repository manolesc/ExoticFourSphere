import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.RelativeHomologyFunctoriality

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial Opposite AlgebraicTopology

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

open SingularSimplex

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)

instance instIsEmptySimplexOfIsEmpty (A : TopCat.{w}) [IsEmpty A] (n : ℕ) :
    IsEmpty (Simplex A n) :=
  ⟨fun σ => IsEmpty.false (σ.toContinuousMap (Classical.arbitrary _))⟩

lemma isZero_singularChains_of_isEmpty (A : TopCat.{w}) [IsEmpty A] :
    IsZero (singularChains C R A) := by
  rw [IsZero.iff_id_eq_zero]
  ext n
  exact singularChains_hom_ext _ _ fun σ => isEmptyElim σ

variable {A Y : TopCat.{w}} (i : A ⟶ Y)

lemma isIso_pairShortComplex_g_of_isEmpty [IsEmpty A] (hi : Function.Injective i) :
    IsIso (pairShortComplex C R i).g :=
  (pairShortComplex_shortExact C R i hi).isIso_g_iff.mpr (isZero_singularChains_of_isEmpty C R A)

lemma isIso_toRelativeSingularHomology_of_isEmpty [IsEmpty A] (hi : Function.Injective i) (k : ℕ) :
    IsIso (toRelativeSingularHomology C R i k) := by
  haveI := isIso_pairShortComplex_g_of_isEmpty C R i hi
  change IsIso ((HomologicalComplex.homologyFunctor C _ k).map (pairShortComplex C R i).g)
  infer_instance

def singularHomologyIsoRelativeOfIsEmpty [IsEmpty A] (hi : Function.Injective i) (k : ℕ) :
    singularHomology C R Y k ≅ relativeSingularHomology C R i k :=
  haveI := isIso_toRelativeSingularHomology_of_isEmpty C R i hi k
  asIso (toRelativeSingularHomology C R i k)

@[simp] lemma singularHomologyIsoRelativeOfIsEmpty_hom [IsEmpty A] (hi : Function.Injective i) (k : ℕ) :
    (singularHomologyIsoRelativeOfIsEmpty C R i hi k).hom = toRelativeSingularHomology C R i k := rfl

def singularHomologyIsoRelativeOfEqEmpty (Y : TopCat.{w}) (A : Set Y) (hA : A = ∅) (k : ℕ) :
    singularHomology C R Y k ≅ relativeSingularHomology C R (subspaceInclusion Y A) k :=
  haveI : IsEmpty (TopCat.of A) := by
    change IsEmpty A
    rw [hA]
    infer_instance
  singularHomologyIsoRelativeOfIsEmpty C R (subspaceInclusion Y A) (subspaceInclusion_injective Y A) k

@[simp] lemma singularHomologyIsoRelativeOfEqEmpty_hom (Y : TopCat.{w}) (A : Set Y) (hA : A = ∅) (k : ℕ) :
    (singularHomologyIsoRelativeOfEqEmpty C R Y A hA k).hom = toRelativeSingularHomology C R (subspaceInclusion Y A) k := rfl

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  {Y : TopCat.{w}} {A B : Set Y} (h : A ⊆ B)

lemma isIso_singularHomologyMap_inclusion_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv A B)
    (he : ∀ a : A, (e a : Y) = a) (k : ℕ) : IsIso (singularHomologyMap C R (subspaceInclusionOfSubset h) k) := by
  have hmap : subspaceInclusionOfSubset h = TopCat.ofHom (e.toFun) := by
    apply TopCat.ext
    intro a
    exact Subtype.ext (he a).symm
  rw [hmap, ← singularHomologyIsoOfHomotopyEquiv_hom]
  infer_instance

end

section

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  {Y Y' : Type w} [TopologicalSpace Y] [TopologicalSpace Y'] (φ : Y ≃ₜ Y')
  (A : Set Y) (A' : Set Y') (hφ : φ '' A = A')

def subspaceHomOfHomeomorph : TopCat.of A ⟶ TopCat.of A' :=
  TopCat.ofHom (((φ.image A).trans (Homeomorph.setCongr hφ)) : C(A, A'))

instance instIsIsoSubspaceHomOfHomeomorph : IsIso (subspaceHomOfHomeomorph φ A A' hφ) := by
  change IsIso (TopCat.isoOfHomeo (X := TopCat.of A) (Y := TopCat.of A')
    ((φ.image A).trans (Homeomorph.setCongr hφ))).hom
  infer_instance

@[simp] lemma subspaceHomOfHomeomorph_apply_coe (a : A) :
    ((subspaceHomOfHomeomorph φ A A' hφ) a : Y') = φ a := rfl

lemma subspaceInclusion_comp_homeomorph :
    subspaceInclusion (TopCat.of Y) A ≫ TopCat.ofHom (φ : C(Y, Y')) =
      subspaceHomOfHomeomorph φ A A' hφ ≫ subspaceInclusion (TopCat.of Y') A' := rfl

def relativeSingularHomologyIsoOfHomeomorph (k : ℕ) :
    relativeSingularHomology C R (subspaceInclusion (TopCat.of Y) A) k ≅ relativeSingularHomology C R (subspaceInclusion (TopCat.of Y') A') k :=
  haveI : IsIso (TopCat.ofHom (φ : C(Y, Y'))) := by
    change IsIso (TopCat.isoOfHomeo (X := TopCat.of Y) (Y := TopCat.of Y') φ).hom
    infer_instance
  relativeSingularHomologyIsoOfIsIsoPair C R (subspaceInclusion (TopCat.of Y) A) (subspaceInclusion (TopCat.of Y') A')
    (subspaceHomOfHomeomorph φ A A' hφ) (TopCat.ofHom (φ : C(Y, Y')))
    (subspaceInclusion_comp_homeomorph φ A A' hφ) (subspaceInclusion_injective (TopCat.of Y) A)
    (subspaceInclusion_injective (TopCat.of Y') A') k

@[simp] lemma relativeSingularHomologyIsoOfHomeomorph_hom (k : ℕ) :
    (relativeSingularHomologyIsoOfHomeomorph C R φ A A' hφ k).hom =
      relativeSingularHomologyMap C R (subspaceInclusion (TopCat.of Y) A) (subspaceInclusion (TopCat.of Y') A')
        (subspaceHomOfHomeomorph φ A A' hφ) (TopCat.ofHom (φ : C(Y, Y')))
        (subspaceInclusion_comp_homeomorph φ A A' hφ) k := rfl

end

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
