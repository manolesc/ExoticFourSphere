import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SimplicialChainComplex
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.OpenCoverExactSequence
import Mathlib.Algebra.Homology.QuasiIso

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial Opposite AlgebraicTopology

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

open SingularSimplex

structure SmallChainsDeformationRetract (X : TopCat.{w}) {ι : Type*} (U : ι → Set X) where
  retraction : ∀ n, Chain X n →ₗ[ℤ] IntegralChain (smallSimplicialSet X U) n
  homotopyOperator : ∀ n, Chain X n →ₗ[ℤ] Chain X (n + 1)
  simplicialBoundary_comp_retraction : ∀ n, simplicialBoundary (smallSimplicialSet X U) n ∘ₗ retraction (n + 1) = retraction n ∘ₗ boundary X n
  retraction_comp_inclusion : ∀ n, retraction n ∘ₗ simplicialChainPushforward (smallSimplicialSetInclusion X U) n = LinearMap.id
  id_sub_inclusion_comp_retraction_zero : LinearMap.id - simplicialChainPushforward (smallSimplicialSetInclusion X U) 0 ∘ₗ retraction 0 = boundary X 0 ∘ₗ homotopyOperator 0
  id_sub_inclusion_comp_retraction_succ : ∀ n, LinearMap.id - simplicialChainPushforward (smallSimplicialSetInclusion X U) (n + 1) ∘ₗ retraction (n + 1) =
    boundary X (n + 1) ∘ₗ homotopyOperator (n + 1) + homotopyOperator n ∘ₗ boundary X n

namespace SmallChainsDeformationRetract

variable {X : TopCat.{w}} {ι : Type*} {U : ι → Set X} (d : SmallChainsDeformationRetract X U)

def retractionSimplicialChainMap : SimplicialChainMap (TopCat.toSSet.obj X) (smallSimplicialSet X U) := ⟨d.retraction, d.simplicialBoundary_comp_retraction⟩

@[simp] lemma retractionSimplicialChainMap_component (n : ℕ) : d.retractionSimplicialChainMap.component n = d.retraction n := rfl

lemma ofHom_comp_retractionSimplicialChainMap : (SimplicialChainMap.ofHom (smallSimplicialSetInclusion X U)).comp d.retractionSimplicialChainMap = SimplicialChainMap.id := by
  ext n : 1
  simp only [SimplicialChainMap.comp_component, SimplicialChainMap.ofHom_component, retractionSimplicialChainMap_component, SimplicialChainMap.id_component]
  exact d.retraction_comp_inclusion n

def simplicialChainHomotopy : SimplicialChainHomotopy (TopCat.toSSet.obj X) (TopCat.toSSet.obj X) SimplicialChainMap.id
    (d.retractionSimplicialChainMap.comp (SimplicialChainMap.ofHom (smallSimplicialSetInclusion X U))) where
  hom := d.homotopyOperator
  sub_zero_eq_boundary_comp_hom := d.id_sub_inclusion_comp_retraction_zero
  sub_succ_eq_boundary_comp_hom_add_hom_comp_boundary := d.id_sub_inclusion_comp_retraction_succ

section

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] (R : C)

def retractionChainMap : singularChains C R X ⟶ smallChains C R X U :=
  chainComplexHomOfSimplicialChainMap (C := C) (R := R) d.retractionSimplicialChainMap

lemma retractionChainMap_eq : d.retractionChainMap C R = chainComplexHomOfSimplicialChainMap (C := C) (R := R) d.retractionSimplicialChainMap := rfl

lemma smallChainsInclusion_eq :
    smallChainsInclusion C R X U = chainComplexHomOfSimplicialChainMap (C := C) (R := R) (SimplicialChainMap.ofHom (smallSimplicialSetInclusion X U)) :=
  (chainComplexHomOfSimplicialChainMap_ofHom _).symm

@[reassoc (attr := simp)]
lemma smallChainsInclusion_retractionChainMap : smallChainsInclusion C R X U ≫ d.retractionChainMap C R = 𝟙 _ := by
  rw [smallChainsInclusion_eq, retractionChainMap_eq]
  exact (chainComplexHomOfSimplicialChainMap_comp _ _).symm.trans
    (by rw [ofHom_comp_retractionSimplicialChainMap, chainComplexHomOfSimplicialChainMap_id])

lemma retractionChainMap_smallChainsInclusion_eq :
    d.retractionChainMap C R ≫ smallChainsInclusion C R X U =
      chainComplexHomOfSimplicialChainMap (C := C) (R := R) (d.retractionSimplicialChainMap.comp (SimplicialChainMap.ofHom (smallSimplicialSetInclusion X U))) := by
  rw [smallChainsInclusion_eq, retractionChainMap_eq]
  exact (chainComplexHomOfSimplicialChainMap_comp _ _).symm

def homotopy : Homotopy (d.retractionChainMap C R ≫ smallChainsInclusion C R X U) (𝟙 (singularChains C R X)) :=
  (Homotopy.ofEq (d.retractionChainMap_smallChainsInclusion_eq C R)).trans
    ((homotopyOfSimplicialChainHomotopy (C := C) (R := R) d.simplicialChainHomotopy).symm.trans
      (Homotopy.ofEq chainComplexHomOfSimplicialChainMap_id))

def homotopyEquiv : HomotopyEquiv (smallChains C R X U) (singularChains C R X) where
  hom := smallChainsInclusion C R X U
  inv := d.retractionChainMap C R
  homotopyHomInvId := Homotopy.ofEq (d.smallChainsInclusion_retractionChainMap C R)
  homotopyInvHomId := d.homotopy C R

@[simp] lemma homotopyEquiv_hom : (d.homotopyEquiv C R).hom = smallChainsInclusion C R X U := rfl
@[simp] lemma homotopyEquiv_inv : (d.homotopyEquiv C R).inv = d.retractionChainMap C R := rfl

variable [CategoryWithHomology C]

@[reassoc (attr := simp)]
lemma homologyMap_smallChainsInclusion_retractionChainMap (n : ℕ) :
    HomologicalComplex.homologyMap (smallChainsInclusion C R X U) n ≫
      HomologicalComplex.homologyMap (d.retractionChainMap C R) n = 𝟙 _ := by
  rw [← HomologicalComplex.homologyMap_comp, smallChainsInclusion_retractionChainMap,
    HomologicalComplex.homologyMap_id]

@[reassoc (attr := simp)]
lemma homologyMap_retractionChainMap_smallChainsInclusion (n : ℕ) :
    HomologicalComplex.homologyMap (d.retractionChainMap C R) n ≫
      HomologicalComplex.homologyMap (smallChainsInclusion C R X U) n = 𝟙 _ := by
  rw [← HomologicalComplex.homologyMap_comp, (d.homotopy C R).homologyMap_eq,
    HomologicalComplex.homologyMap_id]

include d in
theorem isIso_homologyMap_smallChainsInclusion (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (smallChainsInclusion C R X U) n) :=
  ⟨HomologicalComplex.homologyMap (d.retractionChainMap C R) n, by simp, by simp⟩

include d in
theorem quasiIso_smallChainsInclusion : QuasiIso (smallChainsInclusion C R X U) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact d.isIso_homologyMap_smallChainsInclusion C R n

include d in
def homologyIso (n : ℕ) :
    (smallChains C R X U).homology n ≅ singularHomology C R X n :=
  @asIso _ _ _ _ (HomologicalComplex.homologyMap (smallChainsInclusion C R X U) n)
    (d.isIso_homologyMap_smallChainsInclusion C R n)

@[simp] lemma homologyIso_hom (n : ℕ) :
    (d.homologyIso C R n).hom = HomologicalComplex.homologyMap (smallChainsInclusion C R X U) n := rfl

end

end SmallChainsDeformationRetract

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
