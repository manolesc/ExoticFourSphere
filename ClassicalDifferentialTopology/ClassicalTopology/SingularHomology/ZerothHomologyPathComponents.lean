import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.SingularChainComplex
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.LinearAlgebra.DirectSum.Finsupp

universe w v u

noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial Opposite AlgebraicTopology

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace SingularSimplex

variable {X : TopCat.{w}}

def Simplex.pathComponent (σ : Simplex X 0) : ZerothHomotopy X := Quotient.mk (pathSetoid X) σ.point

@[simp] lemma pathComponent_pointSimplex (x : X) :
    (pointSimplex X x).pathComponent = Quotient.mk (pathSetoid X) x := by
  first | rfl | (simp [Simplex.pathComponent]; done) | (simp [Simplex.pathComponent]; rfl)

lemma pathComponent_face_zero_eq_pathComponent_face_one (τ : Simplex X 1) :
    Simplex.pathComponent ((TopCat.toSSet.obj X).δ 0 τ) =
      Simplex.pathComponent ((TopCat.toSSet.obj X).δ 1 τ) := by
  simp only [Simplex.pathComponent, Simplex.point_face]
  apply Quotient.sound
  exact ⟨(PathConnectedSpace.somePath _ _).map τ.toContinuousMap.continuous⟩

end SingularSimplex

open SingularSimplex

section

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  (R : C) (X : TopCat.{w})

def augmentationPathComponents : (singularChains C R X).X 0 ⟶ ∐ fun _ : ZerothHomotopy X => R :=
  Sigma.map' (fun σ : Simplex X 0 => σ.pathComponent) (fun _ => 𝟙 R)

@[reassoc (attr := simp)]
lemma simplexInclusion_augmentationPathComponents (σ : Simplex X 0) :
    singularSimplexInclusion C R X 0 σ ≫ augmentationPathComponents C R X = Sigma.ι (fun _ : ZerothHomotopy X => R) σ.pathComponent :=
  (Sigma.ι_comp_map' _ _ _).trans (Category.id_comp _)

@[reassoc (attr := simp)]
lemma d_augmentationPathComponents : (singularChains C R X).d 1 0 ≫ augmentationPathComponents C R X = 0 := by
  apply singularChains_hom_ext
  intro τ
  rw [simplexInclusion_d_one_zero_assoc, Preadditive.sub_comp, simplexInclusion_augmentationPathComponents, simplexInclusion_augmentationPathComponents,
    pathComponent_face_zero_eq_pathComponent_face_one, sub_self, comp_zero]

variable [CategoryWithHomology C]

lemma simplexInclusion_pointSimplex_pOpcycles_eq_of_joined {x y : X} (h : Joined x y) :
    singularSimplexInclusion C R X 0 (pointSimplex X x) ≫ (singularChains C R X).pOpcycles 0 =
      singularSimplexInclusion C R X 0 (pointSimplex X y) ≫ (singularChains C R X).pOpcycles 0 := by
  have h' := (simplexInclusion_pathSimplex_d C R X h.somePath) =≫ (singularChains C R X).pOpcycles 0
  rw [Category.assoc, HomologicalComplex.d_pOpcycles, comp_zero, Preadditive.sub_comp] at h'
  exact (sub_eq_zero.mp h'.symm).symm

def opcyclesZeroIsoCoprodPathComponents :
    (singularChains C R X).opcycles 0 ≅ ∐ fun _ : ZerothHomotopy X => R where
  hom := (singularChains C R X).descOpcycles (augmentationPathComponents C R X) 1 (by simp)
    (d_augmentationPathComponents C R X)
  inv := Sigma.desc fun c => singularSimplexInclusion C R X 0 (pointSimplex X c.out) ≫ (singularChains C R X).pOpcycles 0
  hom_inv_id := by
    rw [← cancel_epi ((singularChains C R X).pOpcycles 0),
      HomologicalComplex.p_descOpcycles_assoc, Category.comp_id]
    apply singularChains_hom_ext
    intro σ
    rw [simplexInclusion_augmentationPathComponents_assoc, Sigma.ι_desc, ← pointSimplex_point σ, pathComponent_pointSimplex, pointSimplex_point]
    rw [← pointSimplex_point σ]
    apply simplexInclusion_pointSimplex_pOpcycles_eq_of_joined
    exact Quotient.exact (Quotient.out_eq (Quotient.mk (pathSetoid X) σ.point))
  inv_hom_id := by
    apply Sigma.hom_ext
    intro c
    erw [Sigma.ι_desc_assoc, Category.assoc, HomologicalComplex.p_descOpcycles,
      simplexInclusion_augmentationPathComponents, pathComponent_pointSimplex, Quotient.out_eq, Category.comp_id]

def homologyZeroIsoCoprodPathComponents : singularHomology C R X 0 ≅ ∐ fun _ : ZerothHomotopy X => R :=
  (singularChains C R X).isoHomologyι₀ ≪≫ opcyclesZeroIsoCoprodPathComponents C R X

end

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
