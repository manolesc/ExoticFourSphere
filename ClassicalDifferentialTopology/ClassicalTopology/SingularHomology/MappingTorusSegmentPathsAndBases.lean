import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.MappingTorusSections
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits Matrix
open scoped unitInterval

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace MappingTorusExactSequence

open MappingTorusOpenCover ClassicalDifferentialTopology.ClassicalTopology.MappingTorusOrbitSpace SingularSimplex

variable {F : Type} [TopologicalSpace F] (φ : F ≃ₜ F) (x₀ : F)

def segmentPath (a b : ℝ) : Path a b where
  toFun t := a + (t : ℝ) * (b - a)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

@[simp] lemma segmentPath_apply (a b : ℝ) (t : I) : segmentPath a b t = a + (t : ℝ) * (b - a) := rfl

def baseCircleParam : C(ℝ, TwistedProductQuotient φ) := ⟨fun t => TwistedProductQuotient.mk φ (toCover φ (x₀, t)),
  (TwistedProductQuotient.continuous_mk φ).comp (show Continuous (fun t : ℝ => ((x₀, t) : F × ℝ)) by fun_prop)⟩

@[simp] lemma baseCircleParam_apply (t : ℝ) : baseCircleParam φ x₀ t = TwistedProductQuotient.mk φ (toCover φ (x₀, t)) := rfl

def baseCircleSegmentPath (S : Set (TwistedProductQuotient φ)) (a b : ℝ) (h : ∀ t : I, baseCircleParam φ x₀ (segmentPath a b t) ∈ S) :
    Path (⟨baseCircleParam φ x₀ a, by simpa using h 0⟩ : S) ⟨baseCircleParam φ x₀ b, by simpa using h 1⟩ where
  toFun t := ⟨baseCircleParam φ x₀ (segmentPath a b t), h t⟩
  continuous_toFun := by fun_prop
  source' := by ext; simp
  target' := by ext; simp

@[simp] lemma baseCircleSegmentPath_apply_coe (S : Set (TwistedProductQuotient φ)) (a b : ℝ) (h) (t : I) :
    (baseCircleSegmentPath φ x₀ S a b h t : TwistedProductQuotient φ) = baseCircleParam φ x₀ (segmentPath a b t) := rfl

end MappingTorusExactSequence

namespace MappingTorusSections

open ClassicalDifferentialTopology.HomologyAndMappingTori (integralHomology integralSingularHomology mappingTorusRel)
open ClassicalDifferentialTopology.ClassicalTopology.LinearTorusMap (linearTorusMap)
open MappingTorusIntegralExactSequence (connectingHom mapSubIdLinearMap MapSubIdKer homologyToMapSubIdKer)

attribute [local instance] TorusIntegralHomology.free_integralHomology TorusIntegralHomology.finite_integralHomology

section

variable (φ : (Fin 4 → AddCircle (1 : ℝ)) ≃ₜ (Fin 4 → AddCircle (1 : ℝ)))
  (hφ : ⇑φ = linearTorusMap (Fin 4) lowerUnitriangularMatrixInv)

def torusDegreeZeroBasis : Module.Basis (Fin 1) ℤ (integralHomology (Fin 4 → AddCircle (1 : ℝ)) 0) :=
  TorusHomologyBasis.exteriorBasis (fun _ : Fin 1 => (OrderEmbedding.ofIsEmpty : Fin 0 ↪o Fin 4))
    (fun a b _ => Subsingleton.elim a b) (by simp)

theorem torusDegreeZeroBasis_apply (i : Fin 1) :
    torusDegreeZeroBasis i = pointClass (0 : Fin 4 → AddCircle (1 : ℝ)) := by
  have _h := @ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.singularHomologyZeroIsoOfPathConnected.eq_1.{0, 0, 1}
  rw [torusDegreeZeroBasis, TorusHomologyBasis.exteriorBasis_apply, pointClass_zero_eq_subtorusClass]

def kerDegreeZeroBasis : Module.Basis (Fin 1) ℤ (MapSubIdKer φ 0) :=
  torusDegreeZeroBasis.map ((LinearEquiv.ofEq _ _ (ker_mapSubIdLinearMap_zero φ hφ)).trans (LinearEquiv.ofTop ⊤ rfl)).symm

@[simp] theorem kerDegreeZeroBasis_apply (i : Fin 1) :
    (kerDegreeZeroBasis φ hφ i : integralHomology (Fin 4 → AddCircle (1 : ℝ)) 0) = pointClass (0 : Fin 4 → AddCircle (1 : ℝ)) := by
  rw [kerDegreeZeroBasis, Module.Basis.map_apply, ← torusDegreeZeroBasis_apply i]
  rfl

end

end MappingTorusSections

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
