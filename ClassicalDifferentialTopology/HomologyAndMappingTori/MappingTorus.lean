import Mathlib.Geometry.Manifold.PoincareConjecture
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

namespace ClassicalDifferentialTopology.HomologyAndMappingTori

section

variable {F : Type} [TopologicalSpace F]

def mappingTorusRel (φ : F ≃ₜ F) (a b : F × ℝ) : Prop :=
  b = (φ a.1, a.2 - 1)

def TwistedProductQuotient (φ : F ≃ₜ F) : Type :=
  Quot (mappingTorusRel φ)

instance instTopologicalSpaceMappingTorus (φ : F ≃ₜ F) : TopologicalSpace (TwistedProductQuotient φ) :=
  instTopologicalSpaceQuot

end

end ClassicalDifferentialTopology.HomologyAndMappingTori
