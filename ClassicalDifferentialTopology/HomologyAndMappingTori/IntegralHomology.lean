import Mathlib.Geometry.Manifold.PoincareConjecture
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Topology.CWComplex.Classical.Finite

namespace ClassicalDifferentialTopology.HomologyAndMappingTori

open CategoryTheory CategoryTheory.Limits

noncomputable abbrev integralSingularHomology (k : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)

noncomputable abbrev integralHomology (X : Type) [TopologicalSpace X] (k : ℕ) : ModuleCat.{0} ℤ :=
  (integralSingularHomology k).obj (TopCat.of X)

end ClassicalDifferentialTopology.HomologyAndMappingTori
