import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.MappingTorusMapSubIdKerCoker
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.MappingTorusSegmentPathsAndBases
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.AlternatingRankSum

noncomputable section

open CategoryTheory

namespace ClassicalDifferentialTopology.ClassicalTopology.SingularHomology

namespace TorusFiniteHomology

theorem finiteHomologyVanishingAbove_torus (n : ℕ) : FiniteHomologyVanishingAbove (Fin n → AddCircle (1 : ℝ)) n where
  module_finite k := TorusIntegralHomology.finite_integralHomology n k
  subsingleton_of_lt k hk := ModuleCat.subsingleton_of_isZero (TorusIntegralHomology.isZero_integralHomology_of_lt (n := n) (k := k) hk)

end TorusFiniteHomology

end ClassicalDifferentialTopology.ClassicalTopology.SingularHomology
