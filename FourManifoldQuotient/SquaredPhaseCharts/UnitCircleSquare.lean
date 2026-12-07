import FourManifoldQuotient.SquaredPhaseCharts.TubeChartCoordinates
import Mathlib

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Metric Complex

noncomputable section
namespace FourManifoldQuotient
namespace UnitCircleSquare
open TubeChartCoordinates

theorem sqUnitOfIm_eq (s : ℝ) : sqUnitOfIm s = ((Real.sqrt (1 - s ^ 2) : ℝ) + s * I) ^ 2 := rfl

end UnitCircleSquare
end FourManifoldQuotient
