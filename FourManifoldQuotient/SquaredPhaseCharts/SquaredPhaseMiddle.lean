import FourManifoldQuotient.SquaredPhaseCharts.TubeChartCoordinates
import Mathlib

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Metric Complex

noncomputable section
namespace FourManifoldQuotient
namespace SquaredPhase
open TubeChartCoordinates

variable {k : Parameters}

section
variable (P : ℂ → ℂ)

theorem squaredPhaseOnPiece_middle (u : ComplexTwoSpace) : squaredPhaseOnPiece k P .middle u = squaredPhaseGeneric k u := rfl

end

end SquaredPhase
end FourManifoldQuotient
