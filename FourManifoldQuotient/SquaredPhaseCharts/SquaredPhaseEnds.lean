import FourManifoldQuotient.SquaredPhaseCharts.SquaredPhaseMiddle

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Metric Complex

noncomputable section
namespace FourManifoldQuotient
namespace SquaredPhase
open TubeChartCoordinates

variable {k : Parameters}

theorem squaredPhaseOnPiece_firstEnd (P : ℂ → ℂ) (κ : ComplexTwoSpace) : squaredPhaseOnPiece k P .firstEnd κ = (unitVector κ.1 / unitVector κ.2) ^ 2 := rfl

theorem squaredPhaseOnPiece_secondEnd (P : ℂ → ℂ) (κ : ComplexTwoSpace) : squaredPhaseOnPiece k P .secondEnd κ = (unitVector κ.2 / unitVector κ.1) ^ 2 * P (complexLogNorm κ) := rfl

end SquaredPhase
end FourManifoldQuotient
