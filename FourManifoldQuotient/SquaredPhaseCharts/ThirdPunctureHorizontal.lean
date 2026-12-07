import FourManifoldQuotient.SquaredPhaseCharts.TubeChartCoordinates

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Metric Complex

noncomputable section
namespace FourManifoldQuotient
namespace FacePuncture
open TubeChartCoordinates

lemma thirdPuncture_horizontalNeg : TubeFace.thirdPuncture .horizontalNeg = -1 := rfl
lemma thirdPuncture_horizontalNegDeck : TubeFace.thirdPuncture .horizontalNegDeck = -1 := rfl
lemma thirdPuncture_horizontal : TubeFace.thirdPuncture .horizontal = 1 := rfl
lemma thirdPuncture_horizontalDeck : TubeFace.thirdPuncture .horizontalDeck = 1 := rfl

end FacePuncture
end FourManifoldQuotient
