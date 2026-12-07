import MonopoleEquations.ConnectionsAndCurvature.QuaternionConjugateAtlas
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Set
noncomputable section
namespace MonopoleEquations
namespace QuaternionConjugateAtlas

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]

variable {𝒜 : FiniteAtlas X}

theorem mapInCoords_id (𝒜' : FiniteAtlas X) (a : Fin 𝒜.numCharts) (b : Fin 𝒜'.numCharts) :
    𝒜.mapInCoords 𝒜' id a b = 𝒜'.chart b ∘ (𝒜.chart a).symm := rfl

end

end QuaternionConjugateAtlas
end MonopoleEquations
