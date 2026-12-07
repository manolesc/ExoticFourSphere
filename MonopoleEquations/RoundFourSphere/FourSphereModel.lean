import MonopoleEquations.RoundFourSphere.ClutchedBundleStatements
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
open scoped ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace FourSphereModel

abbrev FourSphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1

instance instMeasurableSpaceFourSphere : MeasurableSpace FourSphere := borel FourSphere
instance instOpenSetsGenerateMeasurableFourSphere : BorelSpace FourSphere := ⟨rfl⟩

theorem exists_compactInversionChartManifold : ExistsCompactInversionChartManifold := by
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (4 + 1))) = 4 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine ⟨FourSphere, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_⟩
  exact sphereHasInversionCharts ⟨Diffeomorph.refl _ _ _⟩

end FourSphereModel

theorem exists_compactInversionChartManifold : ExistsCompactInversionChartManifold := FourSphereModel.exists_compactInversionChartManifold
instance instFactSphereExistence : Fact ExistsCompactInversionChartManifold := ⟨exists_compactInversionChartManifold⟩

end MonopoleEquations
