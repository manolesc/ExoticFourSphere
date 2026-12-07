import MonopoleEquations.ConnectionsAndCurvature.VolumeScalarCurvatureOfEqualMetrics
open scoped Manifold
noncomputable section
namespace MonopoleEquations

theorem volumeScalarCurvatureDependOnMetric [Fact LocalIsometryNaturality] [Fact NaturalUnderLocalIsometry] [Fact VolumeRestrictChartEq] : VolumeScalarCurvatureDependOnMetric := by
  intro X _ _ _ _ _ _ _ 𝒜 𝒜' G G' hip
  exact ⟨MetricAtlasIndependence.isLocalIsometry_mapInCoords_of_metricInner_eq G G' hip, MetricAtlasIndependence.volume_eq_of_metricInner_eq G G' hip, MetricAtlasIndependence.globalize_scalarCurvature_eq_of_metricInner_eq G G' hip⟩

instance instFactVolumeScalarCurvatureDependOnMetric
    [Fact LocalIsometryNaturality] [Fact NaturalUnderLocalIsometry] [Fact VolumeRestrictChartEq] : Fact VolumeScalarCurvatureDependOnMetric := ⟨volumeScalarCurvatureDependOnMetric⟩

end MonopoleEquations
