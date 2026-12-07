import MonopoleEquations.ConnectionsAndCurvature.ConformalScalarCurvature

noncomputable section
namespace MonopoleEquations

open ConformalCurvature in
theorem metricConformalChange [Fact CurvatureOfInducedConnections] [Fact CurvatureIdentities] : MetricConformalChange where
  isSmoothOn_conformalRescale := fun h hφ hpos => isSmoothOn_conformalRescale h hφ hpos
  directionalDeriv_conformalRescale := fun e φ f x i => directionalDeriv_conformalRescale e φ f x i
  volumeDensity_conformalRescale := volumeDensity_conformalRescale
  connectionCoeff_conformalRescale := fun h hφ hpos _ hx i j k => ⟨structureCoeff_conformalRescale h hφ hpos hx i j k, connectionCoeff_conformalRescale h hφ hpos hx i j k⟩
  curvatureTensor_conformalRescale := fun h hφ hpos x hx i j k l => curvatureTensor_conformalRescale h hφ hpos x hx i j k l
  scalarCurvature_conformalRescale := fun h hφ hpos x hx =>
    ⟨scalarCurvature_conformalRescale h hφ hpos x hx, curvatureSelfDualBlock_conformalRescale h hφ hpos x hx, curvatureAntiSelfDualBlock_conformalRescale h hφ hpos x hx⟩

instance instFactMetricConformalChange [Fact CurvatureOfInducedConnections] [Fact CurvatureIdentities] : Fact MetricConformalChange :=
  ⟨metricConformalChange⟩

end MonopoleEquations
