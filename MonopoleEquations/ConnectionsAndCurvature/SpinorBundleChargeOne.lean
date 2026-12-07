import MonopoleEquations.ConnectionsAndCurvature.TopologicalChargeEqOne
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations

theorem spinorBundleChargeEqOne_of_facts [Fact CurvatureOfInducedConnections] [Fact CurvatureTensorSymmetries] [Fact ConnectionTransitionCovariance] [Fact ExistsConnection] [Fact TopologicalChargeIndepConnection]
    [Fact TopologicalChargeIndepMetric] [Fact ClutchedBundleHasRoundMetric] [Fact MetricJoinedToAnyMetric] [Fact VolumeScalarCurvatureDependOnMetric] [Fact ConstantCurvatureModels]
    [Fact SphereVolumeEq] : SpinorBundleChargeEqOne := by
  have hC : CurvatureOfInducedConnections := @Fact.out CurvatureOfInducedConnections _
  have hR : CurvatureTensorSymmetries := @Fact.out CurvatureTensorSymmetries _
  have hT : ConnectionTransitionCovariance := @Fact.out ConnectionTransitionCovariance _
  have hPE : ExistsConnection := @Fact.out ExistsConnection _
  have hCW : TopologicalChargeIndepConnection := @Fact.out TopologicalChargeIndepConnection _
  have hCWM : TopologicalChargeIndepMetric := @Fact.out TopologicalChargeIndepMetric _
  have hRM : ClutchedBundleHasRoundMetric := @Fact.out ClutchedBundleHasRoundMetric _
  have hMP : MetricJoinedToAnyMetric := @Fact.out MetricJoinedToAnyMetric _
  have hvol : VolumeScalarCurvatureDependOnMetric := @Fact.out VolumeScalarCurvatureDependOnMetric _
  have hMF : ConstantCurvatureModels := @Fact.out ConstantCurvatureModels _
  have hRV : SphereVolumeEq := @Fact.out SphereVolumeEq _
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P B M f hP hk
  exact ⟨TopologicalChargeComputation.exists_isConnection_eq_selfDualConnectionForm hT hPE M f hP hk, TopologicalChargeComputation.topologicalCharge_eq_integral_curvature hC hR hT hPE hCW M f hP hk,
    fun ⟨T⟩ => TopologicalChargeComputation.topologicalCharge_eq_one hC hR hT hPE hCWM hRM hMP hvol hMF hRV hCW M f hP hk T⟩

instance instFactSpinorBundleChargeEqOne
    [Fact CurvatureOfInducedConnections] [Fact CurvatureTensorSymmetries] [Fact ConnectionTransitionCovariance] [Fact ExistsConnection] [Fact TopologicalChargeIndepConnection]
    [Fact TopologicalChargeIndepMetric] [Fact ClutchedBundleHasRoundMetric] [Fact MetricJoinedToAnyMetric] [Fact VolumeScalarCurvatureDependOnMetric] [Fact ConstantCurvatureModels]
    [Fact SphereVolumeEq] : Fact SpinorBundleChargeEqOne := ⟨spinorBundleChargeEqOne_of_facts⟩

end MonopoleEquations
