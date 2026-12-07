import MonopoleEquations.ConnectionsAndCurvature.CircleFactorGaugeTransformation
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations

theorem flatUnitCircleConnections_holds [Fact SphereClosedFormsExact] [Fact ExactFormSelfDualIntegralEq] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus]
    [Fact HasEquivariantBundleMaps] [Fact HasAssociatedBundleCocycles] [Fact GaugeConnectionIdentities] [Fact HasSmoothOperations] [Fact FieldStrengthIdentities] [Fact IntegratedEnergyIdentities]
    [Fact TwoFormDecomposition] [Fact AtlasPropertiesHold] : FlatPhaseFactorsOnSphere := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P B M A S hP hT hA
  letI : MeasurableSpace X := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  exact ⟨CircleFactorFlatness.exists_isConnection_fieldStrength_inr_eq_zero M S hP hT hA,
    fun b h => CircleFactorFlatness.fieldStrength_inr_eq_zero_of_selfDual_eq_zero M hP hT hA b h,
    fun A₁ hA₁ hoff hfP => CircleFactorFlatness.exists_isGaugeTransformation_eq_gaugeTransform M S hP hT hA A₁ hA₁ hoff hfP⟩

instance instFactFlatBifundamentalConnections
    [Fact SphereClosedFormsExact] [Fact ExactFormSelfDualIntegralEq] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus]
    [Fact HasEquivariantBundleMaps] [Fact HasAssociatedBundleCocycles] [Fact GaugeConnectionIdentities] [Fact HasSmoothOperations] [Fact FieldStrengthIdentities] [Fact IntegratedEnergyIdentities]
    [Fact TwoFormDecomposition] [Fact AtlasPropertiesHold] : Fact FlatPhaseFactorsOnSphere := ⟨flatUnitCircleConnections_holds⟩

end MonopoleEquations
