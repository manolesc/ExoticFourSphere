import MonopoleEquations.RadialAndCylinderGauges.DeformationInnerCoercivity
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations

theorem linearizedCrossTermAndMassBound [Fact WarpedFrameFormulas] [Fact WarpedCurvatureDivergenceFormulas] : LinearizedCrossTermAndMassBound :=
  ⟨fun t₀ t' h₀ h' => ⟨4 * LinearizedOperatorCoercivity.symbolNormErrorConst, fun m U hm c v hc hv z hz =>
    LinearizedOperatorCoercivity.deformationFirstOrderPart_crossTerm_eq t₀ t' h₀ h' m U hm c v hc hv z hz⟩, LinearizedOperatorCoercivity.exists_mul_norm_sq_le_deformationWeightedInner_of_near⟩

instance instFactLinearizedCrossTermAndMassBound [Fact WarpedFrameFormulas] [Fact WarpedCurvatureDivergenceFormulas] : Fact LinearizedCrossTermAndMassBound :=
  ⟨linearizedCrossTermAndMassBound⟩

end MonopoleEquations
