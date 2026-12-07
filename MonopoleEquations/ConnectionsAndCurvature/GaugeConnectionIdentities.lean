import MonopoleEquations.ConnectionsAndCurvature.ParallelBilinearMaps
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open ConnectionCurvatureIdentities

theorem gaugeConnectionIdentities_of_twoFormDecomposition [Fact CurvatureOfInducedConnections] [Fact TwoFormDecomposition] : GaugeConnectionIdentities where
  adjointConnection_isMetricOn_and_curvature he hA := adjointConnection_identities he hA
  connections_isMetricOn h he hA := connections_isMetricOn h he hA
  curvature_eq_infinitesimalAction h he hA := curvature_spinorConnections (Fact.out : CurvatureOfInducedConnections) h he hA
  hasParallelAnticommutingSymbol e U A h := hasParallelAnticommutingSymbol_symbol (Fact.out : TwoFormDecomposition) e U A h
  isParallelBilinear_maps e U A h := ⟨isParallelBilinear_infinitesimalAction h U A, isParallelBilinear_infinitesimalAction h U A,
    fun t => ⟨couplingScaledPolarizedMomentMap _ t, couplingScaledPolarizedMomentMap_apply _ t, isParallelBilinear_couplingScaledPolarizedMomentMap h e U A t⟩, ⟨polarizedInnerAction _, polarizedInnerAction_apply _, isParallelBilinear_polarizedInnerAction h e U A⟩,
    ⟨selfDualQuaternionActionMul _, selfDualQuaternionActionMul_eq_imQuaternionTensorAction _, isParallelBilinear_selfDualQuaternionActionMul h e U A⟩, ⟨cotangentSymbolMul _, cotangentSymbolMul_apply _, isParallelBilinear_cotangentSymbolMul (Fact.out : TwoFormDecomposition) h e U A⟩⟩

instance instFactGaugeConnectionIdentities [Fact CurvatureOfInducedConnections] [Fact TwoFormDecomposition] : Fact GaugeConnectionIdentities :=
  ⟨gaugeConnectionIdentities_of_twoFormDecomposition⟩

end MonopoleEquations
