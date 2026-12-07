import MonopoleEquations.RadialAndCylinderGauges.WeightedAlgebraMapStarMul
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations WeightedDerivativeClosure

theorem weightedAlgebraMapProperties_of_calculus [Fact ScaledDerivBigOCalculus] [Fact AwayFromOriginCalculus] : WeightedAlgebraMapProperties := fun y =>
  ⟨weightedAlgebraMap_const_one y, fun _ _ hw => ⟨allDerivsBounded_of_weightedAlgebraMap hw, scaledDerivBigO_zero_of_weightedAlgebraMap hw, scaledDerivBigO_scaledCovariantDeriv_of_weightedAlgebraMap hw, weightedAlgebraMap_star hw, fun _ _ hw' => weightedAlgebraMap_mul hw hw'⟩,
    fun l f hs he ht hfar => weightedAlgebraMap_of_smooth_of_bigO_of_weightedL2 y l f hs he ht hfar⟩

instance instFactWeightedAlgebra [Fact ScaledDerivBigOCalculus] [Fact AwayFromOriginCalculus] : Fact WeightedAlgebraMapProperties :=
  ⟨weightedAlgebraMapProperties_of_calculus⟩

end MonopoleEquations
