import MonopoleEquations.QuasiCharts.EvenPlaneRotation
open scoped ContDiff Topology Real
noncomputable section
namespace MonopoleEquations
namespace TubeModelGeometry
open WarpedModelCoordinates

theorem modelDataCompatibility [Fact IsRadialChange] [Fact OrthogonalComplexStructureFacts] : ModelDataCompatibility :=
  ⟨rfl, rfl, warpedMetric_zero_logConformalFactor, warpedMetric_zero_firstFiberWarp, warpedMetric_zero_secondFiberWarp, warpedMetric_zero_orthonormalFrame, modelCoordinateInv_spec (Fact.out : IsRadialChange), fun k l ε hk hl hε => exists_deckLattice_area_mesh k l ε hk hl hε,
    fun α => ⟨isOrientedOrthogonalNormalizingIf_evenPlaneRotation (Fact.out : OrthogonalComplexStructureFacts) α, evenPlaneRotation_comp_neg α, isOrientedOrthogonalNormalizingIf_evenPlaneRotation_pi (Fact.out : OrthogonalComplexStructureFacts), leftRightMulCLM_quaternionExpJ α⟩⟩

instance instFactModelDataCompatibility [Fact IsRadialChange] [Fact OrthogonalComplexStructureFacts] : Fact ModelDataCompatibility := ⟨modelDataCompatibility⟩

end TubeModelGeometry
end MonopoleEquations
