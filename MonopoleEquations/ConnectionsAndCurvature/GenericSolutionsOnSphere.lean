import MonopoleEquations.ConnectionsAndCurvature.FactorwiseMomentMap
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations

theorem solutionsGenericOnSphere_of_stabilizers [Fact SphereStabilizerStructure] [Fact ParallelProjectionTrivialOnNonzeroLevel] [Fact MomentMapNeZeroAndCentralTrivial] [Fact IntegralPropertiesHold]
    [Fact IntegratedEnergyIdentities] [Fact WeightedSolutionRescalesToUnweighted] : SolutionsGenericOnSphere := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P B M n π t η c hP hT hB hfin hsol hη hpos hblk
  have hX := Fact.out (p := WeightedSolutionRescalesToUnweighted) M (BlockWeightedExtension.unweighted π) hP hB (fun _ _ => zero_le_one)
  have hE : (BlockWeightedExtension.unweighted π).IsSolution M t η c := (hX.2.2.2.2.2 t η c).2 hsol
  exact weightedSolutionGenericOnSphere M (BlockWeightedExtension.unweighted π) hP hT hB hfin hE hη hpos hblk

instance instFactSolutionsGenericOnSphere
    [Fact SphereStabilizerStructure] [Fact ParallelProjectionTrivialOnNonzeroLevel] [Fact MomentMapNeZeroAndCentralTrivial] [Fact IntegralPropertiesHold] [Fact IntegratedEnergyIdentities]
    [Fact WeightedSolutionRescalesToUnweighted] : Fact SolutionsGenericOnSphere := ⟨solutionsGenericOnSphere_of_stabilizers⟩

end MonopoleEquations
