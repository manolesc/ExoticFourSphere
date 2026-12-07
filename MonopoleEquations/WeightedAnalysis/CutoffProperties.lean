import MonopoleEquations.WeightedAnalysis.CutoffApproximation
open scoped Topology ContDiff
open Set Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane SlowWeightCutoff

theorem cutoffProperties_holds [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] : CutoffProperties := by
  refine ⟨fun n => ⟨contDiff_cutoff n, hasCompactSupport_cutoff n, tsupport_cutoff_subset n, fun z =>
    ⟨cutoff_nonneg n z, cutoff_le_one n z, cutoff_neg n z, fun hz h => cutoff_eq_one_of_slowWeight_le n hz h,
      fun h => cutoff_eq_zero_of_le_slowWeight n h⟩⟩, fun k => ?_, ?_⟩
  · obtain ⟨C, hC⟩ := exists_bound_scaledJetNormSq_cutoff k
    exact ⟨C, fun n z hz => hC n z hz⟩
  · intro W _ _ _ σ f hf hσ
    exact ⟨fun n => cutoff_smul_mem_rapidEquivariantSubmodule σ f hf hσ n, fun p k hi => tendsto_weightedNormSq_sub_cutoff_smul f hf p k hi⟩

instance instFactCutoffWeightedBounds [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] :
    Fact CutoffProperties := ⟨cutoffProperties_holds⟩

end MonopoleEquations
