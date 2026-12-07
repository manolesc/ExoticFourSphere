import MonopoleEquations.WeightedAnalysis.CoerciveWeightedEstimate
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane WeightedFirstOrderEstimates

theorem weightedEllipticEstimate [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] [Fact CutoffProperties] [Fact LocalToGlobalWeightedEstimate] [Fact ScaledInteriorEstimate] :
    WeightedEllipticEstimate := by
  intro W _ _ _ W' _ _ _ σ γ B hγ hB p k
  have hW : ScaleFunctionsProperties := Fact.out
  have hJ : ScaledJetCalculus := Fact.out
  have hT : ScaledDerivBoundedCalculus := Fact.out
  have hCut : CutoffProperties := Fact.out
  have hC : LocalToGlobalWeightedEstimate := Fact.out
  have hL : ScaledInteriorEstimate := Fact.out
  refine ⟨?_, fun hco => exists_weightedNormSq_succ_le_of_isCoercive hW hJ hT hC hL hCut γ hγ hB hco p k⟩
  obtain ⟨C, -, hC1⟩ := exists_weightedNormSq_succ_le_weightedNormSq_zero hW hJ hT hC hL γ hγ hB p k
  exact ⟨C, hC1⟩

instance instFactWeightedEstimate
    [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] [Fact CutoffProperties] [Fact LocalToGlobalWeightedEstimate] [Fact ScaledInteriorEstimate] :
    Fact WeightedEllipticEstimate := ⟨weightedEllipticEstimate⟩

end MonopoleEquations
