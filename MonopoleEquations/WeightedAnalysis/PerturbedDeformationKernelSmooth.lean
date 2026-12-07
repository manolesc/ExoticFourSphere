import MonopoleEquations.WeightedAnalysis.DeformationOperatorInjectivity
noncomputable section
namespace MonopoleEquations

theorem perturbedDeformationKernelSmooth [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact SmoothLiftCalculus] [Fact SliceCompletionValues] [Fact SliceCompletionGlobalAxioms]
    [Fact PerturbationExtendsToCompletion] [Fact ApproximableIsClosedIdeal] : PerturbedDeformationKernelSmooth := by
  intro SX SY SL SV SA ST _ _ _ _ _ _ _ _ _ _ _ _ 𝒮 hV J G _ 𝒢 val hR hJ n N DN O hN l t u
  exact ⟨PerturbedLinearization.deformationOperator_injective_iff_isPerturbedRegular hV hJ hR hN O l t u, PerturbedLinearization.isFiniteRankLimit_deformationOperator_sub hV hJ hR hN O l t _⟩

instance instFactLinearizedPerturbation
    [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact SmoothLiftCalculus] [Fact SliceCompletionValues] [Fact SliceCompletionGlobalAxioms]
    [Fact PerturbationExtendsToCompletion] [Fact ApproximableIsClosedIdeal] : Fact PerturbedDeformationKernelSmooth := ⟨perturbedDeformationKernelSmooth⟩

end MonopoleEquations
