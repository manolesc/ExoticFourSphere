import MonopoleEquations.SectionSpacesAndFibreAlgebras.ZeroSetCompactness

noncomputable section

namespace MonopoleEquations

open ZeroSetRegularity

theorem exists_unperturbed_orientedCompletedRealization [Fact ScaledSystemValid] [Fact GeometricSystemCorrespondence] [Fact GeometricIrreducibleIff] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGaugeRegularity]
    [Fact LevelCompletionGlobalAxioms] [Fact LevelCompletionLocalSlice] [Fact EllipticRegularityBootstrap] [Fact RealizationPerturbationAdmissible] [Fact SmoothCompositionDifferentiable] [Fact BundleCocyclesOrthogonal] [Fact ContinuousExtensionProperties]
    [Fact InclusionProperties] [Fact OperationsPreserveAdmissibility] [Fact OrbitZeroSetCompactIffCompactLift] [Fact SecondCountableCompletedLevel] [Fact AtlasShrinkingExists] : RealizationZerosProperties := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 J ℛ N hN O hO
  exact ⟨fun t u => mem_zeroSet_iff hP ℛ hN O hO t u, exists_action_eq_smooth_of_mem_zeroSet hP ℛ hN O,
    fun t u u' => exists_action_eq_iff_isGaugeEquivalent hP ℛ t u u', isCompact_zeroSetOn_of_isCompact hP ℛ hN O hO⟩

instance instFactRealizationZerosProperties
    [Fact ScaledSystemValid] [Fact GeometricSystemCorrespondence] [Fact GeometricIrreducibleIff] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGaugeRegularity]
    [Fact LevelCompletionGlobalAxioms] [Fact LevelCompletionLocalSlice] [Fact EllipticRegularityBootstrap] [Fact RealizationPerturbationAdmissible] [Fact SmoothCompositionDifferentiable] [Fact BundleCocyclesOrthogonal] [Fact ContinuousExtensionProperties]
    [Fact InclusionProperties] [Fact OperationsPreserveAdmissibility] [Fact OrbitZeroSetCompactIffCompactLift] [Fact SecondCountableCompletedLevel] [Fact AtlasShrinkingExists] : Fact RealizationZerosProperties :=
  ⟨exists_unperturbed_orientedCompletedRealization⟩

end MonopoleEquations
