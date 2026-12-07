import MonopoleEquations.ProductDecompositionDegree.CompatibleDataExistence

noncomputable section
namespace MonopoleEquations

theorem exists_gaugeData [Fact CompletedSpaceExtensionExists] [Fact ContinuousExtensionProperties] [Fact LocalOperatorsExist] [Fact HasMetricConnectionCalculus] [Fact HasSmoothSectionCalculus] [Fact CoordinateScaleDifferentialBounds]
    [Fact ExistsCoordinateScale] [Fact ExistsOperatorsWithSymbols] [Fact BundlePairAxioms] [Fact BundleCocyclesOrthogonal] [Fact HasAssociatedBundleCocycles] [Fact HasEquivariantBundleMaps] [Fact PassiveBlockFibreAlgebra]
    [Fact GaugeGroupSurjective] : CompatibleComponentDataExists := by
  intro X _ _ _ _ _ _ _ 𝒜 hcX r s s₁ V _ _ _ V₁ _ _ _ W _ _ _ S hS Y hY
  exact CompatibleDataExistence.exists_isCompatibleData (@Fact.out CompletedSpaceExtensionExists _) (@Fact.out ContinuousExtensionProperties _) (@Fact.out LocalOperatorsExist _) (@Fact.out HasMetricConnectionCalculus _)
    (@Fact.out HasSmoothSectionCalculus _) (@Fact.out CoordinateScaleDifferentialBounds _) (@Fact.out ExistsCoordinateScale _) (@Fact.out ExistsOperatorsWithSymbols _) (@Fact.out BundlePairAxioms _)
    (@Fact.out BundleCocyclesOrthogonal _) (@Fact.out HasAssociatedBundleCocycles _) (@Fact.out HasEquivariantBundleMaps _) (@Fact.out PassiveBlockFibreAlgebra _)
    (@Fact.out GaugeGroupSurjective _) hcX S hS Y hY

instance instFactCompatibleComponentDataExists
    [Fact CompletedSpaceExtensionExists] [Fact ContinuousExtensionProperties] [Fact LocalOperatorsExist] [Fact HasMetricConnectionCalculus] [Fact HasSmoothSectionCalculus] [Fact CoordinateScaleDifferentialBounds]
    [Fact ExistsCoordinateScale] [Fact ExistsOperatorsWithSymbols] [Fact BundlePairAxioms] [Fact BundleCocyclesOrthogonal] [Fact HasAssociatedBundleCocycles] [Fact HasEquivariantBundleMaps] [Fact PassiveBlockFibreAlgebra]
    [Fact GaugeGroupSurjective] : Fact CompatibleComponentDataExists := ⟨exists_gaugeData⟩

end MonopoleEquations
