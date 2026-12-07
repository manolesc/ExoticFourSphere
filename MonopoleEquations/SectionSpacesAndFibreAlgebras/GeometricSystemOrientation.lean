import MonopoleEquations.SectionSpacesAndFibreAlgebras.OrientationSignAtZero
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations

theorem geometric_orientation_holds [Fact DeformationOperatorSplitting] [Fact GeometricSystemCorrespondence] [Fact ScaledSystemValid] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionFiniteIndex]
    [Fact EllipticRegularityBootstrap] [Fact DeformationOperatorProperties] [Fact FibreAlgebraOperationsContinuousLinear] [Fact SplittingExtendsToCompletedLevel] [Fact ContinuousExtensionProperties] [Fact ExistsCoordinateScale] [Fact CoordinateScaleDifferentialBounds]
    [Fact BundleCocyclesOrthogonal] [Fact OrientationActionSignCalculus] [Fact GaugeGroupPreservesOrientation] [Fact OrientationSignWellDefined] [Fact OperatorsWithSymbolElliptic] [Fact BundlePairAxioms] : GeometricIndexAndOrientation := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 𝒮 hg k hk J G _ 𝒢 val hR
  exact ⟨fun t x => DeformationOrientationSign.index_gaugeSystemOperator_eq_deformationPair hP B 𝒟 𝒮 hg k hk J G 𝒢 val hR t x,
    fun hO t g hgm γ hγ => DeformationOrientationSign.orientationActionSign_deformationOperator_zero_eq_one hP B 𝒟 𝒮 hg k hk J G 𝒢 val hR hO t g hgm γ hγ⟩

instance instFactGeometricSystemOrientation
    [Fact DeformationOperatorSplitting] [Fact GeometricSystemCorrespondence] [Fact ScaledSystemValid] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionFiniteIndex]
    [Fact EllipticRegularityBootstrap] [Fact DeformationOperatorProperties] [Fact FibreAlgebraOperationsContinuousLinear] [Fact SplittingExtendsToCompletedLevel] [Fact ContinuousExtensionProperties] [Fact ExistsCoordinateScale] [Fact CoordinateScaleDifferentialBounds]
    [Fact BundleCocyclesOrthogonal] [Fact OrientationActionSignCalculus] [Fact GaugeGroupPreservesOrientation] [Fact OrientationSignWellDefined] [Fact OperatorsWithSymbolElliptic] [Fact BundlePairAxioms] :
    Fact GeometricIndexAndOrientation := ⟨geometric_orientation_holds⟩

end MonopoleEquations
