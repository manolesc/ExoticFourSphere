import MonopoleEquations.RadialAndCylinderGauges.WeightedConfigurationRegularity
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations

theorem weightedVariationCharacterization_of_properties [Fact ScaledDerivBigOCalculus] [Fact AwayFromOriginCalculus] [Fact ScaledDerivBigOIffExpBound] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] [Fact CylinderCoverProperties] :
    WeightedVariationCharacterization := fun τ hτ =>
  ⟨WeightedVariationComponents.weightedVariation_iff Fact.out Fact.out hτ,
    fun v hs he h0 hf => WeightedVariationComponents.weightedVariation_of_scaledDerivBigO_zero Fact.out Fact.out hτ v hs he h0 hf,
    fun y c hc => WeightedVariationComponents.weightedConfiguration_regularity Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out hτ y c hc⟩

instance instFactWeightedVariation
    [Fact ScaledDerivBigOCalculus] [Fact AwayFromOriginCalculus] [Fact ScaledDerivBigOIffExpBound] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] [Fact CylinderCoverProperties] :
    Fact WeightedVariationCharacterization := ⟨weightedVariationCharacterization_of_properties⟩

end MonopoleEquations
