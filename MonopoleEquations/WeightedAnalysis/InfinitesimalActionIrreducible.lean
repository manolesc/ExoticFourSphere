import MonopoleEquations.WeightedAnalysis.TrivialGaugeActionCommutator
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem infinitesimalActionIrreducible_holds [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] [Fact TipParallelSectionProperties]
    [Fact RealizationFieldEquationFormulas] [Fact RealizationAlgebraicIdentities] [Fact GaugeFixingIntegrationByParts] [Fact IntegralDerivVanishes] [Fact LinearizationCoordFormulas] [Fact GaugeActionCoordFormulas] : InfinitesimalActionIrreducible :=
  fun D hD 𝒮 hM => ⟨fun t u ξ h => GaugeActionFreeness.infinitesimalAction_eq_zero_of_gaugeFixing_eq_zero D hD 𝒮 hM t u ξ h,
    fun t u => ⟨GaugeActionFreeness.infinitesimalAction_injective D hD 𝒮 hM t u, GaugeActionFreeness.actsTrivially_of_gaugeAct_eq_self D hD 𝒮 hM t u⟩⟩

instance instFactInfinitesimalActionIrreducible
    [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] [Fact TipParallelSectionProperties]
    [Fact RealizationFieldEquationFormulas] [Fact RealizationAlgebraicIdentities] [Fact GaugeFixingIntegrationByParts] [Fact IntegralDerivVanishes] [Fact LinearizationCoordFormulas] [Fact GaugeActionCoordFormulas] :
    Fact InfinitesimalActionIrreducible := ⟨infinitesimalActionIrreducible_holds⟩

end MonopoleEquations
