import MonopoleEquations.WeightedAnalysis.CircleFluxVanishing
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem noFluxOfOrthogonal_holds [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] [Fact LinearizationCoordFormulas] [Fact TipParallelSectionProperties] [Fact ScaleFunctionsProperties]
    [Fact ScaledDerivBoundedCalculus] [Fact IntegralDerivVanishes] [Fact GaugeFixingIntegrationByParts] [Fact EvenPolarIntegral] : NoFluxOfOrthogonal := by
  intro D hD s ζ hs hR hg hhyp r hr p hp
  exact CircleFluxIntegral.circleFlux_eq_zero D hD s hp (CircleFluxIntegral.contDiffOn_of_isRapidlyDecaying_weighted hR) hs hg (hhyp p hp) hr

instance instFactFluxCirculation
    [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] [Fact LinearizationCoordFormulas] [Fact TipParallelSectionProperties] [Fact ScaleFunctionsProperties]
    [Fact ScaledDerivBoundedCalculus] [Fact IntegralDerivVanishes] [Fact GaugeFixingIntegrationByParts] [Fact EvenPolarIntegral] : Fact NoFluxOfOrthogonal :=
  ⟨noFluxOfOrthogonal_holds⟩

end MonopoleEquations
