import MonopoleEquations.CuspNeckDensities.DensityLatticePeriodicity
import MonopoleEquations.CuspNeckDensities.TwistedCoordinateDensitySmoothness
import MonopoleEquations.CuspNeckDensities.DensityReflectionSymmetry
import MonopoleEquations.CuspNeckDensities.CuspDensityComparison
import MonopoleEquations.CuspNeckDensities.CuspStripBound
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations MonopoleEquations.BubbleGluing MonopoleEquations.CuspDensityBounds

theorem eventuallyPotentialSmooth_of_properties [Fact EventuallyQualitativeConditions] [Fact CoordinateRegularityHolds] [Fact CuspDepthPropertiesHold] [Fact PotentialAreaRegularOfAdmissible] [Fact PunctureEstimatesHold] [Fact LatticeBumpSumProperties] [Fact LatticeBumpSumLogGrowthBound]
    [Fact PeriodicCosecantProfileProperties] [Fact TwoLogCosecantProfileProperties] [Fact TwoArtanhHalfProperties] [Fact RegularizedMaxSecondDerivSumGeMin] [Fact NeckRescalingFamilyProperties] : EventuallyPotentialSmooth := by
  have hyp : ∀ P : LengthIndependentData, P.IsAdmissible → DensityHypotheses P := fun P hP =>
    ⟨hP, (Fact.out : CoordinateRegularityHolds) P hP, (Fact.out : CuspDepthPropertiesHold) P hP, (Fact.out : PotentialAreaRegularOfAdmissible) P hP, Fact.out, Fact.out,
      Fact.out, Fact.out, Fact.out, Fact.out, Fact.out, Fact.out⟩
  have hE : EventuallyQualitativeConditions := Fact.out
  unfold EventuallyPotentialSmooth
  filter_upwards [hE] with c hc tw G Gi ρ ψ sm hG hρ hψ hsm
  have h1 := hc tw G Gi ρ ψ sm hG hρ hψ hsm
  rw [eventually_sequentialChoiceFilter_iff] at h1 ⊢
  filter_upwards [h1] with l0 h2
  obtain ⟨ss1, h3⟩ := h2.exists
  obtain ⟨Mc1, h4⟩ := h3.exists
  obtain ⟨B01, h5⟩ := h4.exists
  obtain ⟨M, hM⟩ := exists_initialDensityBoundedNearThreshold (hyp _ h5)
  filter_upwards [h2] with ss h3
  filter_upwards [h3, eventually_ge_atTop (M + 1 + 2 * Real.log (l0 / 4 + 2 + ss))] with Mc h4 hMc
  filter_upwards [h4] with B0 h5
  have H := hyp _ h5
  exact ⟨isOpen_setOf_baseBound_lt_and_mem_densityDomain H, contDiffOn_density_of_initialDensityBounded H hM hMc, density_add_latticePoint H, density_reflection H, exists_density_eq_cuspDensity_of_le_cuspDepth H, strip_bound_of_densityHypotheses H⟩

instance instFactEventuallyPotentialSmooth
    [Fact EventuallyQualitativeConditions] [Fact CoordinateRegularityHolds] [Fact CuspDepthPropertiesHold] [Fact PotentialAreaRegularOfAdmissible] [Fact PunctureEstimatesHold] [Fact LatticeBumpSumProperties] [Fact LatticeBumpSumLogGrowthBound]
    [Fact PeriodicCosecantProfileProperties] [Fact TwoLogCosecantProfileProperties] [Fact TwoArtanhHalfProperties] [Fact RegularizedMaxSecondDerivSumGeMin] [Fact NeckRescalingFamilyProperties] : Fact EventuallyPotentialSmooth := ⟨eventuallyPotentialSmooth_of_properties⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
