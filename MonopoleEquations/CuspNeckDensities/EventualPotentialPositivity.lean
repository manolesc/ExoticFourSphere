import MonopoleEquations.CuspNeckDensities.DensityPositivity
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DensityPositivity
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

theorem eventually_exists_collarStretch_lt_baseBound (hPun : PunctureEstimatesHold) (hXi : CollarStretchFamilyProperties) :
    EventuallyInChoiceOrder fun P => ∃ B₁ : ℝ, B₁ < P.baseBound ∧ CollarStretchProperties P.basePuncture P.halfBaseModulus P.sliceParam B₁ := by
  refine Eventually.of_forall fun c tw G Gi ρ ψ sm _ _ _ _ => ?_
  rw [eventually_sequentialChoiceFilter_iff]
  filter_upwards [eventually_gt_atTop (10 : ℝ)] with l0 hl0
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ss hss
  refine Eventually.of_forall fun Mc => ?_
  have hp := (hPun l0 hl0).puncturePos_bounds
  have h1 : 0 < puncturePos l0 := lt_of_lt_of_le (by positivity) hp.1
  have h2 : puncturePos l0 ≤ 1 := hp.2.trans (Real.exp_le_one_iff.2 (by linarith))
  obtain ⟨B₁, hB⟩ := hXi (puncturePos l0) (l0 / 2) ss h1 h2 (by linarith) hss
  filter_upwards [eventually_gt_atTop B₁] with B0 hB0
  exact ⟨B₁, hB0, hB⟩

end MonopoleEquations.DensityPositivity

namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.BubbleGluing

theorem eventuallyPotentialPos [Fact EventuallyQualitativeConditions] [Fact CoordinateRegularityHolds] [Fact CuspDepthPropertiesHold] [Fact PotentialAreaRegularOfAdmissible] [Fact EventuallyPotentialSmooth] [Fact EventuallyPotentialAreaPos] [Fact EventuallyPotentialGradientPos]
    [Fact PunctureEstimatesHold] [Fact TraceSecondDerivRules] [Fact RegularizedMaxSecondDerivSumGeMin] [Fact LatticeBumpSumProperties] [Fact PeriodicCosecantProfileProperties] [Fact SmoothDiffeoFamilyClosure] [Fact CollarStretchFamilyProperties]
    [Fact ProfileFunctionProperties] : EventuallyPotentialPos := by
  have hxi := DensityPositivity.eventually_exists_collarStretch_lt_baseBound (Fact.out : PunctureEstimatesHold) (Fact.out : CollarStretchFamilyProperties)
  have h := ((((Fact.out : EventuallyQualitativeConditions).and (Fact.out : EventuallyPotentialSmooth)).and (Fact.out : EventuallyPotentialAreaPos)).and
    (Fact.out : EventuallyPotentialGradientPos)).and hxi
  refine EventuallyInChoiceOrder.mono h ?_
  rintro P ⟨⟨⟨⟨hadm, hU⟩, hUAP⟩, hUg⟩, hX⟩
  exact DensityPositivity.PositivityHypotheses.traceSecondDerivDensityPos
    { isAdmissible := hadm, coordinateFamilySpec := (Fact.out : CoordinateRegularityHolds) P hadm, depthProperties := (Fact.out : CuspDepthPropertiesHold) P hadm,
      initialDensityProperties := (Fact.out : PotentialAreaRegularOfAdmissible) P hadm, densityProperties := hU, traceSecondDerivInitialDensityPos := hUAP, gluedDensityPos := hUg, punctureProperties := Fact.out,
      sumSecondDerivProperties := Fact.out, regularizedMaxSecondDerivSumGeMin := Fact.out, latticeBumpSumProperties := Fact.out, periodicCosecantProfileProperties := Fact.out, smoothDiffeoFamilyClosure := @Fact.out SmoothDiffeoFamilyClosure _,
      profileFunctionProperties := Fact.out, exists_bodyEstimate_lt_threshold := hX }

instance instFactEventuallyPotentialPos
    [Fact EventuallyQualitativeConditions] [Fact CoordinateRegularityHolds] [Fact CuspDepthPropertiesHold] [Fact PotentialAreaRegularOfAdmissible] [Fact EventuallyPotentialSmooth] [Fact EventuallyPotentialAreaPos] [Fact EventuallyPotentialGradientPos]
    [Fact PunctureEstimatesHold] [Fact TraceSecondDerivRules] [Fact RegularizedMaxSecondDerivSumGeMin] [Fact LatticeBumpSumProperties] [Fact PeriodicCosecantProfileProperties] [Fact SmoothDiffeoFamilyClosure] [Fact CollarStretchFamilyProperties]
    [Fact ProfileFunctionProperties] : Fact EventuallyPotentialPos := ⟨eventuallyPotentialPos⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
