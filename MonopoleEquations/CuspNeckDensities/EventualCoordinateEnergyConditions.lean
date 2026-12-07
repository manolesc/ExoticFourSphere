import MonopoleEquations.CuspNeckDensities.UniformTimeCharts
import MonopoleEquations.CuspNeckDensities.PeriodLatticeEndCharts
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.UniformChartAssembly
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

theorem eventuallyInChoiceOrder_le_terminalDepth (K : ℝ) : EventuallyInChoiceOrder fun P => K ≤ P.constants.terminalDepth := by
  have h : ∀ᶠ c in constantChoiceFilter, K ≤ c.terminalDepth := by
    rw [eventually_constantChoiceFilter_iff]
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
        eventually_ge_atTop K
  unfold EventuallyInChoiceOrder
  filter_upwards [h] with c hc tw G Gi ρ ψ sm _ _ _ _
  rw [eventually_sequentialChoiceFilter_iff]
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => hc

theorem neg_thickRadius_le_logNorm_of_one_le_norm (P : LengthIndependentData) (hs : P.StandardHypotheses) (c0 : ℝ) (hc0 : 0 < c0)
    (hfar : ∀ z : ℂ, |z.im| ≤ π → 1 / 10 ≤ ‖z‖ → exp z ≠ -1 → c0 ≤ ‖localCoordAtOne (exp z)‖)
    (hK : -Real.log c0 - 10 ≤ P.constants.terminalDepth) : ∀ z : ℂ, |z.im| ≤ π → 1 ≤ ‖z‖ → -P.thickRadius ≤ logNorm (localCoordAtOne (exp z)) := by
  intro z hz h1
  have ha := le_thickRadius_of_standardHypotheses P hs
  by_cases he : exp z = -1
  · rw [he]; simp [localCoordAtOne, logNorm]; linarith
  have h2 := hfar z hz (by linarith) he
  have h3 : Real.log c0 ≤ logNorm (localCoordAtOne (exp z)) := Real.log_le_log hc0 h2
  simp only [LengthIndependentData.thickRadius]; linarith

end MonopoleEquations.UniformChartAssembly

namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.UniformChartAssembly

theorem coordinateConditionEventually_of_chartConditions [Fact EventuallyStandard] [Fact CuspConditionHolds] [Fact CompactConditionHolds] [Fact ThickTwoThirdsConditionEventually] [Fact ThickOneThirdConditionEventually]
    [Fact NeckSecondOrderConditionHolds] [Fact NeckFirstOrderConditionHolds] [Fact HasUniformChartSpec] [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] [Fact SmoothDiffeoFamilyClosure] :
    CoordinateConditionEventually := by
  obtain ⟨c0, hc0, hfar⟩ := (Fact.out : TwoArtanhHalfProperties).exists_pos_le_norm_localCoordAtOne_exp
  have h := (((Fact.out : EventuallyStandard).and (Fact.out : ThickTwoThirdsConditionEventually)).and (Fact.out : ThickOneThirdConditionEventually)).and
    (eventuallyInChoiceOrder_le_terminalDepth (-Real.log c0 - 10))
  refine h.mono fun P hP => ?_
  obtain ⟨⟨⟨hs, h23⟩, h13⟩, hK⟩ := hP
  exact hasUniformTimeCharts_of_charts P hs ((Fact.out : CuspConditionHolds) P hs) ((Fact.out : CompactConditionHolds) P hs) h23 h13
    ((Fact.out : NeckSecondOrderConditionHolds) P hs) ((Fact.out : NeckFirstOrderConditionHolds) P hs) (neg_thickRadius_le_logNorm_of_one_le_norm P hs c0 hc0 hfar hK)

instance instFactCoordinateConditionEventually
    [Fact EventuallyStandard] [Fact CuspConditionHolds] [Fact CompactConditionHolds] [Fact ThickTwoThirdsConditionEventually] [Fact ThickOneThirdConditionEventually]
    [Fact NeckSecondOrderConditionHolds] [Fact NeckFirstOrderConditionHolds] [Fact HasUniformChartSpec] [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] [Fact SmoothDiffeoFamilyClosure] :
    Fact CoordinateConditionEventually := ⟨coordinateConditionEventually_of_chartConditions⟩

theorem energyConditionEventually_of_endConditions [Fact EventuallyStandard] [Fact CuspConditionHolds] [Fact EndLocalizedEventually] [Fact EndThickConditionOfLocalized] [Fact EndNeckConditionHolds]
    [Fact HasUniformChartSpec] [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] [Fact SmoothDiffeoFamilyClosure] : EnergyConditionEventually := by
  refine ((Fact.out : EventuallyStandard).and (Fact.out : EndLocalizedEventually)).mono fun P hP => ?_
  exact hasEndCharts_of_charts P hP.1 ((Fact.out : CuspConditionHolds) P hP.1) ((Fact.out : EndThickConditionOfLocalized) P hP.1 hP.2)
    ((Fact.out : EndNeckConditionHolds) P hP.1)

instance instFactEnergyConditionEventually
    [Fact EventuallyStandard] [Fact CuspConditionHolds] [Fact EndLocalizedEventually] [Fact EndThickConditionOfLocalized] [Fact EndNeckConditionHolds]
    [Fact HasUniformChartSpec] [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] [Fact SmoothDiffeoFamilyClosure] : Fact EnergyConditionEventually := ⟨energyConditionEventually_of_endConditions⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
