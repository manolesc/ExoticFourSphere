import MonopoleEquations.CuspNeckDensities.CuspDepthCompactSublevel
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.BubbleGluing MonopoleEquations.CuspDepth

theorem cuspDepthPropertiesHold_holds [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] : CuspDepthPropertiesHold := by
  intro P hP
  have hA : TwoArtanhHalfProperties := Fact.out
  have hl : 30 ≤ P.baseModulus := by linarith [hP.hundred_mul_terminalDepth_add_lengthOffset_le, hP.initialDepth_add_two_le_terminalDepth, hP.twenty_le_initialDepth, hP.one_le_lengthOffset]
  have hs : 20 ≤ P.constants.initialDepth := hP.twenty_le_initialDepth
  have hPu : LengthIndependentData.PunctureCoordSpec P.baseModulus := (Fact.out : PunctureEstimatesHold) P.baseModulus (by linarith)
  exact ⟨contDiffOn_cuspDepth hA hPu hl hs, cuspDepth_add_latticePoint hA hl, cuspDepth_eq_triangularEndDepthSum_of_norm_sub_lt hA hPu hl hs, cuspDepth_nonneg hA hl hs,
    latticeReduce_bounds_of_cuspDepth_ne_zero hA hPu hl hs, cuspDepth_le_and_eq_of_norm_latticeReduce_lt hA hPu hl hs, isCompact_setOf_cuspDepth_le hA hPu hl hs⟩

instance instFactCuspDepthPropertiesHold [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] : Fact CuspDepthPropertiesHold := ⟨cuspDepthPropertiesHold_holds⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
