import MonopoleEquations.ControlledCharts.CornerOverlapCorrectionBound
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.CornerOverlapCorrection

theorem overlapCorrectionBoundDeepNeighbor_holds [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact FaceSymmetryProperties] [Fact CornerChartProperties]
    [Fact CornerErrorTermExpansion] [Fact PotentialsSmooth] [Fact TubeDepthProperties] [Fact DepthFunctionProperties] : OverlapCorrectionBoundDeepNeighbor := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_derivs_smoothStep
  have good : ∀ᶠ c : ConstantChoice in constantChoiceFilter, ∀ (D : TubeFace) (j : Fin 3), ∃ (Rc : ComplexTwoSpace → ℝ) (δ C : ℝ), Rc 0 = 0 ∧ 0 ≤ C ∧
      ThirdOrderDerivBoundedOnBall (fun y => Rc (realFourSpaceToComplexPair y) - Rc (realFourSpaceToComplexPair (projSecondComplexCoord y))) δ C ∧ ThirdOrderDerivBoundedOnBall (fun y => Rc (realFourSpaceToComplexPair y) - Rc (realFourSpaceToComplexPair (projFirstComplexCoord y))) δ C ∧
      ThirdOrderDerivBoundedOnBall (fun y => Rc (realFourSpaceToComplexPair y) - Rc (realFourSpaceToComplexPair (projFirstComplexCoord y)) - Rc (realFourSpaceToComplexPair (projSecondComplexCoord y))) δ C ∧
      (∀ z : ComplexTwoSpace, ‖z‖ < δ → CornerDensityDecompositionAt c.parameters D j Rc z) ∧ Real.exp (-c.depthBound / 2) < δ / 2 ∧
      3072 * (4 * (2 * K + 1) * C + 16 * (2 * K + 1) ^ 2 * C) ≤ c.terminalDepth := by
    rw [Filter.eventually_all]; intro D
    rw [Filter.eventually_all]; intro j
    rw [eventually_constantChoiceFilter_iff]
    filter_upwards [(Fact.out : CornerErrorTermExpansion)] with k hk
    obtain ⟨Rc, κ, hs, h0, hev⟩ := hk D j
    have hev' : ∀ᶠ z in 𝓝 (0 : ComplexTwoSpace), CornerDensityDecompositionAt k D j Rc z := hev.mono (fun z hz a1 a2 => (hz a1 a2).2)
    obtain ⟨δ, C, hδ, hC, b1, b2, b3, hId⟩ := exists_thirdOrderDerivBoundedOnBall_of_isSmoothNear hs hev'
    refine Eventually.of_forall fun s1 => Eventually.of_forall fun A => Eventually.of_forall fun r => ?_
    filter_upwards [eventually_gt_atTop (-2 * Real.log (δ / 2))] with S2 hS2
    refine Eventually.of_forall fun r1 => ?_
    filter_upwards [eventually_ge_atTop (3072 * (4 * (2 * K + 1) * C + 16 * (2 * K + 1) ^ 2 * C))] with s3 hs3
    refine ⟨Rc, δ, C, h0, hC, b1, b2, b3, hId, ?_, hs3⟩
    have : Real.exp (-S2 / 2) < Real.exp (Real.log (δ / 2)) := Real.exp_lt_exp.mpr (by linarith)
    rwa [Real.exp_log (by linarith)] at this
  have basic : ∀ᶠ c : ConstantChoice in constantChoiceFilter, 0 ≤ c.initialDepth ∧ 2 * c.lengthOffset + 3 ≤ c.terminalDepth := by
    rw [eventually_constantChoiceFilter_iff]
    refine Eventually.of_forall fun k => ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s1 h
    refine Eventually.of_forall fun A => Eventually.of_forall fun r => Eventually.of_forall fun S2 =>
      Eventually.of_forall fun r1 => ?_
    filter_upwards [eventually_ge_atTop (2 * A + 3)] with s3 h3
    exact ⟨h, h3⟩
  filter_upwards [good, basic, cornerChartProperties_iff_eventually.mp Fact.out, tubeDepthProperties_iff_eventually.mp Fact.out, depthFunctionProperties_iff_eventually.mp Fact.out,
    (Fact.out : PotentialsSmooth)] with c hg hb hCo hL hD hP
  intro D j u hu h1 h2 v
  obtain ⟨Rc, δ, C, h0, hC, b1, b2, b3, hId, hS2, hs3⟩ := hg D j
  exact overlapCorrection_bound_of_terminalDepth_le_depth c hCo hL hD (fun u hu => (hP.1 u hu).1) hb.1 D j h0 hC hK hK0 b1 b2 b3 hId hS2 hb.2 hs3 u hu h1 h2 v

instance instFactOverlapCorrectionBound
    [Fact OrthogonalComplexStructureFacts] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact FaceSymmetryProperties] [Fact CornerChartProperties]
    [Fact CornerErrorTermExpansion] [Fact PotentialsSmooth] [Fact TubeDepthProperties] [Fact DepthFunctionProperties] : Fact OverlapCorrectionBoundDeepNeighbor := ⟨overlapCorrectionBoundDeepNeighbor_holds⟩

end MonopoleEquations.BubbleGluing
