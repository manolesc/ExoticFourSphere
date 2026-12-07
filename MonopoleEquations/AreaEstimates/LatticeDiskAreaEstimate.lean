import MonopoleEquations.AreaEstimates.InitialDensityLogNormBound
open scoped ContDiff Topology Real ComplexConjugate ENNReal
open Set Metric Filter MeasureTheory Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.BubbleGluing MonopoleEquations.EndCoordinateAreaEstimates

theorem initialAreaBoundDeepCusp_of_standardHypotheses [Fact PunctureEstimatesHold] (P : LengthIndependentData) (hP : P.StandardHypotheses) : P.InitialAreaBoundDeepCusp := by
  have hpun : PunctureEstimatesHold := Fact.out
  have hA : (1 : ℝ) ≤ P.constants.lengthOffset := hP.isAdmissible.one_le_lengthOffset
  have hs1 : (20 : ℝ) ≤ P.constants.initialDepth := hP.isAdmissible.twenty_le_initialDepth
  have hs3 : P.constants.initialDepth + 2 ≤ P.constants.terminalDepth := hP.isAdmissible.initialDepth_add_two_le_terminalDepth
  have hl0 : 100 * (P.constants.terminalDepth + P.constants.lengthOffset) ≤ P.baseModulus := hP.isAdmissible.hundred_mul_terminalDepth_add_lengthOffset_le
  intro b
  unfold LengthIndependentData.UniformInitialAreaBound
  set R := (P.constants.initialDepth + 3 + |b|) / 2 with hR
  set K := areaConstant R P.constants.terminalDepth + 4 * profileConstant with hK
  refine ⟨Real.exp K * (volume (closedBall (0 : ℂ) (Real.exp R))).toReal, ?_⟩
  intro t l ht hl
  dsimp only
  have hl10 : 10 < l := by linarith
  set S := fundamentalRectangle l ∩ offPunctures l ∩ {W : ℂ | ‖W‖ < 1 ∧ (W = 0 ∨ 2 * l - (P.constants.terminalDepth + 1) ≤ -logNorm (localCoordAtOne (exp W))) ∧
    cuspDepth P.constants l W ≤ b ∧ t * (P.constants.lengthOffset + cuspDepth P.constants l W) ≤ 1 / 2} with hS
  set S' := {W : ℂ | ‖W‖ < 1 ∧ W ≠ -puncturePos l ∧ ‖twistCoordOfLog l W‖ ≤ Real.exp R} with hS'
  have pa := hpun l hl10
  have hSS : S ⊆ S' := fun W hW => by
    obtain ⟨h1, h2, h3, -⟩ := initialDensity_le_areaConstant_add_logNorm_deriv P hP hpun b t l ht hl W hW
    refine ⟨h1, h2, ?_⟩
    by_cases hv : twistCoordOfLog l W = 0
    · rw [hv, norm_zero]; positivity
    · exact (norm_le_exp_and_exp_neg_le_norm hv h3).1
  have hpt : ∀ W ∈ S, ENNReal.ofReal (Real.exp (initialDensity P.constants l t W)) ≤
      ENNReal.ofReal (Real.exp K) * ENNReal.ofReal |(fderiv ℝ (twistCoordOfLog l) W).det| := by
    intro W hW
    obtain ⟨-, -, -, hder, han, hUA⟩ := initialDensity_le_areaConstant_add_logNorm_deriv P hP hpun b t l ht hl W hW
    have hd := han.differentiableAt.hasDerivAt
    rw [← ENNReal.ofReal_mul (Real.exp_pos K).le, det_fderiv_eq_norm_sq_of_hasDerivAt hd, abs_of_nonneg (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← exp_two_mul_logNorm hder, ← Real.exp_add]
    exact Real.exp_le_exp.mpr hUA
  have hmeasS' : MeasurableSet S' :=
    (measurableSet_lt measurable_norm measurable_const).inter
      ((measurableSet_singleton _).compl.inter
        (measurableSet_le (measurable_norm.comp (measurable_twistCoordOfLog l)) measurable_const))
  have hderiv : ∀ W ∈ S', HasFDerivWithinAt (twistCoordOfLog l) (fderiv ℝ (twistCoordOfLog l) W) S' W := fun W hW =>
    ((pa.analyticAt_twistCoordOfLog W (by linarith [hW.1]) hW.2.1).1.differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have hsub2 : S' ⊆ {W : ℂ | ‖W‖ < 2 ∧ W ≠ -puncturePos l} := fun W hW => ⟨by linarith [hW.1], hW.2.1⟩
  have hinj : InjOn (twistCoordOfLog l) S' := pa.twistCoordOfLog_injOn.mono hsub2
  have himg : twistCoordOfLog l '' S' ⊆ closedBall (0 : ℂ) (Real.exp R) := by
    rintro _ ⟨W, hW, rfl⟩
    rw [mem_closedBall, dist_zero_right]; exact hW.2.2
  calc ∫⁻ W in S, ENNReal.ofReal (Real.exp (initialDensity P.constants l t W))
      ≤ ∫⁻ W in S, ENNReal.ofReal (Real.exp K) * ENNReal.ofReal |(fderiv ℝ (twistCoordOfLog l) W).det| :=
        setLIntegral_mono ((measurable_ofReal_abs_det_fderiv _).const_mul _) hpt
    _ ≤ ∫⁻ W in S', ENNReal.ofReal (Real.exp K) * ENNReal.ofReal |(fderiv ℝ (twistCoordOfLog l) W).det| :=
        lintegral_mono_set hSS
    _ = ENNReal.ofReal (Real.exp K) * ∫⁻ W in S', ENNReal.ofReal |(fderiv ℝ (twistCoordOfLog l) W).det| :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Real.exp K) * volume (twistCoordOfLog l '' S') := by
        rw [lintegral_abs_det_fderiv_eq_addHaar_image volume hmeasS' hderiv hinj]
    _ ≤ ENNReal.ofReal (Real.exp K) * volume (closedBall (0 : ℂ) (Real.exp R)) := by gcongr
    _ = _ := by
      rw [ENNReal.ofReal_mul (Real.exp_pos K).le, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]

theorem latticeDiskAreaEstimate [Fact PunctureEstimatesHold] : LatticeDiskAreaEstimate := fun P hP => initialAreaBoundDeepCusp_of_standardHypotheses P hP

instance instFactLatticeDiskAreaEstimateOfPunctureEstimatesHold [Fact PunctureEstimatesHold] : Fact LatticeDiskAreaEstimate := ⟨latticeDiskAreaEstimate⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
