import MonopoleEquations.NeckMetricEstimates.UniformDerivBoundsClosure
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ChartRescaling
open MonopoleEquations.BubbleGluing IsSmoothNearCalculus UniformDerivBoundsComposition

abbrev AdmissibleScaledChart (κ A CB : ℝ) : Type := {I : ScaledChart // IsAdmissibleAtSomeScale κ A CB I}

def heightRatio (I : ScaledChart) (ζ : RealFourSpace) : ℝ := BubblingData.height (liftedUnscaledChart I ζ) / I.centerHeight
def shiftedDepthRatio (I : ScaledChart) (ζ : RealFourSpace) : ℝ := (I.bubblingData.constants.lengthOffset + I.bubblingData.baseDepth (liftedUnscaledChart I ζ)) / (I.bubblingData.constants.lengthOffset + I.centreBaseDepth)
def heightDepthRatios (I : ScaledChart) (ζ : RealFourSpace) : ℝ × ℝ := (heightRatio I ζ, shiftedDepthRatio I ζ)
def logShiftedDepthDiff (I : ScaledChart) (ξ : ℂ) : ℝ :=
  Real.log (I.bubblingData.constants.lengthOffset + I.bubblingData.baseData.depth (I.complexChart ξ)) - Real.log (I.bubblingData.constants.lengthOffset + I.bubblingData.baseData.depth (realFourSpaceToComplexPair I.center).2)
def admissibleRatioSet (I : ScaledChart) : Set (ℝ × ℝ) := {t : ℝ × ℝ | |t.1 - 1| ≤ 1 / 2 ∧ |t.2 - 1| ≤ 1 / 2 ∧
  I.bubblingData.IsAdmissibleHeightDepth I.exponent (I.centerHeight * t.1) ((I.bubblingData.constants.lengthOffset + I.centreBaseDepth) * t.2 - I.bubblingData.constants.lengthOffset)}

variable {κ A CB ρ₀ : ℝ}

theorem hasUniformDerivBounds_heightRatio (hCB : 1 ≤ CB) (hρ : ρ₀ ≤ 1 / 1000) :
    HasUniformDerivBounds 14 (fun _ : AdmissibleScaledChart κ A CB => ball (0 : RealFourSpace) ρ₀) 1 (fun I => heightRatio I.1) := by
  have ha := HasUniformDerivBounds.affine 14 (fun _ : AdmissibleScaledChart κ A CB => ball (0 : RealFourSpace) ρ₀) 1 (fun _ => (1 : ℝ))
    (fun _ => -(Complex.reCLM ∘L firstComplexCoord)) ⟨‖Complex.reCLM ∘L firstComplexCoord‖ + 1, fun I => ⟨?_, fun x hx => ?_⟩⟩
    (fun _ => zero_le_one)
  rotate_left
  · simp
  · simp only [Pi.one_apply, mul_one]
    have h1 := (Complex.reCLM ∘L firstComplexCoord).le_opNorm x
    have h2 : ‖x‖ ≤ 1 := by have := mem_ball_zero_iff.1 hx; linarith
    have h3 : ‖Complex.reCLM ∘L firstComplexCoord‖ * ‖x‖ ≤ ‖Complex.reCLM ∘L firstComplexCoord‖ :=
      mul_le_of_le_one_right (norm_nonneg _) h2
    have h4 := norm_add_le (1 : ℝ) ((-(Complex.reCLM ∘L firstComplexCoord)) x)
    have h5 : ‖(-(Complex.reCLM ∘L firstComplexCoord)) x‖ = ‖(Complex.reCLM ∘L firstComplexCoord) x‖ := by
      rw [neg_apply, norm_neg]
    rw [norm_one] at h4
    linarith
  have hph : HasUniformDerivBounds 14 (fun _ : AdmissibleScaledChart κ A CB => ball (0 : RealFourSpace) ρ₀) 1
      (fun I x => I.1.phaseMap ((I.1.initialParameter, 0) + ((0 : RealFourSpace →L[ℝ] ℝ).prod secondComplexCoord) x)) := by
    refine hasUniformDerivBounds_comp_affine (k := 13) (fun I : AdmissibleScaledChart κ A CB => I.1.parameterWindow ×ˢ ball (0 : ℂ) 1) (fun I : AdmissibleScaledChart κ A CB => I.1.phaseMap)
      (fun I => ((I.1.initialParameter, 0) : ℝ × ℂ)) _ ?_ ?_
    · refine ⟨fun I x hx => ((baseConditions_of_isAdmissibleAtSomeScale I.2 hCB).isAdaptedChart.jetBound.2.1 x hx).1, CB, by linarith, fun I x hx j hj => ?_⟩
      simpa using ((baseConditions_of_isAdmissibleAtSomeScale I.2 hCB).isAdaptedChart.jetBound.2.1 x hx).2 j (by omega)
    · intro I x hx
      refine ⟨by simpa using (baseConditions_of_isAdmissibleAtSomeScale I.2 hCB).initialParameter_mem, ?_⟩
      simp only [Prod.snd_add, ContinuousLinearMap.prod_apply, zero_add, mem_ball_zero_iff, secondComplexCoord_apply]
      have := mem_ball_zero_iff.1 hx
      linarith [norm_realFourSpaceToComplexPair_snd_le x]
  have h0 : ∀ I : AdmissibleScaledChart κ A CB, ‖I.1.phaseMap (I.1.initialParameter, 0)‖ ≤ CB := fun I => by
    simpa using ((baseConditions_of_isAdmissibleAtSomeScale I.2 hCB).isAdaptedChart.jetBound.2.1 (I.1.initialParameter, 0) ⟨(baseConditions_of_isAdmissibleAtSomeScale I.2 hCB).initialParameter_mem, mem_ball_self one_pos⟩).2 0 (by norm_num)
  have hd := (HasUniformDerivBounds.sub hph (hasUniformDerivBounds_const (k := 14) (S := fun _ : AdmissibleScaledChart κ A CB => ball (0 : RealFourSpace) ρ₀)
    (fun I => I.1.phaseMap (I.1.initialParameter, 0)) h0)).continuousLinearMap_comp Complex.reCLM
  have hs := hasUniformDerivBounds_const_mul (fun I : AdmissibleScaledChart κ A CB => 1 / I.1.centerHeight) (C := 1) (fun I => by
    have := (baseConditions_of_isAdmissibleAtSomeScale I.2 hCB).chartConstant_le_centerHeight
    rw [abs_of_pos (by apply div_pos one_pos; linarith), div_le_one (by linarith)]; linarith) hd
  refine hasUniformDerivBounds_congr (HasUniformDerivBounds.add ha hs) fun I ζ => ?_
  have := (baseConditions_of_isAdmissibleAtSomeScale I.2 hCB).chartConstant_le_centerHeight
  have ha0 : I.1.centerHeight ≠ 0 := by linarith
  simp only [heightRatio, height_liftedUnscaledChart, neg_apply, ContinuousLinearMap.comp_apply, firstComplexCoord_apply, Complex.reCLM_apply,
    ContinuousLinearMap.prod_apply, zero_apply, secondComplexCoord_apply]
  simp only [Prod.mk_add_mk, add_zero, zero_add]
  field_simp
  ring

theorem hasUniformDerivBounds_logShiftedDepthDiff (hCB : 1 ≤ CB) (hρ : ρ₀ ≤ 1 / 1000) :
    HasUniformDerivBounds 14 (fun _ : AdmissibleScaledChart κ A CB => ball (0 : RealFourSpace) ρ₀) 1 (fun I ζ => logShiftedDepthDiff I.1 (secondComplexCoord ζ)) := by
  have := hasUniformDerivBounds_comp_affine (k := 13) (S := fun _ : AdmissibleScaledChart κ A CB => ball (0 : RealFourSpace) ρ₀) (fun _ : AdmissibleScaledChart κ A CB => ball (0 : ℂ) 1)
    (fun I : AdmissibleScaledChart κ A CB => logShiftedDepthDiff I.1) (fun _ => (0 : ℂ)) secondComplexCoord ?_ ?_
  · simpa using this
  · refine ⟨fun I x hx => ((baseConditions_of_isAdmissibleAtSomeScale I.2 hCB).isAdaptedChart.logDepth_jetBound.1 x hx).1, CB, by linarith, fun I x hx j hj => ?_⟩
    simp only [Pi.one_apply, mul_one]
    exact ((baseConditions_of_isAdmissibleAtSomeScale I.2 hCB).isAdaptedChart.logDepth_jetBound.1 x hx).2 j (by omega)
  · intro I x hx
    simp only [zero_add, mem_ball_zero_iff, secondComplexCoord_apply]
    have := mem_ball_zero_iff.1 hx
    linarith [norm_realFourSpaceToComplexPair_snd_le x]

theorem shiftedDepthRatio_eq_exp_logShiftedDepthDiff (hCB : 1 ≤ CB) (hρ : ρ₀ ≤ 1 / 1000) (hρL : smoothStepDiffQuotientBound * ρ₀ ≤ 1 / 1000) (I : AdmissibleScaledChart κ A CB) :
    ∀ ζ ∈ ball (0 : RealFourSpace) ρ₀, shiftedDepthRatio I.1 ζ = Real.exp (logShiftedDepthDiff I.1 (secondComplexCoord ζ)) := by
  intro ζ hζ
  have hB := baseConditions_of_isAdmissibleAtSomeScale I.2 hCB
  have hP := smallBallPointConditions_of_mem_ball hB hρ hρL hζ
  obtain ⟨hbe0, -, -⟩ := hB.baseDepth_nonneg_le_smooth _ hP.chartMap_mem_cuspComplement
  have hA1 := hB.one_le_lengthOffset
  have hb0 := hB.centreBaseDepth_nonneg_le.1
  have hb0' : I.1.centreBaseDepth = I.1.bubblingData.baseData.depth (realFourSpaceToComplexPair I.1.center).2 := rfl
  rw [secondComplexCoord_apply, shiftedDepthRatio, logShiftedDepthDiff, Real.exp_sub, Real.exp_log (by linarith), ← hb0', Real.exp_log (by linarith)]
  simp only [BubblingData.baseDepth, realFourSpaceToComplexPair_liftedUnscaledChart_snd]

theorem hasUniformDerivBounds_shiftedDepthRatio (hCB : 1 ≤ CB) (hρ : ρ₀ ≤ 1 / 1000) (hρL : smoothStepDiffQuotientBound * ρ₀ ≤ 1 / 1000) :
    HasUniformDerivBounds 14 (fun _ : AdmissibleScaledChart κ A CB => ball (0 : RealFourSpace) ρ₀) 1 (fun I => shiftedDepthRatio I.1) :=
  hasUniformDerivBounds_congr_ball (hasUniformDerivBounds_exp (hasUniformDerivBounds_logShiftedDepthDiff hCB hρ)) fun I ζ hζ => shiftedDepthRatio_eq_exp_logShiftedDepthDiff hCB hρ hρL I ζ hζ

theorem hasUniformDerivBounds_heightDepthRatios (hCB : 1 ≤ CB) (hρ : ρ₀ ≤ 1 / 1000) (hρL : smoothStepDiffQuotientBound * ρ₀ ≤ 1 / 1000) :
    HasUniformDerivBounds 14 (fun _ : AdmissibleScaledChart κ A CB => ball (0 : RealFourSpace) ρ₀) 1 (fun I => heightDepthRatios I.1) :=
  HasUniformDerivBounds.prodMk (hasUniformDerivBounds_heightRatio hCB hρ) (hasUniformDerivBounds_shiftedDepthRatio hCB hρ hρL)

theorem mapsTo_heightDepthRatios_admissibleRatioSet (hCB : 1 ≤ CB) (hρ : ρ₀ ≤ 1 / 1000) (hρL : smoothStepDiffQuotientBound * ρ₀ ≤ 1 / 1000) (I : AdmissibleScaledChart κ A CB) :
    MapsTo (heightDepthRatios I.1) (ball (0 : RealFourSpace) ρ₀) (admissibleRatioSet I.1) := by
  intro ζ hζ
  have hB := baseConditions_of_isAdmissibleAtSomeScale I.2 hCB
  have hP := smallBallPointConditions_of_mem_ball hB hρ hρL hζ
  have ha0 : I.1.centerHeight ≠ 0 := by linarith [hB.chartConstant_le_centerHeight, hB.one_le_chartConstant]
  have hA0 : I.1.bubblingData.constants.lengthOffset + I.1.centreBaseDepth ≠ 0 := by linarith [hB.one_le_lengthOffset, hB.centreBaseDepth_nonneg_le.1]
  refine ⟨hP.abs_height_div_sub_one_le, hP.abs_offsetDepth_div_sub_one_le, ?_⟩
  simp only [heightDepthRatios, heightRatio, shiftedDepthRatio]
  rw [mul_div_cancel₀ _ ha0, mul_div_cancel₀ _ hA0, add_sub_cancel_left]
  exact hP.isInRange_height_baseDepth

end MonopoleEquations.ChartRescaling
