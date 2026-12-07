import MonopoleEquations.NeckMetricEstimates.RescaledWidthRatioDerivBounds
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ChartRescaling
open MonopoleEquations.BubbleGluing IsSmoothNearCalculus UniformDerivBoundsComposition

variable {κ A CB ρ₀ : ℝ}

theorem norm_log_le_five {y : ℝ} (h1 : 1 / 5 ≤ y) (h2 : y ≤ 1) : ‖Real.log y‖ ≤ 5 := by
  have hy : 0 < y := by linarith
  have a := Real.log_nonpos hy.le h2
  have b := Real.log_le_sub_one_of_pos (inv_pos.2 hy)
  rw [Real.log_inv] at b
  have c : y⁻¹ ≤ 5 := by rw [inv_le_comm₀ hy (by norm_num)]; linarith
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith

section
variable (hPB : ProfileJetBounds) (hCB : 1 ≤ CB) (hρ : ρ₀ ≤ 1 / 1000) (hρL : smoothStepDiffQuotientBound * ρ₀ ≤ 1 / 1000) (hρ0 : 0 < ρ₀)
include hPB hCB hρ hρL hρ0

theorem oneSubDepthSubHeightDivWidth_zero_bounds_and_eq (I : AdmissibleScaledChart κ A CB) : 1 / 5 ≤ oneSubDepthSubHeightDivWidth I.1 0 ∧ oneSubDepthSubHeightDivWidth I.1 0 ≤ 1 ∧
    oneSubDepthSubHeightDivWidth I.1 0 = I.1.bubblingData.oppositeHeight I.1.exponent I.1.center / I.1.bubblingData.widthAt I.1.exponent I.1.center := by
  have hB := baseConditions_of_isAdmissibleAtSomeScale I.2 hCB
  have hP := smallBallPointConditions_of_mem_ball hB hρ hρL (mem_ball_self hρ0)
  have hz := liftedUnscaledChart_zero I.1 hB.chartMap_zero
  have e := oneSubDepthSubHeightDivWidth_eq hB 0
  have hM := widthAt_pos hB I.1.center
  have r := hP.isInRange_height_baseDepth
  have h' := hP.max_div_five_le
  rw [hz] at e r h'
  refine ⟨?_, ?_, e⟩ <;> rw [e]
  · rw [le_div_iff₀ hM]; linarith
  · rw [div_le_one hM]; simp only [BubblingData.oppositeHeight]; linarith [r.1, r.2.1]

theorem hasUniformDerivBounds_logScales_sub (a : Fin 4) : HasUniformDerivBounds 14 (fun _ : AdmissibleScaledChart κ A CB => ball (0 : RealFourSpace) ρ₀) 1
    (fun I ζ => I.1.bubblingData.logScales I.1.exponent a (liftedUnscaledChart I.1 ζ) - I.1.bubblingData.logScales I.1.exponent a I.1.center) := by
  fin_cases a
  · refine hasUniformDerivBounds_congr_ball (hasUniformDerivBounds_log (c := 1 / 2) (by norm_num) (hasUniformDerivBounds_heightRatio hCB hρ) fun I ζ hζ => ?_) fun I ζ hζ => ?_
    · have := (abs_le.1 (smallBallPointConditions_of_mem_ball (baseConditions_of_isAdmissibleAtSomeScale I.2 hCB) hρ hρL hζ).abs_height_div_sub_one_le).1
      simp only [heightRatio]; linarith
    · have hB := baseConditions_of_isAdmissibleAtSomeScale I.2 hCB
      have r := (smallBallPointConditions_of_mem_ball hB hρ hρL hζ).isInRange_height_baseDepth
      simp only [BubblingData.logScales, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, heightRatio]
      rw [Real.log_div (by linarith [r.1]) (centerHeight_pos hB).ne']
      rfl
  · refine hasUniformDerivBounds_congr (hasUniformDerivBounds_logShiftedDepthDiff hCB hρ) fun I ζ => ?_
    simp only [BubblingData.logScales, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, logShiftedDepthDiff,
      BubblingData.baseDepth, realFourSpaceToComplexPair_liftedUnscaledChart_snd, secondComplexCoord_apply]
  · refine hasUniformDerivBounds_congr_ball (HasUniformDerivBounds.sub (HasUniformDerivBounds.add (hasUniformDerivBounds_log (c := 1 / 5) (by norm_num) (hasUniformDerivBounds_oneSubDepthSubHeightDivWidth hPB hCB hρ hρL)
      fun I ζ hζ => ?_) (hasUniformDerivBounds_logWidthRatio hPB hCB hρ hρL))
      (hasUniformDerivBounds_const (fun I : AdmissibleScaledChart κ A CB => Real.log (oneSubDepthSubHeightDivWidth I.1 0)) (C := 5) fun I => ?_)) fun I ζ hζ => ?_
    · have hB := baseConditions_of_isAdmissibleAtSomeScale I.2 hCB
      have hP := smallBallPointConditions_of_mem_ball hB hρ hρL hζ
      rw [oneSubDepthSubHeightDivWidth_eq hB, le_div_iff₀ (widthAt_pos hB _)]; linarith [hP.max_div_five_le]
    · obtain ⟨h1, h2, -⟩ := oneSubDepthSubHeightDivWidth_zero_bounds_and_eq hPB hCB hρ hρL hρ0 I
      exact norm_log_le_five h1 h2
    · have hB := baseConditions_of_isAdmissibleAtSomeScale I.2 hCB
      have hP := smallBallPointConditions_of_mem_ball hB hρ hρL hζ
      obtain ⟨h1, -, e0⟩ := oneSubDepthSubHeightDivWidth_zero_bounds_and_eq hPB hCB hρ hρL hρ0 I
      have hM := widthAt_pos hB (liftedUnscaledChart I.1 ζ)
      have hM0 := widthAt_pos hB I.1.center
      have hpos : 0 < I.1.bubblingData.oppositeHeight I.1.exponent (liftedUnscaledChart I.1 ζ) := by linarith [hP.max_div_five_le]
      have hpos0 : 0 < I.1.bubblingData.oppositeHeight I.1.exponent I.1.center := by
        rw [e0, le_div_iff₀ hM0] at h1; linarith
      show Real.log (I.1.bubblingData.oppositeHeight I.1.exponent (liftedUnscaledChart I.1 ζ)) - Real.log (I.1.bubblingData.oppositeHeight I.1.exponent I.1.center) = _
      rw [oneSubDepthSubHeightDivWidth_eq hB, e0, logWidthRatio_eq hB, Real.log_div hpos.ne' hM.ne', Real.log_div hpos0.ne' hM0.ne']
      ring
  · refine hasUniformDerivBounds_congr (hasUniformDerivBounds_logWidthRatio hPB hCB hρ hρL) fun I ζ => ?_
    rw [logWidthRatio_eq (baseConditions_of_isAdmissibleAtSomeScale I.2 hCB)]
    rfl

theorem hasUniformDerivBounds_interpolationWeight : HasUniformDerivBounds 14 (fun _ : AdmissibleScaledChart κ A CB => ball (0 : RealFourSpace) ρ₀) 1
    (fun I ζ => I.1.bubblingData.interpolationWeight I.1.exponent (liftedUnscaledChart I.1 ζ)) := by
  have hk : ∀ I : AdmissibleScaledChart κ A CB, |I.1.bubblingData.kappa⁻¹| ≤ κ⁻¹ := fun I => by
    have hB := baseConditions_of_isAdmissibleAtSomeScale I.2 hCB
    have := hB.kappa_pos
    rw [hB.kappa_eq] at this ⊢
    rw [abs_of_pos (inv_pos.2 this)]
  have c1 := hasUniformDerivBounds_const (k := 14) (S := fun _ : AdmissibleScaledChart κ A CB => ball (0 : RealFourSpace) ρ₀) (fun _ => (1 : ℝ)) (C := 1)
    (fun _ => by norm_num)
  have s1 := hasUniformDerivBounds_smoothStep (HasUniformDerivBounds.sub (hasUniformDerivBounds_const_mul (fun I : AdmissibleScaledChart κ A CB => I.1.bubblingData.kappa⁻¹) hk (hasUniformDerivBounds_heightDivWidth hPB hCB hρ hρL)) c1)
  have s2 := hasUniformDerivBounds_smoothStep (HasUniformDerivBounds.sub (hasUniformDerivBounds_const_mul (fun I : AdmissibleScaledChart κ A CB => I.1.bubblingData.kappa⁻¹) hk (hasUniformDerivBounds_oneSubDepthSubHeightDivWidth hPB hCB hρ hρL)) c1)
  have hs : ∀ I : AdmissibleScaledChart κ A CB, |BubblingData.parameterSwitch I.1.exponent| ≤ 1 := fun I => by
    unfold BubblingData.parameterSwitch
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  refine hasUniformDerivBounds_congr (HasUniformDerivBounds.sub c1 (hasUniformDerivBounds_const_mul (fun I : AdmissibleScaledChart κ A CB => BubblingData.parameterSwitch I.1.exponent) hs
    (hasUniformDerivBounds_mul (hasUniformDerivBounds_mul (hasUniformDerivBounds_rescaledDepthCutoff_comp hPB hCB hρ hρL) s1) s2))) fun I ζ => ?_
  have hB := baseConditions_of_isAdmissibleAtSomeScale I.2 hCB
  rw [rescaledDepthCutoff_heightDepthRatios_eq hB, heightDivWidth_eq hB, oneSubDepthSubHeightDivWidth_eq hB]
  simp only [BubblingData.interpolationWeight, BubblingData.neckCutoff]
  ring_nf

theorem hasUniformDerivBounds_widthCutoff : HasUniformDerivBounds 14 (fun _ : AdmissibleScaledChart κ A CB => ball (0 : RealFourSpace) ρ₀) 1
    (fun I ζ => I.1.bubblingData.widthCutoff I.1.exponent (liftedUnscaledChart I.1 ζ)) := by
  have h5 := hasUniformDerivBounds_const_mul (fun _ : AdmissibleScaledChart κ A CB => (5 : ℝ)) (C := 5) (fun _ => by norm_num)
    (HasUniformDerivBounds.add (hasUniformDerivBounds_heightDivWidth hPB hCB hρ hρL) (hasUniformDerivBounds_const_mul (fun _ : AdmissibleScaledChart κ A CB => (1 / 2 : ℝ)) (C := 1) (fun _ => by norm_num)
      (hasUniformDerivBounds_depthDivWidth hPB hCB hρ hρL)))
  refine hasUniformDerivBounds_congr (hasUniformDerivBounds_smoothStep (HasUniformDerivBounds.sub h5 (hasUniformDerivBounds_const (fun _ => (2 : ℝ)) (C := 2) (fun _ => by norm_num))))
    fun I ζ => ?_
  have hB := baseConditions_of_isAdmissibleAtSomeScale I.2 hCB
  rw [heightDivWidth_eq hB, depthDivWidth_eq hB]
  simp only [BubblingData.widthCutoff, BubblingData.shiftedHeight]
  ring_nf

theorem hasUniformDerivBounds_potentialPerturbation_add_log : HasUniformDerivBounds 14 (fun _ : AdmissibleScaledChart κ A CB => ball (0 : RealFourSpace) ρ₀) 1
    (fun I ζ => I.1.bubblingData.potentialPerturbation I.1.exponent (BubblingData.height (liftedUnscaledChart I.1 ζ), I.1.bubblingData.baseDepth (liftedUnscaledChart I.1 ζ)) + 2 * Real.log I.1.centerHeight) := by
  refine hasUniformDerivBounds_congr (HasUniformDerivBounds.add (hasUniformDerivBounds_rescaledPotential_comp hPB hCB hρ hρL) (hasUniformDerivBounds_const (fun I : AdmissibleScaledChart κ A CB => 2 * Real.log I.1.bubblingData.constants.lengthOffset)
    (C := ‖2 * Real.log A‖) fun I => by rw [(baseConditions_of_isAdmissibleAtSomeScale I.2 hCB).lengthOffset_eq])) fun I ζ => ?_
  rw [rescaledPotential_heightDepthRatios_eq (baseConditions_of_isAdmissibleAtSomeScale I.2 hCB)]
  ring

end

end MonopoleEquations.ChartRescaling
