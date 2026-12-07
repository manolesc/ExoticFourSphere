import MonopoleEquations.NeckMetricEstimates.RescaledProfiles
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ChartRescaling
open MonopoleEquations.BubbleGluing IsSmoothNearCalculus UniformDerivBoundsComposition

variable {κ A CB ρ₀ : ℝ}

theorem hasUniformDerivBounds_rescaledProfiles (hPB : ProfileJetBounds) (hCB : 1 ≤ CB) :
    HasUniformDerivBounds 14 (fun I : AdmissibleScaledChart κ A CB => admissibleRatioSet I.1) 1 (fun I => rescaledPotential I.1) ∧
    HasUniformDerivBounds 14 (fun I : AdmissibleScaledChart κ A CB => admissibleRatioSet I.1) 1 (fun I => rescaledLogWidthRatio I.1) ∧
    HasUniformDerivBounds 14 (fun I : AdmissibleScaledChart κ A CB => admissibleRatioSet I.1) 1 (fun I => rescaledDepthCutoff I.1) := by
  obtain ⟨C, hC⟩ := hPB.2 κ 14
  have key : ∀ I : AdmissibleScaledChart κ A CB, JetBoundedOn 14 C (admissibleRatioSet I.1) (rescaledPotential I.1) ∧ JetBoundedOn 14 C (admissibleRatioSet I.1) (rescaledLogWidthRatio I.1) ∧
      JetBoundedOn 14 C (admissibleRatioSet I.1) (rescaledDepthCutoff I.1) := by
    intro I
    have hB := baseConditions_of_isAdmissibleAtSomeScale I.2 hCB
    exact hC I.1.bubblingData hB.bubblingData_numerical hB.kappa_eq I.1.exponent I.1.centerHeight I.1.centreBaseDepth (by linarith [hB.chartConstant_le_centerHeight, hB.one_le_chartConstant]) hB.centreBaseDepth_nonneg_le.1
  have conv : ∀ F : AdmissibleScaledChart κ A CB → ℝ × ℝ → ℝ, (∀ I, JetBoundedOn 14 C (admissibleRatioSet I.1) (F I)) →
      HasUniformDerivBounds 14 (fun I : AdmissibleScaledChart κ A CB => admissibleRatioSet I.1) 1 F := fun F h =>
    ⟨fun I x hx => (h I x hx).1, max C 0, le_max_right _ _, fun I x hx j hj => by
      simp only [Pi.one_apply, mul_one]; exact ((h I x hx).2 j hj).trans (le_max_left _ _)⟩
  exact ⟨conv _ fun I => (key I).1, conv _ fun I => (key I).2.1, conv _ fun I => (key I).2.2⟩

section
variable (hPB : ProfileJetBounds) (hCB : 1 ≤ CB) (hρ : ρ₀ ≤ 1 / 1000) (hρL : smoothStepDiffQuotientBound * ρ₀ ≤ 1 / 1000)
include hPB hCB hρ hρL

theorem hasUniformDerivBounds_rescaledPotential_comp : HasUniformDerivBounds 14 (fun _ : AdmissibleScaledChart κ A CB => ball (0 : RealFourSpace) ρ₀) 1 (fun I ζ => rescaledPotential I.1 (heightDepthRatios I.1 ζ)) :=
  hasUniformDerivBounds_comp (k := 13) (fun I : AdmissibleScaledChart κ A CB => admissibleRatioSet I.1) (fun I => rescaledPotential I.1) (fun I => heightDepthRatios I.1) (hasUniformDerivBounds_rescaledProfiles hPB hCB).1
    (fun I => mapsTo_heightDepthRatios_admissibleRatioSet hCB hρ hρL I) (hasUniformDerivBounds_heightDepthRatios hCB hρ hρL)

theorem hasUniformDerivBounds_logWidthRatio : HasUniformDerivBounds 14 (fun _ : AdmissibleScaledChart κ A CB => ball (0 : RealFourSpace) ρ₀) 1 (fun I => logWidthRatio I.1) :=
  hasUniformDerivBounds_comp (k := 13) (fun I : AdmissibleScaledChart κ A CB => admissibleRatioSet I.1) (fun I => rescaledLogWidthRatio I.1) (fun I => heightDepthRatios I.1) (hasUniformDerivBounds_rescaledProfiles hPB hCB).2.1
    (fun I => mapsTo_heightDepthRatios_admissibleRatioSet hCB hρ hρL I) (hasUniformDerivBounds_heightDepthRatios hCB hρ hρL)

theorem hasUniformDerivBounds_rescaledDepthCutoff_comp : HasUniformDerivBounds 14 (fun _ : AdmissibleScaledChart κ A CB => ball (0 : RealFourSpace) ρ₀) 1 (fun I ζ => rescaledDepthCutoff I.1 (heightDepthRatios I.1 ζ)) :=
  hasUniformDerivBounds_comp (k := 13) (fun I : AdmissibleScaledChart κ A CB => admissibleRatioSet I.1) (fun I => rescaledDepthCutoff I.1) (fun I => heightDepthRatios I.1) (hasUniformDerivBounds_rescaledProfiles hPB hCB).2.2
    (fun I => mapsTo_heightDepthRatios_admissibleRatioSet hCB hρ hρL I) (hasUniformDerivBounds_heightDepthRatios hCB hρ hρL)

theorem hasUniformDerivBounds_inverseWidthRatio : HasUniformDerivBounds 14 (fun _ : AdmissibleScaledChart κ A CB => ball (0 : RealFourSpace) ρ₀) 1 (fun I => inverseWidthRatio I.1) :=
  hasUniformDerivBounds_congr (hasUniformDerivBounds_exp (hasUniformDerivBounds_const_mul (fun _ => (-1 : ℝ)) (C := 1) (fun _ => by norm_num) (hasUniformDerivBounds_logWidthRatio hPB hCB hρ hρL)))
    fun I ζ => by simp [inverseWidthRatio]

theorem centerHeight_le_widthAt_and_offset_add_depth_le (I : AdmissibleScaledChart κ A CB) : I.1.centerHeight ≤ I.1.bubblingData.widthAt I.1.exponent I.1.center ∧
    I.1.bubblingData.constants.lengthOffset + I.1.centreBaseDepth ≤ I.1.bubblingData.widthAt I.1.exponent I.1.center := by
  have hB := baseConditions_of_isAdmissibleAtSomeScale I.2 hCB
  have h1 := hB.shiftedHeight_le_widthAt
  have h2 : I.1.bubblingData.shiftedHeight I.1.center = I.1.centerHeight + I.1.centreBaseDepth / 2 := rfl
  have h3 := fullWidth_le_widthOfDepth I.1.bubblingData I.1.exponent I.1.centreBaseDepth hB.lowerConstant_pos hB.one_lt_depth.le
  have h4 : I.1.bubblingData.fullWidth = 2 * I.1.bubblingData.gluing.depth + 2 * I.1.bubblingData.constants.lengthOffset := rfl
  have h5 := widthAt_pos hB I.1.center
  have h6 : I.1.bubblingData.widthAt I.1.exponent I.1.center = I.1.bubblingData.widthOfDepth I.1.exponent I.1.centreBaseDepth := rfl
  have := hB.centreBaseDepth_nonneg_le
  have := hB.one_le_lengthOffset
  constructor <;> linarith

theorem hasUniformDerivBounds_heightDivWidth : HasUniformDerivBounds 14 (fun _ : AdmissibleScaledChart κ A CB => ball (0 : RealFourSpace) ρ₀) 1 (fun I => heightDivWidth I.1) :=
  hasUniformDerivBounds_const_mul (fun I : AdmissibleScaledChart κ A CB => I.1.centerHeight / I.1.bubblingData.widthAt I.1.exponent I.1.center) (C := 1) (fun I => by
    have hB := baseConditions_of_isAdmissibleAtSomeScale I.2 hCB
    rw [abs_of_pos (div_pos (centerHeight_pos hB) (widthAt_pos hB _)), div_le_one (widthAt_pos hB _)]
    exact (centerHeight_le_widthAt_and_offset_add_depth_le hPB hCB hρ hρL I).1) (hasUniformDerivBounds_mul (hasUniformDerivBounds_heightRatio hCB hρ) (hasUniformDerivBounds_inverseWidthRatio hPB hCB hρ hρL))

theorem hasUniformDerivBounds_depthDivWidth : HasUniformDerivBounds 14 (fun _ : AdmissibleScaledChart κ A CB => ball (0 : RealFourSpace) ρ₀) 1 (fun I => depthDivWidth I.1) := by
  refine HasUniformDerivBounds.sub (hasUniformDerivBounds_const_mul (fun I : AdmissibleScaledChart κ A CB => (I.1.bubblingData.constants.lengthOffset + I.1.centreBaseDepth) / I.1.bubblingData.widthAt I.1.exponent I.1.center) (C := 1)
    (fun I => ?_) (hasUniformDerivBounds_mul (hasUniformDerivBounds_shiftedDepthRatio hCB hρ hρL) (hasUniformDerivBounds_inverseWidthRatio hPB hCB hρ hρL)))
    (hasUniformDerivBounds_const_mul (fun I : AdmissibleScaledChart κ A CB => I.1.bubblingData.constants.lengthOffset / I.1.bubblingData.widthAt I.1.exponent I.1.center) (C := 1) (fun I => ?_)
      (hasUniformDerivBounds_inverseWidthRatio hPB hCB hρ hρL))
  · have hB := baseConditions_of_isAdmissibleAtSomeScale I.2 hCB
    rw [abs_of_pos (div_pos (lengthOffset_add_centreBaseDepth_pos hB) (widthAt_pos hB _)), div_le_one (widthAt_pos hB _)]
    exact (centerHeight_le_widthAt_and_offset_add_depth_le hPB hCB hρ hρL I).2
  · have hB := baseConditions_of_isAdmissibleAtSomeScale I.2 hCB
    have := hB.centreBaseDepth_nonneg_le.1
    rw [abs_of_pos (div_pos (by linarith [hB.one_le_lengthOffset]) (widthAt_pos hB _)), div_le_one (widthAt_pos hB _)]
    linarith [(centerHeight_le_widthAt_and_offset_add_depth_le hPB hCB hρ hρL I).2]

theorem hasUniformDerivBounds_oneSubDepthSubHeightDivWidth : HasUniformDerivBounds 14 (fun _ : AdmissibleScaledChart κ A CB => ball (0 : RealFourSpace) ρ₀) 1 (fun I => oneSubDepthSubHeightDivWidth I.1) :=
  HasUniformDerivBounds.sub (HasUniformDerivBounds.sub (hasUniformDerivBounds_const (fun _ => (1 : ℝ)) (C := 1) (fun _ => by norm_num)) (hasUniformDerivBounds_depthDivWidth hPB hCB hρ hρL))
    (hasUniformDerivBounds_heightDivWidth hPB hCB hρ hρL)

end

end MonopoleEquations.ChartRescaling
