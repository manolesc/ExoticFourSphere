import MonopoleEquations.NeckMetricEstimates.WidthOfDepthEstimates
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ChartRescaling
open MonopoleEquations.BubbleGluing IsSmoothNearCalculus UniformDerivBoundsComposition

def IsAdmissibleAtSomeScale (κ A CB : ℝ) (I : ScaledChart) : Prop := ∃ r, 0 < r ∧ r ≤ 1 ∧ I.IsAdmissible κ A CB r

structure BaseConditions (κ A CB : ℝ) (I : ScaledChart) : Prop where
  bubblingData_numerical : I.bubblingData.NumericalHypotheses
  kappa_eq : I.bubblingData.kappa = κ
  lengthOffset_eq : I.bubblingData.constants.lengthOffset = A
  isAdaptedChart : AdaptedChart I.bubblingData.constants I.bubblingData.gluing I.bubblingData.baseData CB I.initialParameter I.parameterWindow (realFourSpaceToComplexPair I.center).2 I.slope I.complexChart I.complexCoordinate I.phaseMap I.heightFunction I.depthFunction I.localKappa
  initialParameter_mem : I.initialParameter ∈ I.parameterWindow
  baseDepth_nonneg_le_smooth : ∀ z ∈ I.bubblingData.gluing.cuspComplement, 0 ≤ I.bubblingData.baseData.depth z ∧ I.bubblingData.baseData.depth z ≤ I.bubblingData.gluing.depth / 2 ∧ IsSmoothNear I.bubblingData.baseData.depth z
  isOpen_cuspComplement : IsOpen I.bubblingData.gluing.cuspComplement
  centerHeight_ge : 2 * I.bubblingData.gluing.depth ^ (1 / 20 : ℝ) ≤ I.centerHeight
  shiftedHeight_le_widthAt : I.bubblingData.shiftedHeight I.center ≤ 51 / 100 * I.bubblingData.widthAt I.exponent I.center
  one_le_chartConstant : 1 ≤ CB
  chartConstant_le_centerHeight : 20 * CB ≤ I.centerHeight
  one_lt_depth : 1 < I.bubblingData.gluing.depth
  one_le_depth_rpow : 1 ≤ I.bubblingData.gluing.depth ^ (1 / 20 : ℝ)
  one_le_lengthOffset : 1 ≤ I.bubblingData.constants.lengthOffset
  kappa_pos : 0 < I.bubblingData.kappa
  lowerConstant_pos : 0 < I.bubblingData.fullWidth
  centreBaseDepth_nonneg_le : 0 ≤ I.centreBaseDepth ∧ I.centreBaseDepth ≤ I.bubblingData.gluing.depth / 2
  chartMap_zero : I.complexChart 0 = (realFourSpaceToComplexPair I.center).2

theorem baseConditions_of_isAdmissibleAtSomeScale {κ A CB : ℝ} {I : ScaledChart} (hI : IsAdmissibleAtSomeScale κ A CB I) (hCB : 1 ≤ CB) : BaseConditions κ A CB I := by
  obtain ⟨r, hr0, hr1, ⟨hNum, hκ, hA, hr⟩, ch, hmem, ⟨hbe, hZB⟩, ⟨ha₀, hXX⟩, hbig⟩ := hI
  obtain ⟨hA1, hκ0, hκ1, hAL, hκL⟩ := hNum
  have hs : 10 ^ 8 ≤ √I.bubblingData.gluing.depth := by nlinarith [Real.sqrt_nonneg I.bubblingData.gluing.depth]
  have hL1 : 1 < I.bubblingData.gluing.depth := by
    by_contra h
    have := Real.sqrt_le_sqrt (not_lt.1 h)
    rw [Real.sqrt_one] at this
    linarith
  have hL20 : 1 ≤ I.bubblingData.gluing.depth ^ (1 / 20 : ℝ) := Real.one_le_rpow hL1.le (by norm_num)
  have hcb : 10 * CB ≤ 10 * CB / r := le_div_self (by linarith) hr0 hr1
  have hz0 : I.complexChart 0 ∈ I.bubblingData.gluing.cuspComplement := ch.mapsTo_ball (mem_ball_self one_pos)
  rw [ch.map_zero] at hz0
  obtain ⟨hb0, hbL, -⟩ := hbe _ hz0
  exact ⟨⟨hA1, hκ0, hκ1, hAL, hκL⟩, hκ, hA, ch, hmem, hbe, hZB, ha₀, hXX, hCB,
    by linarith, hL1, hL20, hA1, hκ0, fullWidth_pos _ (by linarith) (by linarith), ⟨hb0, hbL⟩, ch.map_zero⟩

variable {κ A CB : ℝ} {I : ScaledChart}

theorem norm_phaseMap_sub_le (hB : BaseConditions κ A CB I) {η : ℂ} (hη : η ∈ ball (0 : ℂ) 1) :
    ‖I.phaseMap (I.initialParameter, η) - I.phaseMap (I.initialParameter, 0)‖ ≤ CB * ‖η‖ := by
  have hj := hB.isAdaptedChart.jetBound.2.1
  refine norm_sub_le_of_norm_fderiv_le_on_ball (f := fun y => I.phaseMap (I.initialParameter, y)) (fun y hy => ?_) (fun y hy => ?_) hη
  · have := hj (I.initialParameter, y) ⟨hB.initialParameter_mem, hy⟩
    exact (differentiableAt_slice_and_norm_fderiv_le ((contDiffAt_of_isSmoothNear this.1).differentiableAt (by simp)) (norm_fderiv_le_of_norm_iteratedFDeriv_one_le (this.2 1 (by norm_num)))).1
  · have := hj (I.initialParameter, y) ⟨hB.initialParameter_mem, hy⟩
    exact (differentiableAt_slice_and_norm_fderiv_le ((contDiffAt_of_isSmoothNear this.1).differentiableAt (by simp)) (norm_fderiv_le_of_norm_iteratedFDeriv_one_le (this.2 1 (by norm_num)))).2

theorem abs_logShiftedDepthDiff_le (hB : BaseConditions κ A CB I) {η : ℂ} (hη : η ∈ ball (0 : ℂ) 1) :
    |Real.log (I.bubblingData.constants.lengthOffset + I.bubblingData.baseData.depth (I.complexChart η)) - Real.log (I.bubblingData.constants.lengthOffset + I.centreBaseDepth)| ≤ ‖η‖ / 100 := by
  have hl := hB.isAdaptedChart.logDepth_jetBound
  have := norm_sub_le_of_norm_fderiv_le_on_ball (f := fun ξ => Real.log (I.bubblingData.constants.lengthOffset + I.bubblingData.baseData.depth (I.complexChart ξ))) (C := 1 / 100) (fun y hy => ?_)
    (fun y hy => hl.2 y hy) hη
  · have e : I.centreBaseDepth = I.bubblingData.baseData.depth (I.complexChart 0) := by rw [hB.chartMap_zero]; rfl
    rw [e, ← Real.norm_eq_abs]
    linarith
  · have h := ((contDiffAt_of_isSmoothNear (hl.1 y hy).1).differentiableAt (by simp)).add_const
      (Real.log (I.bubblingData.constants.lengthOffset + I.bubblingData.baseData.depth (realFourSpaceToComplexPair I.center).2))
    simpa using h

structure SmallBallPointConditions (I : ScaledChart) (ζ : RealFourSpace) : Prop where
  snd_mem_ball_zero_one : (realFourSpaceToComplexPair ζ).2 ∈ ball (0 : ℂ) 1
  chartMap_mem_cuspComplement : I.complexChart (realFourSpaceToComplexPair ζ).2 ∈ I.bubblingData.gluing.cuspComplement
  abs_height_div_sub_one_le : |BubblingData.height (liftedUnscaledChart I ζ) / I.centerHeight - 1| ≤ 1 / 2
  abs_offsetDepth_div_sub_one_le : |(I.bubblingData.constants.lengthOffset + I.bubblingData.baseDepth (liftedUnscaledChart I ζ)) / (I.bubblingData.constants.lengthOffset + I.centreBaseDepth) - 1| ≤ 1 / 2
  mem_gluingRegion : liftedUnscaledChart I ζ ∈ I.bubblingData.gluingRegion I.exponent
  isInRange_height_baseDepth : I.bubblingData.IsAdmissibleHeightDepth I.exponent (BubblingData.height (liftedUnscaledChart I ζ)) (I.bubblingData.baseDepth (liftedUnscaledChart I ζ))
  max_div_five_le : I.bubblingData.widthAt I.exponent (liftedUnscaledChart I ζ) / 5 ≤ I.bubblingData.oppositeHeight I.exponent (liftedUnscaledChart I ζ)
  widthAt_pos : 0 < I.bubblingData.widthAt I.exponent (liftedUnscaledChart I ζ)

theorem smallBallPointConditions_of_mem_ball (hB : BaseConditions κ A CB I) {ρ₀ : ℝ} (hρ : ρ₀ ≤ 1 / 1000) (hρL : smoothStepDiffQuotientBound * ρ₀ ≤ 1 / 1000) {ζ : RealFourSpace}
    (hζ : ζ ∈ ball (0 : RealFourSpace) ρ₀) : SmallBallPointConditions I ζ := by
  have hζn : ‖ζ‖ < ρ₀ := mem_ball_zero_iff.1 hζ
  have hρ0 : 0 < ρ₀ := (norm_nonneg ζ).trans_lt hζn
  have hη : ‖(realFourSpaceToComplexPair ζ).2‖ < ρ₀ := (norm_realFourSpaceToComplexPair_snd_le ζ).trans_lt hζn
  have hηb : (realFourSpaceToComplexPair ζ).2 ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by linarith)
  have hzb := hB.isAdaptedChart.mapsTo_ball hηb
  obtain ⟨hbe0, hbeL, -⟩ := hB.baseDepth_nonneg_le_smooth _ hzb
  have hbeP : I.bubblingData.baseDepth (liftedUnscaledChart I ζ) = I.bubblingData.baseData.depth (I.complexChart (realFourSpaceToComplexPair ζ).2) := by simp only [BubblingData.baseDepth, realFourSpaceToComplexPair_liftedUnscaledChart_snd]
  have hah := height_liftedUnscaledChart I ζ
  have h1 := abs_le.1 ((abs_re_realFourSpaceToComplexPair_fst_le ζ).trans hζn.le)
  have h2 := abs_le.1 ((Complex.abs_re_le_norm _).trans (norm_phaseMap_sub_le hB hηb))
  have hL20 := hB.one_le_depth_rpow
  have ha0 : 0 < I.centerHeight := by linarith [hB.centerHeight_ge]
  have hcb := hB.chartConstant_le_centerHeight
  have hCB1 := hB.one_le_chartConstant
  have e1 : I.centerHeight * (realFourSpaceToComplexPair ζ).1.re ≤ I.centerHeight * ρ₀ := mul_le_mul_of_nonneg_left h1.2 ha0.le
  have e1' : -(I.centerHeight * ρ₀) ≤ I.centerHeight * (realFourSpaceToComplexPair ζ).1.re := by nlinarith
  have e2 : CB * ‖(realFourSpaceToComplexPair ζ).2‖ ≤ CB * ρ₀ := mul_le_mul_of_nonneg_left hη.le (by linarith)
  have e3 : 20 * (CB * ρ₀) ≤ I.centerHeight * ρ₀ := by nlinarith
  have e4 : I.centerHeight * ρ₀ ≤ I.centerHeight * (1 / 1000) := mul_le_mul_of_nonneg_left hρ ha0.le
  have hlo : I.centerHeight - 2 * (I.centerHeight * ρ₀) ≤ BubblingData.height (liftedUnscaledChart I ζ) := by rw [hah]; linarith
  have hhi : BubblingData.height (liftedUnscaledChart I ζ) ≤ I.centerHeight + 2 * (I.centerHeight * ρ₀) := by rw [hah]; linarith
  have hahL : I.bubblingData.gluing.depth ^ (1 / 20 : ℝ) < BubblingData.height (liftedUnscaledChart I ζ) := by linarith [hB.centerHeight_ge]
  have ht1 : |BubblingData.height (liftedUnscaledChart I ζ) / I.centerHeight - 1| ≤ 1 / 2 := by
    rw [abs_le]; constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ ha0]; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ ha0]; linarith
  have hA1 := hB.one_le_lengthOffset
  have hb0 := hB.centreBaseDepth_nonneg_le
  have hlb := abs_logShiftedDepthDiff_le hB hηb
  set d := Real.log (I.bubblingData.constants.lengthOffset + I.bubblingData.baseData.depth (I.complexChart (realFourSpaceToComplexPair ζ).2)) - Real.log (I.bubblingData.constants.lengthOffset + I.centreBaseDepth) with hd
  have hdb : |d| ≤ ρ₀ / 100 := by linarith
  have hpos1 : 0 < I.bubblingData.constants.lengthOffset + I.bubblingData.baseData.depth (I.complexChart (realFourSpaceToComplexPair ζ).2) := by linarith
  have hpos0 : 0 < I.bubblingData.constants.lengthOffset + I.centreBaseDepth := by linarith
  have ht2e : (I.bubblingData.constants.lengthOffset + I.bubblingData.baseDepth (liftedUnscaledChart I ζ)) / (I.bubblingData.constants.lengthOffset + I.centreBaseDepth) = Real.exp d := by
    rw [hbeP, hd, Real.exp_sub, Real.exp_log hpos1, Real.exp_log hpos0]
  have hexp := Real.abs_exp_sub_one_le (x := d) (by linarith)
  have ht2 : |(I.bubblingData.constants.lengthOffset + I.bubblingData.baseDepth (liftedUnscaledChart I ζ)) / (I.bubblingData.constants.lengthOffset + I.centreBaseDepth) - 1| ≤ ρ₀ / 50 := by
    rw [ht2e]; linarith
  have ht2' := (abs_le.1 ht2).2
  rw [sub_le_iff_le_add, div_le_iff₀ hpos0] at ht2'
  have hML := hB.lowerConstant_pos
  have hM := abs_log_widthOfDepth_sub_le I.bubblingData I.exponent (I.bubblingData.baseDepth (liftedUnscaledChart I ζ)) I.centreBaseDepth hB.one_lt_depth hB.kappa_pos (by rw [hbeP]; exact hpos1) hpos0 hML
  rw [show Real.log (I.bubblingData.constants.lengthOffset + I.bubblingData.baseDepth (liftedUnscaledChart I ζ)) - Real.log (I.bubblingData.constants.lengthOffset + I.centreBaseDepth) = d by rw [hbeP]] at hM
  have hLs := smoothStepDiffQuotientBound_nonneg
  have hδ : 6 * smoothStepDiffQuotientBound * |d| ≤ 6 / 100000 := by
    have : smoothStepDiffQuotientBound * |d| ≤ smoothStepDiffQuotientBound * (ρ₀ / 100) := mul_le_mul_of_nonneg_left hdb hLs
    nlinarith
  have hMM0 : 0 < I.bubblingData.widthAt I.exponent I.center := widthOfDepth_pos _ _ _ hML
  have hMMP : 0 < I.bubblingData.widthAt I.exponent (liftedUnscaledChart I ζ) := widthOfDepth_pos _ _ _ hML
  have hMlo : I.bubblingData.widthAt I.exponent I.center * (1 - 6 / 100000) ≤ I.bubblingData.widthAt I.exponent (liftedUnscaledChart I ζ) := by
    have hl : Real.log (I.bubblingData.widthAt I.exponent I.center) - 6 / 100000 ≤ Real.log (I.bubblingData.widthAt I.exponent (liftedUnscaledChart I ζ)) := by
      have := (abs_le.1 (hM.trans hδ)).1
      show Real.log (I.bubblingData.widthOfDepth I.exponent I.centreBaseDepth) - 6 / 100000 ≤ Real.log (I.bubblingData.widthOfDepth I.exponent (I.bubblingData.baseDepth (liftedUnscaledChart I ζ)))
      linarith
    have := Real.exp_le_exp.2 hl
    rw [Real.exp_log hMMP, Real.exp_sub, Real.exp_log hMM0] at this
    have hx := Real.add_one_le_exp (-(6 / 100000 : ℝ))
    rw [Real.exp_neg] at hx
    have : I.bubblingData.widthAt I.exponent I.center * (1 - 6 / 100000) ≤ I.bubblingData.widthAt I.exponent I.center / Real.exp (6 / 100000) := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (by linarith) hMM0.le
    linarith
  have hMLM : I.bubblingData.fullWidth ≤ I.bubblingData.widthAt I.exponent (liftedUnscaledChart I ζ) := fullWidth_le_widthOfDepth _ _ _ hML hB.one_lt_depth.le
  have hMLM0 : I.bubblingData.fullWidth ≤ I.bubblingData.widthAt I.exponent I.center := fullWidth_le_widthOfDepth _ _ _ hML hB.one_lt_depth.le
  have hMLd : I.bubblingData.fullWidth = 2 * I.bubblingData.gluing.depth + 2 * I.bubblingData.constants.lengthOffset := rfl
  have hxx := hB.shiftedHeight_le_widthAt
  have hxx0 : I.bubblingData.shiftedHeight I.center = I.centerHeight + I.centreBaseDepth / 2 := rfl
  have hXXP : I.bubblingData.shiftedHeight (liftedUnscaledChart I ζ) = BubblingData.height (liftedUnscaledChart I ζ) + I.bubblingData.baseDepth (liftedUnscaledChart I ζ) / 2 := rfl
  have f1 : (I.bubblingData.constants.lengthOffset + I.centreBaseDepth) * ρ₀ ≤ (I.bubblingData.constants.lengthOffset + I.centreBaseDepth) * (1 / 1000) := mul_le_mul_of_nonneg_left hρ hpos0.le
  have f2 : I.bubblingData.constants.lengthOffset + I.centreBaseDepth ≤ I.bubblingData.widthAt I.exponent I.center := by linarith
  rw [hxx0] at hxx
  have hXlt : I.bubblingData.shiftedHeight (liftedUnscaledChart I ζ) < 11 / 20 * I.bubblingData.widthAt I.exponent (liftedUnscaledChart I ζ) := by
    rw [hXXP]; linarith
  have hbe' : I.bubblingData.baseDepth (liftedUnscaledChart I ζ) ≤ I.bubblingData.gluing.depth / 2 := by rw [hbeP]; exact hbeL
  have hbe0' : 0 ≤ I.bubblingData.baseDepth (liftedUnscaledChart I ζ) := by rw [hbeP]; exact hbe0
  have hug : liftedUnscaledChart I ζ ∈ I.bubblingData.gluingRegion I.exponent := by
    show (realFourSpaceToComplexPair (liftedUnscaledChart I ζ)).2 ∈ I.bubblingData.gluing.cuspComplement ∧ _ ∧ _
    rw [realFourSpaceToComplexPair_liftedUnscaledChart_snd]; exact ⟨hzb, hahL, hXlt⟩
  have ht2'' : |(I.bubblingData.constants.lengthOffset + I.bubblingData.baseDepth (liftedUnscaledChart I ζ)) / (I.bubblingData.constants.lengthOffset + I.centreBaseDepth) - 1| ≤ 1 / 2 := by linarith
  have hrg3 : BubblingData.height (liftedUnscaledChart I ζ) + I.bubblingData.baseDepth (liftedUnscaledChart I ζ) / 2 < 3 / 5 * I.bubblingData.widthAt I.exponent (liftedUnscaledChart I ζ) := by
    rw [← hXXP]; linarith
  have hrg : I.bubblingData.IsAdmissibleHeightDepth I.exponent (BubblingData.height (liftedUnscaledChart I ζ)) (I.bubblingData.baseDepth (liftedUnscaledChart I ζ)) := ⟨by linarith, hbe0', hbe', hrg3⟩
  have hah' : I.bubblingData.widthAt I.exponent (liftedUnscaledChart I ζ) / 5 ≤ I.bubblingData.oppositeHeight I.exponent (liftedUnscaledChart I ζ) := by
    show I.bubblingData.widthAt I.exponent (liftedUnscaledChart I ζ) / 5 ≤ I.bubblingData.widthAt I.exponent (liftedUnscaledChart I ζ) - I.bubblingData.baseDepth (liftedUnscaledChart I ζ) - BubblingData.height (liftedUnscaledChart I ζ)
    linarith
  exact ⟨hηb, hzb, ht1, ht2'', hug, hrg, hah', hMMP⟩

end MonopoleEquations.ChartRescaling
