import MonopoleEquations.CuspNeckDensities.LongNeckRescaling
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LongNeckCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

def surfacePoint (P : LengthIndependentData) (l : ℝ) (ζ : ℂ) : ℂ := P.modulusChange l P.baseModulus (twoArtanhHalf ζ)

variable {P : LengthIndependentData} [Fact NeckRescalingFamilyProperties] [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] (hS : P.StandardHypotheses) {l l' : ℝ} {ζ : ℂ}
  (hl : P.baseModulus ≤ l) (h : IsNeckPoint P l ζ)
include hS hl h

theorem surfacePoint_eq : surfacePoint P l ζ = twoArtanhHalf (radialNeckMap P.profile P.profileInv l P.baseModulus ζ) := modulusChange_twoArtanhHalf hS hl le_rfl h

theorem norm_surfacePoint_lt : ‖surfacePoint P l ζ‖ < 1 / 400 := by
  rw [surfacePoint_eq hS hl h]; exact ((h.radialNeckRescale hS hl le_rfl).norm_twoArtanhHalf_lt hS).1

theorem localCoordAtOne_exp_surfacePoint : localCoordAtOne (exp (surfacePoint P l ζ)) = radialNeckMap P.profile P.profileInv l P.baseModulus ζ := by
  rw [surfacePoint_eq hS hl h]; exact ((h.radialNeckRescale hS hl le_rfl).norm_twoArtanhHalf_lt hS).2.1

theorem surfacePoint_mem_offPunctures : surfacePoint P l ζ ∈ offPunctures P.baseModulus := by
  rw [surfacePoint_eq hS hl h]; exact (h.radialNeckRescale hS hl le_rfl).twoArtanhHalf_mem_offPunctures hS le_rfl

theorem cuspDepth_surfacePoint : P.cuspDepthOfData (surfacePoint P l ζ) = 0 := by
  by_contra hne
  have c := constant_bounds hS
  have := (hS.cuspDepthProperties.norm_latticeReduce_le_of_cuspDepth_ne_zero _ (surfacePoint_mem_offPunctures hS hl h) hne).2.2
  rw [latticeReduce_of_norm_lt (by linarith) (by linarith [norm_surfacePoint_lt hS hl h]), surfacePoint_eq hS hl h] at this
  have := (h.radialNeckRescale hS hl le_rfl).abs_logNorm_twistCoordOfLog_le hS
  linarith

theorem twistedCoordinate_surfacePoint (hl' : P.baseModulus ≤ l') : P.twistedCoordinate l' 1 (surfacePoint P l ζ) = twoArtanhHalf (radialNeckMap P.profile P.profileInv l l' ζ) := by
  have c := constant_bounds hS
  have g : P.modulusChange P.baseModulus l' (surfacePoint P l ζ) = twoArtanhHalf (radialNeckMap P.profile P.profileInv l l' ζ) := by
    rw [surfacePoint, (hS.modulusChangeSpec.modulusChange_comp l P.baseModulus l' (by linarith) (by linarith) (by linarith) (twoArtanhHalf ζ)).1, modulusChange_twoArtanhHalf hS hl hl' h]
  rw [(hS.coordinateFamilySpec.twistCoordOfLog_twistedCoordinate l' 1 (by linarith) (surfacePoint P l ζ)).2.1, g]
  intro _
  rw [g, latticeReduce_of_norm_lt (by linarith) (by linarith [((h.radialNeckRescale hS hl hl').norm_twoArtanhHalf_lt hS).1])]
  exact (h.radialNeckRescale hS hl hl').abs_logNorm_twistCoordOfLog_le hS

theorem fibreFactorHorizontalNeg_surfacePoint : P.fibreFactorHorizontalNeg 0 0 (surfacePoint P l ζ) = -conj (unitVector ζ) := by
  have c := constant_bounds hS
  have h0 := h.radialNeckRescale hS hl le_rfl
  have hbig := h0.le_norm_exp_mul hS
  set η : ℂ := (Real.exp (2 * P.baseModulus) : ℂ) * radialNeckMap P.profile P.profileInv l P.baseModulus ζ with hη
  have hv : twistCoordOfLog P.baseModulus (surfacePoint P l ζ - rectangularLatticePoint P.baseModulus 0 0) = twistCoordinate η := by
    rw [latticePoint_zero_zero, sub_zero, twistCoordOfLog, localCoordAtOne_exp_surfacePoint hS hl h]
  have hlg := abs_logNorm_twistCoordinate_le_one hbig
  have hst : smoothStep (2 * logNorm (twistCoordinate η) - P.constants.initialDepth) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith [(abs_le.mp hlg).2])
  have g0 : rampedDepthCorrection P.constants.initialDepth .horizontalNeg (twistCoordinate η) = 0 := by simp [rampedDepthCorrection, isVertical, endDepth, smoothRamp, hst]
  have hu : unitVector η = unitVector ζ := by
    rw [hη, unitVector_ofReal_mul_of_pos (Real.exp_pos _), (radialNeckRescale_ne_zero_and_logNorm hS.isAdmissible.isNeckCoordinate (by linarith) (by linarith) h.1).2.2]
  simp only [LengthIndependentData.fibreFactorHorizontalNeg]
  rw [hv, g0, P.twists.radialTwist_eq_zero _ hlg, cutoffOneSub_inv_conj_twistCoordinate hbig, unitVector_neg, unitVector_conj, unitVector_inv, hu]
  simp

end MonopoleEquations.LongNeckCharts
