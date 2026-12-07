import MonopoleEquations.ControlledCharts.NormalDensityIntegralBounds
open scoped Topology Real ENNReal
open Set Metric Filter MeasureTheory FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FaceVolumeFiniteness
open MonopoleEquations.BubbleGluing

theorem faceMultiplicity_pos (D : TubeFace) : 0 < faceMultiplicity D := by unfold faceMultiplicity; split_ifs <;> norm_num

theorem tubeModelPotential_zero (c : ConstantChoice) (D : TubeFace) (p : ComplexTwoSpace) : c.tubeModelPotential 0 D p =
    -2 * Real.log ‖p.1‖ + c.basePotential 0 D p.2 + -2 * Real.log ((c.lengthOffset + tubeLogWeight c.initialDepth D p) / c.lengthOffset) := by
  simp [ConstantChoice.tubeModelPotential, selfInteractionTerm, farInteractionTerm, logNorm]

def modelNormalDensity (c : ConstantChoice) (D : TubeFace) (S : ℝ) (w ν : ℂ) : ℝ≥0∞ := if S < tubeLogWeight c.initialDepth D (ν, w) then
    ENNReal.ofReal (c.lengthOffset ^ 2 / ((c.lengthOffset + tubeLogWeight c.initialDepth D (ν, w)) ^ 2 * ‖ν‖ ^ 2)) else 0

theorem lintegral_modelNormalDensity_le [Fact LIntegralProductFormulas] (c : ConstantChoice) (D : TubeFace) (S : ℝ) (hAS : 0 < c.lengthOffset + S) (w : ℂ) :
    ∫⁻ ν, modelNormalDensity c D S w ν ≤
      ENNReal.ofReal (c.lengthOffset ^ 2 / faceMultiplicity D ^ 2) * ENNReal.ofReal (2 * π / ((c.lengthOffset + S) / faceMultiplicity D)) := by
  have e : modelNormalDensity c D S w = fun ν : ℂ => if S < faceMultiplicity D * (-Real.log ‖ν‖ + rampedDepthCorrection c.initialDepth D w) then
      ENNReal.ofReal (c.lengthOffset ^ 2 / ((c.lengthOffset + faceMultiplicity D * (-Real.log ‖ν‖ + rampedDepthCorrection c.initialDepth D w)) ^ 2 * ‖ν‖ ^ 2)) else 0 := by
    funext ν; rfl
  rw [e]; exact lintegral_normal_density_le c.lengthOffset S (faceMultiplicity D) (rampedDepthCorrection c.initialDepth D w) hAS (faceMultiplicity_pos D)

theorem ofReal_det_mul_exp_potential_le (c : ConstantChoice) (D : TubeFace) (S : ℝ) (hA : 1 ≤ c.lengthOffset) (hS0 : 0 ≤ S) (hS3 : c.terminalDepth + 1 ≤ S)
    (p : ComplexTwoSpace) (hpD : p ∈ c.deepLocus D) (hpS : S < tubeLogWeight c.initialDepth D p)
    (h1 : volumeFormPullback (c.potential 0) (tubeChart c.parameters D) p = c.tubeModelPotential 0 D p + (1 - smoothStep (tubeLogWeight c.initialDepth D p - c.terminalDepth)) * tubeLogDensityRatio c.parameters D p) :
    ENNReal.ofReal |(fderiv ℝ (tubeChart c.parameters D) p).det| * ENNReal.ofReal (Real.exp (c.potential 0 (tubeChart c.parameters D p))) ≤
      ENNReal.ofReal (Real.exp (c.basePotential 0 D p.2)) * modelNormalDensity c D S p.2 p.1 := by
  have hst : smoothStep (tubeLogWeight c.initialDepth D p - c.terminalDepth) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  rw [hst, sub_self, zero_mul, add_zero] at h1
  have h2 : c.potential 0 (tubeChart c.parameters D p) + Real.log |(fderiv ℝ (tubeChart c.parameters D) p).det| = c.tubeModelPotential 0 D p := h1
  have hQp : modelNormalDensity c D S p.2 p.1 = ENNReal.ofReal (c.lengthOffset ^ 2 / ((c.lengthOffset + tubeLogWeight c.initialDepth D p) ^ 2 * ‖p.1‖ ^ 2)) := by
    simp only [modelNormalDensity, Prod.mk.eta, if_pos hpS]
  rw [hQp, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  by_cases hdet : (fderiv ℝ (tubeChart c.parameters D) p).det = 0
  · rw [hdet, abs_zero, zero_mul]; positivity
  have hp1 : 0 < ‖p.1‖ := norm_pos_iff.2 hpD.1
  have hAr : 0 < c.lengthOffset + tubeLogWeight c.initialDepth D p := by linarith
  have e1 : |(fderiv ℝ (tubeChart c.parameters D) p).det| * Real.exp (c.potential 0 (tubeChart c.parameters D p)) = Real.exp (c.tubeModelPotential 0 D p) := by
    rw [← h2, Real.exp_add, Real.exp_log (abs_pos.2 hdet), mul_comm]
  rw [e1, tubeModelPotential_zero, Real.exp_add, Real.exp_add, exp_neg_two_mul_log _ hp1, exp_neg_two_mul_log _ (by positivity)]
  apply le_of_eq
  field_simp

end MonopoleEquations.FaceVolumeFiniteness
