import MonopoleEquations.BubblingCompactness.QuaternionMultiplicationSelfDualParts
open scoped Quaternion
open MeasureTheory
noncomputable section
namespace MonopoleEquations.QuaternionSimilarityPullback
open MonopoleEquations

theorem leftRightMulCLM_inv_apply_self {q : ℍ} (hq : q ≠ 0) (x : RealFourSpace) : leftRightMulCLM q⁻¹ 1 (leftRightMulCLM q 1 x) = x := by
  have h := (Fact.out : LeftRightMulIsDoubleCover)
  rw [← ContinuousLinearMap.mul_apply, ← h.1, one_mul, inv_mul_cancel₀ hq, h.2.1,
    ContinuousLinearMap.one_apply]

theorem leftRightMulCLM_apply_inv_self {q : ℍ} (hq : q ≠ 0) (x : RealFourSpace) : leftRightMulCLM q 1 (leftRightMulCLM q⁻¹ 1 x) = x := by
  have h := (Fact.out : LeftRightMulIsDoubleCover)
  rw [← ContinuousLinearMap.mul_apply, ← h.1, one_mul, mul_inv_cancel₀ hq, h.2.1,
    ContinuousLinearMap.one_apply]

def affineHomeomorph (c : RealFourSpace) {q : ℍ} (hq : q ≠ 0) : RealFourSpace ≃ₜ RealFourSpace :=
  (ContinuousLinearEquiv.equivOfInverse (leftRightMulCLM q 1) (leftRightMulCLM q⁻¹ 1) (leftRightMulCLM_inv_apply_self hq)
    (leftRightMulCLM_apply_inv_self hq)).toHomeomorph.trans (Homeomorph.addLeft c)

theorem coe_affineHomeomorph (c : RealFourSpace) {q : ℍ} (hq : q ≠ 0) : (affineHomeomorph c hq : RealFourSpace → RealFourSpace) = quaternionAffineMap c q := by
  funext y; rfl

theorem map_quaternionAffineMap_volume {q : ℍ} (hq : q ≠ 0) (c : RealFourSpace) :
    Measure.map (quaternionAffineMap c q) (volume : Measure RealFourSpace) = ENNReal.ofReal ((‖q‖ ^ 4)⁻¹) • volume := by
  have hd : LinearMap.det ((leftRightMulCLM q 1 : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace) = ‖q‖ ^ 4 := det_leftRightMulCLM_one hq
  have hq4 : (0 : ℝ) < ‖q‖ ^ 4 := by have := norm_pos_iff.mpr hq; positivity
  have hdet : LinearMap.det ((leftRightMulCLM q 1 : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace) ≠ 0 := by
    rw [hd]; exact hq4.ne'
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure RealFourSpace)) hdet
  have hL : Measurable (leftRightMulCLM q 1) := (leftRightMulCLM q 1).continuous.measurable
  have hA : Measurable (fun y : RealFourSpace => c + y) := (continuous_const.add continuous_id).measurable
  have hc : quaternionAffineMap c q = (fun y => c + y) ∘ (leftRightMulCLM q 1) := rfl
  rw [hc, ← Measure.map_map hA hL]
  rw [hd, abs_of_pos (inv_pos.mpr hq4)] at hmap
  have hmap' : Measure.map (leftRightMulCLM q 1) (volume : Measure RealFourSpace) =
      ENNReal.ofReal ((‖q‖ ^ 4)⁻¹) • volume :=
    hmap
  rw [hmap', Measure.map_smul, map_add_left_eq_self]

theorem integral_comp_quaternionAffineMap {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : RealFourSpace → W) {q : ℍ}
    (hq : q ≠ 0) (c : RealFourSpace) :
    (Integrable (f ∘ quaternionAffineMap c q) ↔ Integrable f) ∧ ‖q‖ ^ 4 • ∫ y, f (quaternionAffineMap c q y) = ∫ y, f y := by
  have he : MeasurableEmbedding (quaternionAffineMap c q) := by
    rw [← coe_affineHomeomorph c hq]; exact (affineHomeomorph c hq).measurableEmbedding
  have hq4 : (0 : ℝ) < ‖q‖ ^ 4 := by have := norm_pos_iff.mpr hq; positivity
  have hk0 : ENNReal.ofReal ((‖q‖ ^ 4)⁻¹) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact inv_pos.mpr hq4
  constructor
  · rw [← he.integrable_map_iff, map_quaternionAffineMap_volume hq c, integrable_smul_measure hk0 ENNReal.ofReal_ne_top]
  · rw [← he.integral_map, map_quaternionAffineMap_volume hq c, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_pos.mpr hq4).le, smul_smul, mul_inv_cancel₀ hq4.ne', one_smul]

end MonopoleEquations.QuaternionSimilarityPullback
