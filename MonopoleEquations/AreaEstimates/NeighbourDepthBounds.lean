import MonopoleEquations.CuspNeckDensities.UntwistedLogCoordinate
import MonopoleEquations.CuspNeckDensities.DensityWithFreeParamsSmoothness
import MonopoleEquations.CuspNeckDensities.FibreFactorSmoothness
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing MonopoleEquations.ThickPuncturedDiscCharts
noncomputable section
namespace MonopoleEquations.BasePotentialConjSmoothness

variable {P : LengthIndependentData} {b : ℝ}

lemma constants_le_of_standardHypotheses (hs : P.StandardHypotheses) : 20 ≤ P.constants.initialDepth ∧ 1 ≤ P.constants.lengthOffset ∧ P.constants.initialDepth + 2 ≤ P.constants.terminalDepth ∧ 100 * (P.constants.terminalDepth + P.constants.lengthOffset) ≤ P.baseModulus :=
  ⟨hs.isAdmissible.twenty_le_initialDepth, hs.isAdmissible.one_le_lengthOffset, hs.isAdmissible.initialDepth_add_two_le_terminalDepth, hs.isAdmissible.hundred_mul_terminalDepth_add_lengthOffset_le⟩

lemma smoothRamp_le_max {a s : ℝ} (ha : 0 ≤ a) : smoothRamp a s ≤ max s 0 := by
  by_cases h : s ≤ a
  · have : smoothStep (s - a) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [smoothRamp, this, mul_zero]; exact le_max_right _ _
  · unfold smoothRamp
    have h1 := Real.smoothTransition.le_one (s - a)
    have : 0 ≤ s := by linarith
    calc s * smoothStep (s - a) ≤ s * 1 := mul_le_mul_of_nonneg_left h1 this
      _ = s := mul_one s
      _ ≤ max s 0 := le_max_left _ _

lemma norm_localCoordAtOne (w : ℂ) : ‖localCoordAtOne w‖ = 2 * ‖w - 1‖ / ‖w + 1‖ := by
  unfold localCoordAtOne; rw [norm_div, norm_mul]; norm_num

lemma logNorm_conj (y : ℂ) : logNorm (conj y) = logNorm y := by unfold logNorm; rw [RCLike.norm_conj]

lemma norm_conj_sub_one (y : ℂ) : ‖conj y - 1‖ = ‖y - 1‖ := by
  rw [show conj y - 1 = conj (y - 1) by simp, RCLike.norm_conj]

lemma norm_conj_add_one (y : ℂ) : ‖conj y + 1‖ = ‖y + 1‖ := by
  rw [show conj y + 1 = conj (y + 1) by simp, RCLike.norm_conj]

lemma isOpen_openCentreNhd (P : LengthIndependentData) (b : ℝ) : IsOpen (openCentreNhd P b) :=
  (isOpen_lt continuous_const continuous_norm).inter ((isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (continuous_const.mul (continuous_norm.comp (continuous_id.add continuous_const)))
      (continuous_const.mul (continuous_norm.comp (continuous_id.sub continuous_const)))))

lemma bounds_of_mem_openCentreNhd {y : ℂ} (hy : y ∈ openCentreNhd P b) : y ≠ 0 ∧ y ≠ 1 ∧ -(logRadiusBound P b + 1) < logNorm y ∧ logNorm y < logRadiusBound P b + 1 ∧
    Real.exp (-(P.thickRadius + 1)) * ‖y + 1‖ < 2 * ‖y - 1‖ := by
  obtain ⟨h1, h2, h3⟩ := hy
  have hn : 0 < ‖y‖ := lt_trans (Real.exp_pos _) h1
  have y0 : y ≠ 0 := norm_pos_iff.1 hn
  refine ⟨y0, ?_, ?_, ?_, h3⟩
  · rintro rfl; norm_num at h3; nlinarith [Real.exp_pos (-1 + -P.thickRadius)]
  · unfold logNorm; rw [Real.lt_log_iff_exp_lt hn]; exact h1
  · unfold logNorm; rw [Real.log_lt_iff_lt_exp hn]; exact h2

lemma neighbourDepth_zero_one_conj_le_of_mem (hs : P.StandardHypotheses) {y : ℂ} (hy : y ∈ openCentreNhd P b) :
    P.constants.neighbourDepth .horizontalNeg 0 (conj y) ≤ max b (P.constants.initialDepth + 1) + 4 ∧ P.constants.neighbourDepth .horizontalNeg 1 (conj y) ≤ max b (P.constants.initialDepth + 1) + 4 := by
  obtain ⟨-, -, h1, h2, -⟩ := bounds_of_mem_openCentreNhd hy
  have hs1 := (constants_le_of_standardHypotheses hs).1
  have hM : 2 * (logRadiusBound P b + 1) = max b (P.constants.initialDepth + 1) + 4 := by unfold logRadiusBound; ring
  have hm : 0 ≤ max b (P.constants.initialDepth + 1) + 4 := by have := le_max_right b (P.constants.initialDepth + 1); linarith
  rw [MonopoleEquations.PeriodicInitialDensity.neighbourDepth_zero_of_not_isVertical rfl, MonopoleEquations.PeriodicInitialDensity.neighbourDepth_one_of_not_isVertical rfl, logNorm_conj]
  constructor
  · exact (smoothRamp_le_max (by linarith)).trans (max_le (by linarith) hm)
  · exact (smoothRamp_le_max (by linarith)).trans (max_le (by linarith) hm)

lemma neighbourDepth_two_conj_le_thickRadius_add_one (hs : P.StandardHypotheses) {y : ℂ} (hy : y ∈ openCentreNhd P b) : P.constants.neighbourDepth .horizontalNeg 2 (conj y) ≤ P.thickRadius + 1 := by
  obtain ⟨-, -, -, -, h3⟩ := bounds_of_mem_openCentreNhd hy
  obtain ⟨hs1, -, hs3, -⟩ := constants_le_of_standardHypotheses hs
  have ha : 0 ≤ P.thickRadius + 1 := by unfold LengthIndependentData.thickRadius; linarith
  rw [MonopoleEquations.PeriodicInitialDensity.neighbourDepth_two_of_not_isVertical rfl]
  refine (smoothRamp_le_max (by linarith)).trans (max_le ?_ ha)
  by_cases hw : y + 1 = 0
  · have : conj y + 1 = 0 := by rw [← norm_eq_zero, norm_conj_add_one, hw, norm_zero]
    have e : localCoordAtOne (conj y) = 0 := by rw [localCoordAtOne, this, div_zero]
    rw [e]; simp [logNorm]; linarith
  · have hp : 0 < ‖y + 1‖ := norm_pos_iff.2 hw
    have hX : Real.exp (-(P.thickRadius + 1)) < ‖localCoordAtOne (conj y)‖ := by
      rw [norm_localCoordAtOne, norm_conj_sub_one, norm_conj_add_one, lt_div_iff₀ hp]; exact h3
    have hX0 : 0 < ‖localCoordAtOne (conj y)‖ := lt_trans (Real.exp_pos _) hX
    have : -(P.thickRadius + 1) < logNorm (localCoordAtOne (conj y)) := by unfold logNorm; rw [Real.lt_log_iff_exp_lt hX0]; exact hX
    linarith

lemma two_mul_scaleOfModulus_mul_eq_one (P : LengthIndependentData) (hs : P.StandardHypotheses) : 2 * scaleOfModulus P.constants P.baseModulus * (P.baseModulus + P.constants.lengthOffset) = 1 := by
  obtain ⟨hs1, hA, hs3, hl⟩ := constants_le_of_standardHypotheses hs
  have hp : 0 < P.baseModulus + P.constants.lengthOffset := by linarith
  unfold scaleOfModulus
  rw [show 2 * P.baseModulus + 2 * P.constants.lengthOffset = 2 * (P.baseModulus + P.constants.lengthOffset) by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero,
    one_mul, inv_mul_cancel₀ hp.ne']

lemma abs_mul_lengthOffset_add_lt_one_of_le_max (hs : P.StandardHypotheses) {t L : ℝ} (ht : |t| < 2 * scaleOfModulus P.constants P.baseModulus) (ht' : |t| * (P.constants.lengthOffset + b + 1) < 3 / 4)
    (hL0 : 0 ≤ L) (hL : L ≤ max b (P.constants.initialDepth + 1) + 4) : |t * (P.constants.lengthOffset + L)| < 1 := by
  obtain ⟨hs1, hA, hs3, hl⟩ := constants_le_of_standardHypotheses hs
  have h2 := two_mul_scaleOfModulus_mul_eq_one P hs
  have hT : |t| * (P.baseModulus + P.constants.lengthOffset) < 1 := by
    rw [← h2]; exact mul_lt_mul_of_pos_right ht (by linarith)
  have ha := abs_nonneg t
  rw [abs_mul, abs_of_pos (by linarith : 0 < P.constants.lengthOffset + L)]
  rcases le_total b (P.constants.initialDepth + 1) with hb | hb
  · rw [max_eq_right hb] at hL
    nlinarith [mul_le_mul_of_nonneg_left hL ha]
  · rw [max_eq_left hb] at hL
    nlinarith [mul_le_mul_of_nonneg_left hL ha]

lemma abs_mul_lengthOffset_add_lt_one_of_le_thickRadius (hs : P.StandardHypotheses) {t L : ℝ} (ht : |t| < 2 * scaleOfModulus P.constants P.baseModulus)
    (hL0 : 0 ≤ L) (hL : L ≤ P.thickRadius + 1) : |t * (P.constants.lengthOffset + L)| < 1 := by
  obtain ⟨hs1, hA, hs3, hl⟩ := constants_le_of_standardHypotheses hs
  have h2 := two_mul_scaleOfModulus_mul_eq_one P hs
  have hT : |t| * (P.baseModulus + P.constants.lengthOffset) < 1 := by
    rw [← h2]; exact mul_lt_mul_of_pos_right ht (by linarith)
  have ha := abs_nonneg t
  unfold LengthIndependentData.thickRadius at hL
  rw [abs_mul, abs_of_pos (by linarith : 0 < P.constants.lengthOffset + L)]
  nlinarith [mul_le_mul_of_nonneg_left hL ha]

end MonopoleEquations.BasePotentialConjSmoothness
