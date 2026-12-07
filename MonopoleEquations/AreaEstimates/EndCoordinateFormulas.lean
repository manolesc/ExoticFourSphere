import MonopoleEquations.AreaEstimates.ProfileRemainderLogBounds
open scoped ContDiff Topology Real ComplexConjugate ENNReal
open Set Metric Filter MeasureTheory Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.EndCoordinateAreaEstimates
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

lemma endCoordinate_zero_of_not_isVertical {D : TubeFace} (hD : isVertical D = false) : endCoordinate D 0 = fun w => w := by funext w; simp [endCoordinate, hD]
lemma endCoordinate_one_eq_inv {D : TubeFace} (hD : isVertical D = false) : endCoordinate D 1 = fun w => w⁻¹ := by funext w; simp [endCoordinate, hD]
lemma endCoordinate_two_eq_localCoordAtOne {D : TubeFace} (hD : isVertical D = false) : endCoordinate D 2 = localCoordAtOne := by funext w; simp [endCoordinate, hD]
lemma endDepth_zero_eq_neg_two_mul_logNorm {D : TubeFace} (hD : isVertical D = false) (w : ℂ) : endDepth D 0 w = -2 * logNorm w := by simp [endDepth, hD]
lemma endDepth_one_eq_two_mul_logNorm {D : TubeFace} (hD : isVertical D = false) (w : ℂ) : endDepth D 1 w = 2 * logNorm w := by simp [endDepth, hD]
lemma endDepth_two_eq_neg_logNorm_localCoordAtOne {D : TubeFace} (hD : isVertical D = false) (w : ℂ) : endDepth D 2 w = -logNorm (localCoordAtOne w) := by simp [endDepth, hD]

lemma logNorm_logDeriv_endCoordinate_zero {D : TubeFace} (hD : isVertical D = false) {w : ℂ} :
    logNorm (deriv (endCoordinate D 0) w / endCoordinate D 0 w) = -logNorm w := by
  rw [endCoordinate_zero_of_not_isVertical hD]; simp [logNorm, Real.log_inv]

lemma logNorm_logDeriv_endCoordinate_one {D : TubeFace} (hD : isVertical D = false) {w : ℂ} (hw : w ≠ 0) :
    logNorm (deriv (endCoordinate D 1) w / endCoordinate D 1 w) = -logNorm w := by
  rw [endCoordinate_one_eq_inv hD]
  have : deriv (fun w : ℂ => w⁻¹) w / w⁻¹ = -w⁻¹ := by
    rw [deriv_inv]; field_simp
  simp only [this, logNorm, norm_neg, norm_inv, Real.log_inv]

lemma hasDerivAt_localCoordAtOne {w : ℂ} (hw : w + 1 ≠ 0) : HasDerivAt localCoordAtOne (4 / (w + 1) ^ 2) w := by
  have h := (((hasDerivAt_id w).sub_const 1).const_mul 2).div ((hasDerivAt_id w).add_const 1) hw
  have e : localCoordAtOne = fun w => 2 * (id w - 1) / (id w + 1) := by funext w; simp [localCoordAtOne]
  rw [e]; refine h.congr_deriv ?_
  simp only [id]; field_simp; ring

lemma logNorm_logDeriv_endCoordinate_two {D : TubeFace} (hD : isVertical D = false) {w : ℂ} (h1 : w - 1 ≠ 0) (h2 : w + 1 ≠ 0) :
    logNorm (deriv (endCoordinate D 2) w / endCoordinate D 2 w) = Real.log 2 - Real.log ‖w + 1‖ - Real.log ‖w - 1‖ := by
  rw [endCoordinate_two_eq_localCoordAtOne hD, (hasDerivAt_localCoordAtOne h2).deriv]
  have : 4 / (w + 1) ^ 2 / localCoordAtOne w = 2 / ((w + 1) * (w - 1)) := by
    unfold localCoordAtOne; field_simp; ring
  rw [this]; unfold logNorm
  rw [norm_div, norm_mul, Real.log_div (by simp) (by simp [h1, h2]), Real.log_mul (by simpa using h2) (by simpa using h1)]
  simp; ring

lemma ne_one_and_one_le_norm_add_one_of_lt_neg_logNorm {w : ℂ} {s : ℝ} (hs : 2 ≤ s) (h : s < -logNorm (localCoordAtOne w)) :
    w - 1 ≠ 0 ∧ w + 1 ≠ 0 ∧ 1 ≤ ‖w + 1‖ := by
  have hX : localCoordAtOne w ≠ 0 := by
    intro h0; rw [h0] at h; simp [logNorm] at h; linarith
  have hX' : 2 * (w - 1) ≠ 0 ∧ w + 1 ≠ 0 := by
    unfold localCoordAtOne at hX; exact div_ne_zero_iff.mp hX
  have h1 : w - 1 ≠ 0 := by intro h0; apply hX'.1; rw [h0]; ring
  refine ⟨h1, hX'.2, ?_⟩
  have hXp : 0 < ‖localCoordAtOne w‖ := norm_pos_iff.mpr hX
  have hlt : ‖localCoordAtOne w‖ < Real.exp (-s) := by
    unfold logNorm at h; rw [← Real.log_lt_iff_lt_exp hXp]; linarith
  have he : Real.exp (-s) ≤ 1 / 2 := by
    have : Real.exp (-s) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by have := Real.add_one_le_exp (2 : ℝ); linarith
    have : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
    have : (Real.exp 2)⁻¹ ≤ 1 / 3 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hn : ‖localCoordAtOne w‖ = 2 * ‖w - 1‖ / ‖w + 1‖ := by unfold localCoordAtOne; rw [norm_div, norm_mul]; simp
  have hp2 : 0 < ‖w + 1‖ := norm_pos_iff.mpr hX'.2
  have key : 2 * ‖w - 1‖ ≤ 1 / 2 * ‖w + 1‖ := by
    have : 2 * ‖w - 1‖ = ‖localCoordAtOne w‖ * ‖w + 1‖ := by rw [hn]; field_simp
    rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) hp2.le
  have tri' : (2 : ℝ) ≤ ‖w + 1‖ + ‖w - 1‖ := by
    have := norm_sub_le (w + 1) (w - 1)
    have e : w + 1 - (w - 1) = 2 := by ring
    rw [e] at this; simp at this; linarith
  have : ‖w + 1‖ ≤ ‖w‖ + 1 := by have := norm_add_le w 1; simpa using this
  nlinarith [norm_nonneg (w - 1)]

end MonopoleEquations.EndCoordinateAreaEstimates
