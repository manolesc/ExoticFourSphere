import MonopoleEquations.CollarDepthCharts.DepthAndGeometricChartDefs
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient Complex MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.PiecewiseDepth

theorem smoothRamp_eq_zero_of_le {a s : ℝ} (h : s ≤ a) : smoothRamp a s = 0 := by
  simp [smoothRamp, Real.smoothTransition.zero_of_nonpos (by linarith : s - a ≤ 0)]

theorem smoothRamp_eq_self_of_le {a s : ℝ} (h : a + 1 ≤ s) : smoothRamp a s = s := by
  simp [smoothRamp, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ s - a)]

theorem smoothRamp_nonneg {a s : ℝ} (ha : 0 ≤ a) : 0 ≤ smoothRamp a s := by
  rcases le_or_gt s a with h | h
  · rw [smoothRamp_eq_zero_of_le h]
  · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)

theorem smoothRamp_le_max {a s : ℝ} (ha : 0 ≤ a) : smoothRamp a s ≤ max s 0 := by
  rcases le_or_gt s a with h | h
  · rw [smoothRamp_eq_zero_of_le h]; exact le_max_right _ _
  · have h1 := Real.smoothTransition.le_one (s - a)
    have h0 : 0 ≤ s := by linarith
    have : smoothRamp a s ≤ s := by
      show s * smoothStep (s - a) ≤ s
      nlinarith [mul_le_mul_of_nonneg_left h1 h0]
    exact this.trans (le_max_left _ _)

theorem sub_le_smoothRamp {a s : ℝ} (ha : 0 ≤ a) : s - (a + 1) ≤ smoothRamp a s := by
  rcases le_or_gt (a + 1) s with h | h
  · rw [smoothRamp_eq_self_of_le h]; linarith
  · linarith [smoothRamp_nonneg (s := s) ha]

theorem contDiff_smoothRamp (a : ℝ) : ContDiff ℝ ∞ (smoothRamp a) :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

theorem rampedDepthCorrection_horizontalDeck (a : ℝ) (w : ℂ) : rampedDepthCorrection a .horizontalDeck w = -smoothRamp a (2 * logNorm w) / 2 := by simp [rampedDepthCorrection, endDepth, isVertical]
theorem rampedDepthCorrection_horizontalNeg (a : ℝ) (w : ℂ) : rampedDepthCorrection a .horizontalNeg w = -smoothRamp a (2 * logNorm w) / 2 := by simp [rampedDepthCorrection, endDepth, isVertical]

theorem triangularEndDepthSum_horizontalNeg (c : ConstantChoice) (w : ℂ) : c.triangularEndDepthSum .horizontalNeg w = smoothRamp c.initialDepth (-2 * logNorm w) + smoothRamp c.initialDepth (2 * logNorm w) := by
  simp [ConstantChoice.triangularEndDepthSum, ConstantChoice.neighbourDepth, cornerInTriangle, endDepth, isVertical, Fin.sum_univ_three]

theorem logNorm_twistedBaseCoord (g : GluingData) (u : ℂ) : logNorm (g.twistedBaseCoord u) = logNorm (g.normalizedBaseCoord u) := by
  simp [GluingData.twistedBaseCoord, logNorm, Complex.norm_exp]

theorem logNorm_exp (x : ℂ) : logNorm (exp x) = x.re := by simp [logNorm, Complex.norm_exp]
theorem logNorm_neg (x : ℂ) : logNorm (-x) = logNorm x := by simp [logNorm]
theorem logNorm_inv (x : ℂ) : logNorm x⁻¹ = -logNorm x := by simp [logNorm, Real.log_inv]
theorem logNorm_one : logNorm 1 = 0 := by simp [logNorm]

theorem contDiffAt_logNorm {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ logNorm z :=
  (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hz)).comp z (contDiffAt_norm ℝ hz)

theorem norm_eq_exp_logNorm {x : ℂ} (hx : x ≠ 0) : ‖x‖ = Real.exp (logNorm x) :=
  (Real.exp_log (norm_pos_iff.2 hx)).symm

theorem thousand_le_exp {x : ℝ} (h : 999 ≤ x) : 1000 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]

theorem localCoordAtOne_one : localCoordAtOne 1 = 0 := by simp [localCoordAtOne]

theorem localCoordAtOne_mul_add_one (w : ℂ) (h : w + 1 ≠ 0) : localCoordAtOne w * (w + 1) = 2 * (w - 1) := by
  unfold localCoordAtOne; field_simp

theorem localCoordAtOne_ne_zero {w : ℂ} (h1 : w ≠ 1) (h2 : w + 1 ≠ 0) : localCoordAtOne w ≠ 0 := by
  unfold localCoordAtOne; exact div_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.2 h1)) h2

theorem localCoordAtOne_inv {v : ℂ} (hv : v ≠ 0) : localCoordAtOne v⁻¹ = -localCoordAtOne v := by
  rcases eq_or_ne (v + 1) 0 with h | h
  · have : v = -1 := by linear_combination h
    subst this; simp [localCoordAtOne]
  · unfold localCoordAtOne
    rw [show v⁻¹ - 1 = (1 - v) * v⁻¹ by field_simp, show v⁻¹ + 1 = (1 + v) * v⁻¹ by field_simp,
      show 2 * ((1 - v) * v⁻¹) = (2 * (1 - v)) * v⁻¹ by ring, mul_div_mul_right _ _ (inv_ne_zero hv)]
    have h' : 1 + v ≠ 0 := by rwa [add_comm]
    field_simp
    ring

theorem localCoordAtOne_horizontalNegBaseCoord_mul_conj (g : GluingData) {ζ : ℂ} (h0 : ζ ≠ 0) (h1 : 2 * conj ζ + (g.expNegDepth : ℂ) ^ 2 ≠ 0) :
    localCoordAtOne (g.horizontalNegBaseCoord ζ) * conj ζ = -(g.expNegDepth : ℂ) ^ 2 := by
  have hc : conj ζ ≠ 0 := (map_ne_zero _).2 h0
  have e1 : g.horizontalNegBaseCoord ζ - 1 = -2 * (g.expNegDepth : ℂ) ^ 2 / (2 * conj ζ + (g.expNegDepth : ℂ) ^ 2) := by
    unfold GluingData.horizontalNegBaseCoord; field_simp; ring
  have e2 : g.horizontalNegBaseCoord ζ + 1 = 4 * conj ζ / (2 * conj ζ + (g.expNegDepth : ℂ) ^ 2) := by
    unfold GluingData.horizontalNegBaseCoord; field_simp; ring
  unfold localCoordAtOne; rw [e1, e2]; field_simp; ring

end MonopoleEquations.PiecewiseDepth
