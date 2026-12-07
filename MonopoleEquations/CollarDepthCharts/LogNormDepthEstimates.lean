import MonopoleEquations.CollarDepthCharts.DepthAndGeometricChartDefs
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Metric Filter FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.DepthFunction
open MonopoleEquations.BubbleGluing

theorem smoothRamp_le_max (a s : ℝ) : smoothRamp a s ≤ max s 0 := by
  unfold smoothRamp
  have h0 := Real.smoothTransition.nonneg (s - a)
  have h1 := Real.smoothTransition.le_one (s - a)
  rcases le_total 0 s with hs | hs
  · have : s * smoothStep (s - a) ≤ s * 1 := mul_le_mul_of_nonneg_left h1 hs
    linarith [le_max_left s 0]
  · have : s * smoothStep (s - a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs h0
    linarith [le_max_right s 0]

theorem smoothRamp_nonneg (a s : ℝ) (ha : 0 ≤ a) : 0 ≤ smoothRamp a s := by
  unfold smoothRamp smoothStep
  rcases le_total s a with hs | hs
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; simp
  · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)

theorem smoothRamp_eq_of_add_one_le (a s : ℝ) (h : a + 1 ≤ s) : smoothRamp a s = s := by
  unfold smoothRamp smoothStep; rw [Real.smoothTransition.one_of_one_le (by linarith)]; simp

theorem rampedDepthCorrection_eq_of_not_isVertical (a : ℝ) (D : TubeFace) (hD : isVertical D = false) (w : ℂ) : rampedDepthCorrection a D w = -smoothRamp a (2 * logNorm w) / 2 := by
  simp [rampedDepthCorrection, endDepth, hD]

theorem faceMultiplicity_eq_one_of_not_isVertical (D : TubeFace) (hD : isVertical D = false) : faceMultiplicity D = 1 := by simp [faceMultiplicity, hD]

theorem neg_smoothRamp_two_mul_div_two_add_max_le (a : ℝ) (ha : 0 ≤ a) (t : ℝ) : -smoothRamp a (2 * t) / 2 + max t 0 ≤ (a + 1) / 2 := by
  by_cases h : a + 1 ≤ 2 * t
  · rw [smoothRamp_eq_of_add_one_le a _ h, max_eq_left (by linarith)]; linarith
  · have := smoothRamp_nonneg a (2 * t) ha
    have : max t 0 ≤ (a + 1) / 2 := max_le (by linarith) (by linarith)
    linarith

theorem smoothRamp_sub_smoothRamp_le (a b s : ℝ) (hb : 0 ≤ b) : smoothRamp a s - smoothRamp b s ≤ b + 1 := by
  by_cases h : b + 1 ≤ s
  · rw [smoothRamp_eq_of_add_one_le b s h]; have := smoothRamp_le_max a s; rw [max_eq_left (by linarith)] at this; linarith
  · have := smoothRamp_le_max a s; have := smoothRamp_nonneg b s hb
    have : max s 0 ≤ b + 1 := max_le (by linarith) (by linarith)
    linarith

theorem tubeLogWeight_le_add (D : TubeFace) (hD : isVertical D = false) (p : ComplexTwoSpace) (a b : ℝ) (hb : 0 ≤ b) :
    tubeLogWeight b D p ≤ tubeLogWeight a D p + (b + 1) / 2 := by
  simp only [tubeLogWeight, faceMultiplicity_eq_one_of_not_isVertical D hD, rampedDepthCorrection_eq_of_not_isVertical _ D hD, one_mul]
  have := smoothRamp_sub_smoothRamp_le a b (2 * logNorm p.2) hb
  linarith

theorem logNorm_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a * b) = logNorm a + logNorm b := by
  simp only [logNorm, norm_mul]; exact Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)

theorem logNorm_div {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a / b) = logNorm a - logNorm b := by
  simp only [logNorm, norm_div]; exact Real.log_div (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb)

theorem logNorm_expNegDepth (g : GluingData) : logNorm (g.expNegDepth : ℂ) = -g.depth := by
  simp [logNorm, GluingData.expNegDepth, Complex.norm_exp]

theorem logNorm_exp (z : ℂ) : logNorm (exp z) = z.re := by
  simp [logNorm, Complex.norm_exp]

theorem logNorm_expChart_fst (x : RealFourSpace) : logNorm (expChart x).1 = x 0 := by
  simp [expChart, logNorm_exp, realFourSpaceToComplexPair]

theorem log_max_one_norm_eq_max_logNorm (w : ℂ) : Real.log (max 1 ‖w‖) = max (logNorm w) 0 := by
  by_cases h : ‖w‖ ≤ 1
  · rw [max_eq_left h, Real.log_one, max_eq_right]
    exact Real.log_nonpos (norm_nonneg _) h
  · push_neg at h
    rw [max_eq_right h.le, max_eq_left]; rfl
    exact (Real.log_pos h).le

theorem neg_mul_lt_logNorm_of_neg_one_lt_scaledLogNorm_add (g : GluingData) (hL : 0 < g.depth) (t : ℂ) (c : ℝ) (h : -1 < g.scaledLogNorm t + c) :
    -(c + 1) * (g.depth / 1000) < logNorm t := by
  have hr : 0 < g.depth / 1000 := by positivity
  have h2 : -(c + 1) < logNorm t / (g.depth / 1000) := by simp only [GluingData.scaledLogNorm, GluingData.heightUnit] at h; linarith
  rwa [lt_div_iff₀ hr] at h2

theorem logNorm_lt_mul_of_neg_one_lt_sub_scaledLogNorm (g : GluingData) (hL : 0 < g.depth) (t : ℂ) (c : ℝ) (h : -1 < c - g.scaledLogNorm t) :
    logNorm t < (c + 1) * (g.depth / 1000) := by
  have hr : 0 < g.depth / 1000 := by positivity
  have h2 : logNorm t / (g.depth / 1000) < c + 1 := by simp only [GluingData.scaledLogNorm, GluingData.heightUnit] at h; linarith
  rwa [div_lt_iff₀ hr] at h2

end MonopoleEquations.DepthFunction
