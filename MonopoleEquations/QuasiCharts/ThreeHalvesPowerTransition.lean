import MonopoleEquations.QuasiCharts.LogChartTransition
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace FillingChartTransition
open TubeModelGeometry

def threeHalvesPowerMap (U0 z0 U : ℂ) : ℂ := 2 * (‖U0‖ : ℂ) * z0 * Complex.exp (3 / 2 * Complex.log (U / U0))

def chartTransition (U0 z0 : ℂ) (x y y' : RealFourSpace) : RealFourSpace := WithLp.toLp 2
  ![(threeHalvesPowerMap U0 z0 (evenCoordsToComplex y')).re, x 1 + (y' 1 - y 1), (threeHalvesPowerMap U0 z0 (evenCoordsToComplex y')).im, x 3 + (y' 3 - y 3)]

theorem norm_evenCoordsToComplex_sq_of_fillingGluingMap_eq (k : ℤ) (hk : k = 1 ∨ k = -1) (x y : RealFourSpace) (h : fillingGluingMap (gluingMatrix k) (fillingChartMap k y) = branchedCoverMap x) :
    ‖evenCoordsToComplex x‖ ^ 2 = ‖evenCoordsToComplex y‖ / 4 := by
  have h' := congrArg (fun p : CircleProdCircle × ℂ => ‖p.2‖) h
  rcases hk with rfl | rfl <;>
    simp [fillingGluingMap, fillingChartMap, branchedCoverMap, adaptedChartMap, gluingMatrix, exp_three_mul_mul_I, Complex.exp_neg, Complex.norm_exp_ofReal_mul_I, Circle.norm_coe,
      abs_of_pos (show (0 : ℝ) < invTubeRadius by norm_num [invTubeRadius])] at h' <;>
    · have hr : (0 : ℝ) < invTubeRadius := by norm_num [invTubeRadius]
      field_simp at h'
      linarith

theorem div_mem_slitPlane_and_abs_logRatio_im_lt_of_mem {U0 : ℂ} (hU0 : U0 ≠ 0) {y' : RealFourSpace} (hy' : y' ∈ explicitNeighborhood U0) :
    evenCoordsToComplex y' / U0 ∈ Complex.slitPlane ∧ |(logRatio U0 y').im| < π / 2 ∧ evenCoordsToComplex y' ≠ 0 ∧ evenCoordsToComplex y' / U0 ≠ 0 := by
  obtain ⟨h1, h2⟩ := hy'
  have hre : 0 < (evenCoordsToComplex y' / U0).re := by
    have := Complex.abs_re_le_norm (evenCoordsToComplex y' / U0 - 1)
    rw [Complex.sub_re, Complex.one_re] at this
    have := (abs_le.1 this).1; linarith
  have hq : evenCoordsToComplex y' / U0 ≠ 0 := fun h => by rw [h, Complex.zero_re] at hre; exact lt_irrefl _ hre
  refine ⟨Complex.mem_slitPlane_iff.2 (Or.inl hre), ?_, fun h => hq (by rw [h, zero_div]), hq⟩
  rw [logRatio, Complex.log_im]; exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)

theorem norm_mul_sqrtRatioPhase_eq_exp_log {U0 : ℂ} {y' : RealFourSpace} (hq : evenCoordsToComplex y' / U0 ≠ 0) :
    (‖evenCoordsToComplex y' / U0‖ : ℂ) * sqrtRatioPhase U0 y' = Complex.exp (3 / 2 * Complex.log (evenCoordsToComplex y' / U0)) := by
  have hn : (‖evenCoordsToComplex y' / U0‖ : ℂ) = Complex.exp ↑((logRatio U0 y').re) := by
    rw [← Complex.ofReal_exp, logRatio, Complex.log_re, Real.exp_log (norm_pos_iff.2 hq)]
  rw [hn, sqrtRatioPhase, ← Complex.exp_add]
  congr 1
  conv_rhs => rw [← Complex.re_add_im (Complex.log (evenCoordsToComplex y' / U0))]
  rw [logRatio]; push_cast; ring

theorem modelCoord_logChartToAdaptedChart (hZ : IsRadialChange) (hA : ArgumentFormProperties) (k : ℤ) {U0 z0 : ℂ} (hU0 : U0 ≠ 0)
    (hz : ‖z0‖ ^ 2 = ‖U0‖ / 4) (x y : RealFourSpace) {y' : RealFourSpace} (hy' : y' ∈ explicitNeighborhood U0) :
    modelCoord k z0 (logChartToAdaptedChart k U0 z0 x y y') = chartTransition U0 z0 x y y' ∧ modelCoordinate (z0 * sqrtRatioPhase U0 y') = threeHalvesPowerMap U0 z0 (evenCoordsToComplex y') ∧
      ‖z0 * sqrtRatioPhase U0 y'‖ ^ 2 = ‖evenCoordsToComplex y'‖ / 4 ∧ z0 * sqrtRatioPhase U0 y' ≠ 0 ∧ evenCoordsToComplex (logChartToAdaptedChart k U0 z0 x y y') / z0 = sqrtRatioPhase U0 y' ∧
      Complex.arg (sqrtRatioPhase U0 y') = 3 / 2 * (logRatio U0 y').im ∧ ‖z0 * sqrtRatioPhase U0 y'‖ ≤ 1 / 8 := by
  obtain ⟨hsl, him, hy0, hq⟩ := div_mem_slitPlane_and_abs_logRatio_im_lt_of_mem hU0 hy'
  have hU0n : 0 < ‖U0‖ := norm_pos_iff.2 hU0
  have hz0 : z0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hz; linarith
  have hs2 : ‖z0 * sqrtRatioPhase U0 y'‖ ^ 2 = ‖evenCoordsToComplex y'‖ / 4 := by
    rw [norm_mul, mul_pow, hz, norm_sqrtRatioPhase_sq hq, norm_div]; field_simp
  have hne : z0 * sqrtRatioPhase U0 y' ≠ 0 := mul_ne_zero hz0 (Complex.exp_ne_zero _)
  have hsm : ‖z0 * sqrtRatioPhase U0 y'‖ ≤ 1 / 8 := by
    have := hy'.2
    nlinarith [norm_nonneg (z0 * sqrtRatioPhase U0 y')]
  have hzt : modelCoordinate (z0 * sqrtRatioPhase U0 y') = threeHalvesPowerMap U0 z0 (evenCoordsToComplex y') := by
    rw [modelCoordinate, hZ.radialFactor_eq_of_norm_le _ hne hsm, hs2, threeHalvesPowerMap, ← norm_mul_sqrtRatioPhase_eq_exp_log hq, Complex.real_smul, norm_div]
    push_cast
    have : (‖U0‖ : ℂ) ≠ 0 := by exact_mod_cast hU0n.ne'
    field_simp
    ring
  have hdiv : evenCoordsToComplex (logChartToAdaptedChart k U0 z0 x y y') / z0 = sqrtRatioPhase U0 y' := by
    rw [evenCoordsToComplex_logChartToAdaptedChart, mul_div_cancel_left₀ _ hz0]
  have harg : Complex.arg (sqrtRatioPhase U0 y') = 3 / 2 * (logRatio U0 y').im := by
    have hb := abs_lt.1 him
    rw [← Complex.log_im, sqrtRatioPhase, Complex.log_exp] <;> simp <;> nlinarith [Real.pi_pos]
  have hGv : cutoffArgSubStep (z0 * sqrtRatioPhase U0 y') = 0 := hA.correction_eq_zero_of_norm_le_two _ (by linarith)
  refine ⟨?_, hzt, hs2, hne, hdiv, harg, hsm⟩
  ext i; fin_cases i
  · simp [modelCoord, chartTransition, evenCoordsToComplex_logChartToAdaptedChart, hzt]
  · change (logChartToAdaptedChart k U0 z0 x y y') 1 - 2 * (k : ℝ) / 3 * (Complex.arg (evenCoordsToComplex (logChartToAdaptedChart k U0 z0 x y y') / z0) -
      cutoffArgSubStep (evenCoordsToComplex (logChartToAdaptedChart k U0 z0 x y y'))) = x 1 + (y' 1 - y 1)
    rw [hdiv, harg, evenCoordsToComplex_logChartToAdaptedChart, hGv]
    change x 1 + (y' 1 - y 1) + k * (logRatio U0 y').im - _ = _
    ring
  · simp [modelCoord, chartTransition, evenCoordsToComplex_logChartToAdaptedChart, hzt]
  · simp [modelCoord, chartTransition, logChartToAdaptedChart]

end FillingChartTransition
end MonopoleEquations
