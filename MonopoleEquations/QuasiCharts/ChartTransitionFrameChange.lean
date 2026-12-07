import MonopoleEquations.QuasiCharts.ChartTransitionSmoothness
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace FillingChartTransition
open TubeModelGeometry

theorem scaledModelFrame_apply (l ε : ℝ) (p d : RealFourSpace) : scaledModelFrame l ε p d = WithLp.toLp 2 ![Real.exp (-logConformalFactor (evenCoordsToComplex p)) * d 0,
    (l * coshReWeight (evenCoordsToComplex p))⁻¹ * d 1, Real.exp (-logConformalFactor (evenCoordsToComplex p)) * d 2, (ε * coshImWeight (evenCoordsToComplex p))⁻¹ * d 3] := by
  ext i; fin_cases i <;> simp [scaledModelFrame]

theorem fillingFrame_apply (l ε : ℝ) (y v : RealFourSpace) :
    fillingFrame l ε y v = WithLp.toLp 2 ![2 / 3 * v 0, l⁻¹ * v 1, 2 / 3 * v 2, ε⁻¹ * v 3] := by
  ext i; fin_cases i <;> simp [fillingFrame]

theorem coframe_scaledModelFrame_apply {l ε : ℝ} (hl : l ≠ 0) (hε : ε ≠ 0) (hwS : (scaledModelFrame l ε).IsSmoothOn adaptedDomain) {p : RealFourSpace} (hp : p ∈ adaptedDomain)
    (hP : coshReWeight (evenCoordsToComplex p) = 1) (hQ : coshImWeight (evenCoordsToComplex p) = 1) (u : RealFourSpace) :
    (scaledModelFrame l ε).coframe p u = WithLp.toLp 2 ![Real.exp (logConformalFactor (evenCoordsToComplex p)) * u 0, l * u 1, Real.exp (logConformalFactor (evenCoordsToComplex p)) * u 2,
      ε * u 3] := by
  have h : scaledModelFrame l ε p (WithLp.toLp 2 ![Real.exp (logConformalFactor (evenCoordsToComplex p)) * u 0, l * u 1, Real.exp (logConformalFactor (evenCoordsToComplex p)) * u 2,
      ε * u 3]) = u := by
    rw [scaledModelFrame_apply]; ext i; fin_cases i
    · simp [← mul_assoc, ← Real.exp_add]
    · simp [hP]; field_simp
    · simp [← mul_assoc, ← Real.exp_add]
    · simp [hQ]; field_simp
  conv_lhs => rw [← h]
  exact hwS.coframe_apply_frame hp _

theorem isOrientedOrthogonalNormalizingIf_frameChange (hFA : AdaptedChartFrameProperties) (hZ : IsRadialChange) (hA : ArgumentFormProperties) (hM : IsModelMetric) (k : ℤ) {U0 z0 : ℂ}
    (hU0 : U0 ≠ 0) (hz : ‖z0‖ ^ 2 = ‖U0‖ / 4) (x y : RealFourSpace) (l ε : ℝ) (hl : 0 < l) (hε : 0 < ε) {y' : RealFourSpace}
    (hy' : y' ∈ explicitNeighborhood U0) : IsOrientedOrthogonalNormalizingIf (frameChange (fillingFrame l ε) (adaptedFrame k l ε) (logChartToAdaptedChart k U0 z0 x y) y') False := by
  obtain ⟨hsl, him, hy0, hq⟩ := div_mem_slitPlane_and_abs_logRatio_im_lt_of_mem hU0 hy'
  obtain ⟨hPG, hzt, hs2, hne, hdiv, harg, hsm⟩ := modelCoord_logChartToAdaptedChart hZ hA k hU0 hz x y hy'
  set p := logChartToAdaptedChart k U0 z0 x y y' with hp_def
  have hpUA : p ∈ adaptedDomain := by show evenCoordsToComplex p ≠ 0; rw [evenCoordsToComplex_logChartToAdaptedChart]; exact hne
  have hslit : evenCoordsToComplex p / z0 ∈ Complex.slitPlane := by
    rw [hdiv, Complex.mem_slitPlane_iff_arg]
    refine ⟨?_, Complex.exp_ne_zero _⟩
    rw [harg]; intro h; have := abs_lt.1 him; nlinarith [Real.pi_pos]
  obtain ⟨hFA1, -, -, -, -, hFA2⟩ := hFA k
  obtain ⟨hPsi_smooth, -⟩ := (hFA1 p hpUA).2.2 z0 hslit
  obtain ⟨heA, -, hwS, -, hrest⟩ := hFA2 l ε hl hε
  have hcg1 : frameChange (adaptedFrame k l ε) (scaledModelFrame l ε) (modelCoord k z0) p = 1 := ((hrest p hpUA).2.1 z0 hslit).2
  have hPsiD : DifferentiableAt ℝ (modelCoord k z0) p := hPsi_smooth.self_of_nhds.differentiableAt (by simp)
  have hφD : DifferentiableAt ℝ (logChartToAdaptedChart k U0 z0 x y) y' :=
    ((contDiffOn_logChartToAdaptedChart k hU0 z0 x y).contDiffAt ((isOpen_explicitNeighborhood U0).mem_nhds hy')).differentiableAt (by simp)
  have hev : modelCoord k z0 ∘ logChartToAdaptedChart k U0 z0 x y =ᶠ[𝓝 y'] chartTransition U0 z0 x y :=
    Filter.eventually_of_mem ((isOpen_explicitNeighborhood U0).mem_nhds hy') fun y'' h => (modelCoord_logChartToAdaptedChart hZ hA k hU0 hz x y h).1
  have hchain : ∀ w, fderiv ℝ (modelCoord k z0) p (fderiv ℝ (logChartToAdaptedChart k U0 z0 x y) y' w) =
      fderiv ℝ (chartTransition U0 z0 x y) y' w := by
    intro w; rw [← hev.fderiv_eq, fderiv_comp y' hPsiD hφD]; rfl
  have hco : ∀ u, (adaptedFrame k l ε).coframe p u = (scaledModelFrame l ε).coframe (modelCoord k z0 p) (fderiv ℝ (modelCoord k z0) p u) := by
    intro u
    have h1 := heA.frame_apply_coframe hpUA u
    have h2 := congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L ((adaptedFrame k l ε).coframe p u)) hcg1
    simp only [frameChange, ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply, h1] at h2
    exact h2.symm
  have hw : evenCoordsToComplex (chartTransition U0 z0 x y y') = threeHalvesPowerMap U0 z0 (evenCoordsToComplex y') := by apply Complex.ext <;> rfl
  set s := ‖z0 * sqrtRatioPhase U0 y'‖ with hs_def
  have hs0 : 0 < s := norm_pos_iff.2 hne
  have hwn : ‖threeHalvesPowerMap U0 z0 (evenCoordsToComplex y')‖ = 8 * s ^ 3 := by
    rw [← hzt, modelCoordinate, hZ.radialFactor_eq_of_norm_le _ hne hsm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; ring
  obtain ⟨hP, hQ, hsg⟩ := hM.eq_of_norm_le_half (threeHalvesPowerMap U0 z0 (evenCoordsToComplex y')) (by rw [hwn]; nlinarith)
  have hGUA : chartTransition U0 z0 x y y' ∈ adaptedDomain := by
    show evenCoordsToComplex _ ≠ 0; rw [hw, ← hzt]; exact (hZ.smooth_of_ne_zero _ hne).2.2.2.2.1
  set c : ℂ := ((Real.exp (logConformalFactor (threeHalvesPowerMap U0 z0 (evenCoordsToComplex y'))) * (2 / 3) : ℝ) : ℂ) * (threeHalvesPowerMap U0 z0 (evenCoordsToComplex y') * (3 / 2) / evenCoordsToComplex y')
  have hO : ∀ v, frameChange (fillingFrame l ε) (adaptedFrame k l ε) (logChartToAdaptedChart k U0 z0 x y) y' v =
      WithLp.toLp 2 ![(c * evenCoordsToComplex v).re, v 1, (c * evenCoordsToComplex v).im, v 3] := by
    intro v
    simp only [frameChange, ContinuousLinearMap.comp_apply]
    rw [hco, hchain, hPG, coframe_scaledModelFrame_apply hl.ne' hε.ne' hwS hGUA (by rw [hw]; exact hP) (by rw [hw]; exact hQ),
      fderiv_chartTransition_apply hU0 x y hy', fillingFrame_apply, hw]
    ext i; fin_cases i
    · simp [c, evenCoordsToComplex, Complex.exp_ofReal_re, Complex.exp_ofReal_im]; ring
    · simp; field_simp
    · simp [c, evenCoordsToComplex, Complex.exp_ofReal_re, Complex.exp_ofReal_im]; ring
    · simp; field_simp
  refine isOrientedOrthogonalNormalizingIf_of_norm_eq_one _ c ?_ hO
  have hU : ‖evenCoordsToComplex y'‖ = 4 * s ^ 2 := by rw [hs2]; ring
  have hlog : Real.exp (logConformalFactor (threeHalvesPowerMap U0 z0 (evenCoordsToComplex y'))) = (2 * s)⁻¹ := by
    rw [hsg, hwn, show 8 * s ^ 3 = (2 * s) ^ 3 by ring, Real.log_pow, ← Real.exp_log (by positivity : 0 < 2 * s)]
    rw [Real.log_exp, ← Real.exp_neg]; congr 1; push_cast; ring
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hlog, norm_div, norm_mul, hwn, hU]
  simp
  field_simp
  ring

end FillingChartTransition
end MonopoleEquations
