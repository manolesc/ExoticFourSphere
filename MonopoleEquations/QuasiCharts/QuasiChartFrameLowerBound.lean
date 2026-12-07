import MonopoleEquations.QuasiCharts.QuasiChartFrameUniformBounds
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace QuasiChartConstruction
open TubeModelGeometry

theorem cosh_le_exp_abs_sub_mul_cosh (a b : ℝ) : Real.cosh b ≤ Real.exp |b - a| * Real.cosh a := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp b ≤ Real.exp a * Real.exp |b - a| := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [le_abs_self (b - a)])
  have h2 : Real.exp (-b) ≤ Real.exp (-a) * Real.exp |b - a| := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [neg_abs_le (b - a)])
  nlinarith [Real.exp_pos |b - a|]

theorem cosh_le_exp_one_mul_cosh (a b : ℝ) (h : |b - a| ≤ 1 ∨ |b| ≤ 1) : Real.cosh b ≤ Real.exp 1 * Real.cosh a := by
  rcases h with h | h
  · exact (cosh_le_exp_abs_sub_mul_cosh a b).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h)
      (Real.cosh_pos a).le)
  · have := cosh_le_exp_abs_sub_mul_cosh 0 b
    rw [sub_zero, Real.cosh_zero, mul_one] at this
    have h1 := Real.exp_le_exp.2 h
    have h2 := Real.one_le_cosh a
    nlinarith [Real.exp_pos 1]

theorem norm_modelCoordinate_le (hZ : IsRadialChange) {w : ℂ} (hw : w ≠ 0) : ‖modelCoordinate w‖ ≤ ‖w‖ := by
  obtain ⟨-, -, h0, h1, -⟩ := hZ.smooth_of_ne_zero w hw
  show ‖radialFactor w • w‖ ≤ ‖w‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]
  nlinarith [norm_nonneg w]

theorem cosh_modelCoordinate_le_exp_one_mul (hZ : IsRadialChange) {w z : ℂ} (hw : w ≠ 0) (hwz : ‖w - z‖ ≤ 1) :
    Real.cosh (modelCoordinate w).re ≤ Real.exp 1 * Real.cosh z.re ∧ Real.cosh (modelCoordinate w).im ≤ Real.exp 1 * Real.cosh z.im := by
  by_cases h : 1 / 4 ≤ ‖w‖
  · rw [hZ.eq_self_of_le_norm w h]
    have h1 : |w.re - z.re| ≤ 1 := by
      rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans hwz
    have h2 : |w.im - z.im| ≤ 1 := by
      rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans hwz
    exact ⟨cosh_le_exp_one_mul_cosh _ _ (Or.inl h1), cosh_le_exp_one_mul_cosh _ _ (Or.inl h2)⟩
  · have h3 := norm_modelCoordinate_le hZ hw
    have h4 : ‖modelCoordinate w‖ ≤ 1 := by linarith
    exact ⟨cosh_le_exp_one_mul_cosh _ _ (Or.inr ((Complex.abs_re_le_norm _).trans h4)),
      cosh_le_exp_one_mul_cosh _ _ (Or.inr ((Complex.abs_im_le_norm _).trans h4))⟩

theorem sq_norm_eq_sq_norm_evenCoordsToComplexCLM_add (u : RealFourSpace) : ‖u‖ ^ 2 = ‖evenCoordsToComplexCLM u‖ ^ 2 + u 1 ^ 2 + u 3 ^ 2 := by
  rw [norm_sq_realFourSpace, complex_norm_sq_eq_re_sq_add_im_sq]; simp; ring

theorem exists_pos_mul_norm_le_norm_quasiChartFrame_apply (hZ : IsRadialChange) (hM : IsModelMetric) (K : ℝ) : ∃ c > 0, ∀ z : ℂ, invTubeRadius / 4 ≤ ‖z‖ → ∀ ξ : RealFourSpace, ‖ξ‖ < 1 →
    ∀ v, c * ‖v‖ ≤ ‖quasiChartFrame K z ξ v‖ := by
  obtain ⟨C1, hC1⟩ := hZ.bounded_iteratedFDeriv_sub_id 1
  obtain ⟨c0, hc0, hlow⟩ := hZ.exists_lower_bound
  obtain ⟨C0, hC0⟩ := hM.norm_iteratedFDeriv_le_of_le_norm c0 0 hc0
  have hr0 := quasiChartRadius_pos K
  have hr1 := quasiChartRadius_le_one K
  have hr := quasiChartRadius_le_invTubeRadius_div K
  have hW : ∀ w : ℂ, invTubeRadius / 10 ≤ ‖w‖ → ‖fderiv ℝ modelCoordinate w‖ ≤ C1 + 1 := by
    intro w hw
    have hw0 : w ≠ 0 := by intro h; rw [h] at hw; simp at hw; unfold invTubeRadius at hw; linarith
    have hd : DifferentiableAt ℝ modelCoordinate w := (contDiffAt_modelCoordinate hZ hw0).differentiableAt (by simp)
    have := hC1 w hw
    rw [norm_iteratedFDeriv_one, (show HasFDerivAt (fun w => modelCoordinate w - w) _ w from hd.hasFDerivAt.sub (hasFDerivAt_id w)).fderiv] at this
    have h2 := norm_sub_norm_le (fderiv ℝ modelCoordinate w) (ContinuousLinearMap.id ℝ ℂ)
    have h3 := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℂ)
    linarith
  have hs : ∀ w : ℂ, invTubeRadius / 10 ≤ ‖w‖ → logConformalFactor (modelCoordinate w) ≤ C0 := by
    intro w hw
    have := (hC0 (modelCoordinate w) (hlow w hw).1).1
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  have hC1p : 0 < C1 + 1 := by
    have := hC1 ((invTubeRadius / 10 : ℝ) : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by unfold invTubeRadius; norm_num)])
    linarith [norm_nonneg (iteratedFDeriv ℝ 1 (fun w => modelCoordinate w - w) ((invTubeRadius / 10 : ℝ) : ℂ))]
  set c := min (Real.exp (-1)) (Real.exp (-C0) / (C1 + 1)) with hc
  have hcpos : 0 < c := lt_min (Real.exp_pos _) (div_pos (Real.exp_pos _) hC1p)
  refine ⟨c, hcpos, fun z hz ξ hξ v => ?_⟩
  set w := quasiChartPlaneCoord K z ξ with hwdef
  have hwn : invTubeRadius / 10 ≤ ‖w‖ := by
    have := sub_quasiChartRadius_le_norm_quasiChartPlaneCoord K z hξ; unfold invTubeRadius at *; linarith
  have hw0 : w ≠ 0 := by intro h; rw [h] at hwn; simp at hwn; unfold invTubeRadius at hwn; linarith
  have hWi : (fderiv ℝ modelCoordinate w).IsInvertible := isInvertible_of_det_ne_zero (hZ.smooth_of_ne_zero _ hw0).2.2.2.2.2.ne'
  have hwz : ‖w - z‖ ≤ 1 := by
    have := norm_quasiChartPlaneCoord_sub_le K z ξ; nlinarith [norm_nonneg ξ]
  obtain ⟨hch1, hch3⟩ := cosh_modelCoordinate_le_exp_one_mul hZ hw0 hwz
  have hP := (hM.cosh_bounds (modelCoordinate w)).2.1
  have hP1 := (hM.cosh_bounds (modelCoordinate w)).1
  have hQ := (hM.cosh_bounds (modelCoordinate w)).2.2.2.2.1
  have hQ1 := (hM.cosh_bounds (modelCoordinate w)).2.2.2.1
  have hpl : c * ‖evenCoordsToComplexCLM v‖ ≤ ‖evenCoordsToComplexCLM (quasiChartFrame K z ξ v)‖ := by
    rw [evenCoordsToComplexCLM_quasiChartFrame, norm_smul, Real.norm_eq_abs]
    have e1 : ‖evenCoordsToComplexCLM v‖ ≤ (C1 + 1) * ‖(fderiv ℝ modelCoordinate w).inverse (evenCoordsToComplexCLM v)‖ := by
      calc ‖evenCoordsToComplexCLM v‖ = ‖fderiv ℝ modelCoordinate w ((fderiv ℝ modelCoordinate w).inverse (evenCoordsToComplexCLM v))‖ := by rw [apply_inverse_of_isInvertible hWi]
        _ ≤ ‖fderiv ℝ modelCoordinate w‖ * ‖(fderiv ℝ modelCoordinate w).inverse (evenCoordsToComplexCLM v)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right (hW w hwn) (norm_nonneg _)
    have e2 : Real.exp (-C0) ≤ |(quasiChartRadius K)⁻¹ * Real.exp (-logConformalFactor (modelCoordinate w))| := by
      rw [abs_of_pos (mul_pos (inv_pos.2 hr0) (Real.exp_pos _))]
      have : Real.exp (-C0) ≤ Real.exp (-logConformalFactor (modelCoordinate w)) := Real.exp_le_exp.2 (by linarith [hs w hwn])
      have : 1 ≤ (quasiChartRadius K)⁻¹ := one_le_inv₀ hr0 |>.2 hr1
      nlinarith [Real.exp_pos (-logConformalFactor (modelCoordinate w))]
    have e3 : c ≤ Real.exp (-C0) / (C1 + 1) := min_le_right _ _
    calc c * ‖evenCoordsToComplexCLM v‖ ≤ Real.exp (-C0) / (C1 + 1) * ((C1 + 1) * ‖(fderiv ℝ modelCoordinate w).inverse (evenCoordsToComplexCLM v)‖) :=
          mul_le_mul e3 e1 (norm_nonneg _) (by positivity)
      _ = Real.exp (-C0) * ‖(fderiv ℝ modelCoordinate w).inverse (evenCoordsToComplexCLM v)‖ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right e2 (norm_nonneg _)
  have hc1 : c ≤ Real.exp (-1) := min_le_left _ _
  have hα : ∀ (a p : ℝ), 1 ≤ p → p ≤ Real.exp 1 * Real.cosh a → c ≤ Real.cosh a / (quasiChartRadius K * p) := by
    intro a p hp hpa
    rw [le_div_iff₀ (by positivity)]
    have : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have hca := Real.cosh_pos a
    calc c * (quasiChartRadius K * p) ≤ Real.exp (-1) * (1 * (Real.exp 1 * Real.cosh a)) :=
          mul_le_mul hc1 (mul_le_mul hr1 hpa (by linarith) zero_le_one) (by positivity) (by positivity)
      _ = Real.cosh a := by rw [one_mul, ← mul_assoc, this, one_mul]
  have h1 : (quasiChartFrame K z ξ v) 1 = Real.cosh z.re / (quasiChartRadius K * coshReWeight (modelCoordinate w)) * v 1 := by simp [quasiChartFrame, hwdef]
  have h3 : (quasiChartFrame K z ξ v) 3 = Real.cosh z.im / (quasiChartRadius K * coshImWeight (modelCoordinate w)) * v 3 := by simp [quasiChartFrame, hwdef]
  have ha1 := hα z.re _ hP1 (hP.trans hch1)
  have ha3 := hα z.im _ hQ1 (hQ.trans hch3)
  have hsq : (c * ‖v‖) ^ 2 ≤ ‖quasiChartFrame K z ξ v‖ ^ 2 := by
    rw [mul_pow, sq_norm_eq_sq_norm_evenCoordsToComplexCLM_add v, sq_norm_eq_sq_norm_evenCoordsToComplexCLM_add (quasiChartFrame K z ξ v), h1, h3]
    have q1 : (c * ‖evenCoordsToComplexCLM v‖) ^ 2 ≤ ‖evenCoordsToComplexCLM (quasiChartFrame K z ξ v)‖ ^ 2 := pow_le_pow_left₀ (by positivity) hpl 2
    have q2 : c ^ 2 * v 1 ^ 2 ≤ (Real.cosh z.re / (quasiChartRadius K * coshReWeight (modelCoordinate w)) * v 1) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hcpos.le ha1 2) (sq_nonneg _)
    have q3 : c ^ 2 * v 3 ^ 2 ≤ (Real.cosh z.im / (quasiChartRadius K * coshImWeight (modelCoordinate w)) * v 3) ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hcpos.le ha3 2) (sq_nonneg _)
    rw [mul_pow] at q1
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by norm_num)).1 hsq

end QuasiChartConstruction
end MonopoleEquations
