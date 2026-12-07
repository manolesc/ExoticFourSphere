import MonopoleEquations.NeckMetricEstimates.ScaledChartCoframeNormBounds
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledChartComparisonBounds
open HolomorphicMapRealForm BubbleGluing

theorem height_eq_neg_piLpProj : BubblingData.height = ⇑(-(piLpProj ℝ (0 : Fin 4))) := by funext y; simp [BubblingData.height]

theorem differentiableAt_localChart_and_bounds {κ A CB r : ℝ} (hS : UniformScaledChartBounds κ A CB r) (hr : 0 < r) (hr4 : r ≤ 1 / 4) (I : AdmissibleChart κ A CB r)
    {ξ : RealFourSpace} (hξ : ξ ∈ ball (0 : RealFourSpace) 1) :
    DifferentiableAt ℝ I.1.localChart ξ ∧ (fderiv ℝ I.1.localChart ξ).IsInvertible ∧ (realFourSpaceToComplexPair (I.1.localChart ξ)).2 ∈ ball (0 : ℂ) 1 ∧
      1 < I.1.centerHeight ∧ 1 < BubblingData.height (I.1.localChart ξ) ∧ r / 2 ≤ I.1.scale * I.1.centerHeight / BubblingData.height (I.1.localChart ξ) ∧
      ∀ y, |fderiv ℝ I.1.localChart ξ y 0| ≤ 1 / 10 ^ 6 * BubblingData.height (I.1.localChart ξ) * ‖y‖ := by
  obtain ⟨hφ0, hφl, -, -, hall⟩ := hS.1 I
  have hd : DifferentiableAt ℝ I.1.localChart ξ :=
    (hφl.contDiffAt (isOpen_ball.mem_nhds hξ)).differentiableAt (by simp)
  obtain ⟨hrat, hinv, hη, hPt, hLam⟩ := hall ξ hξ
  have hr' : I.1.scale = r := I.2.numericalHypotheses_and_params_eq.2.2.2
  have ha0e : I.1.centerHeight = BubblingData.height (I.1.localChart 0) := by
    show BubblingData.height I.1.center = _
    rw [← hφ0]; exact height_baseMapLift _ _
  have ha0 : 1 < I.1.centerHeight := by
    rw [ha0e]; exact ((hall 0 (mem_ball_self one_pos)).2.2.2.1 I.1.initialParameter I.2.time_mem_window).2.2.2.1
  have hahx : 1 < BubblingData.height (I.1.localChart ξ) := (hPt I.1.initialParameter I.2.time_mem_window).2.2.2.1
  have hax : BubblingData.height (I.1.chartMap ξ) = BubblingData.height (I.1.localChart ξ) := height_baseMapLift _ _
  refine ⟨hd, hinv, hη, ha0, hahx, ?_, ?_⟩
  · rw [hax] at hrat
    have h1 : BubblingData.height (I.1.localChart ξ) / I.1.centerHeight ≤ 1 + 2 * r := by linarith [(abs_le.1 hrat).2]
    rw [div_le_iff₀ (by linarith)] at h1
    rw [le_div_iff₀ (by linarith), hr']
    have h2 : BubblingData.height (I.1.localChart ξ) ≤ 2 * I.1.centerHeight := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hr.le]
  · obtain ⟨-, hn, -⟩ := hLam 0
    have e : I.1.bubblingData.logScales I.1.exponent 0 ∘ I.1.chartMap = fun ξ => Real.log (BubblingData.height (I.1.localChart ξ)) := by
      funext y; simp [BubblingData.logScales, ScaledChart.chartMap, height_baseMapLift]
    have hg : HasFDerivAt (fun ξ => BubblingData.height (I.1.localChart ξ)) ((-(piLpProj ℝ (0 : Fin 4))).comp (fderiv ℝ I.1.localChart ξ)) ξ := by
      have h0 : HasFDerivAt BubblingData.height (-(piLpProj ℝ (0 : Fin 4))) (I.1.localChart ξ) := by
        rw [height_eq_neg_piLpProj]; exact (-(piLpProj ℝ (0 : Fin 4))).hasFDerivAt
      exact h0.comp ξ hd.hasFDerivAt
    have hl := hg.log (by linarith)
    rw [e, hl.fderiv] at hn
    intro y
    have h2 := ((ContinuousLinearMap.le_opNorm _ y).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg y)))
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, piLpProj_apply,
      smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs, abs_neg] at h2
    rw [abs_of_pos (by linarith : (0 : ℝ) < BubblingData.height (I.1.localChart ξ))] at h2
    have hp : (0 : ℝ) < BubblingData.height (I.1.localChart ξ) := by linarith
    rw [inv_mul_le_iff₀ hp] at h2
    linarith

theorem inv_mul_le_add_of_le_add_sq {N a b ah U t r CB q0 K : ℝ} (hah : 0 < ah) (hr : 0 < r) (hq0 : 0 < q0)
    (key : N ≤ 2 / q0 ^ 2 * ((a / ah) ^ 2 + (b / ah) ^ 2) + (4 * K ^ 2 + 1) * t ^ 2) (hU : -CB ≤ U) :
    1 / (4 / q0 ^ 2 + (4 * K ^ 2 + 1) * Real.exp CB / r ^ 2) * N ≤
      ((-a) ^ 2 + (-b) ^ 2) / 2 / ah ^ 2 + Real.exp U * (|r| * t) ^ 2 := by
  have hM : 0 < 4 / q0 ^ 2 + (4 * K ^ 2 + 1) * Real.exp CB / r ^ 2 := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hM]
  set P := (a / ah) ^ 2 + (b / ah) ^ 2
  have hP : 0 ≤ P := by positivity
  have e1 : ((-a) ^ 2 + (-b) ^ 2) / 2 / ah ^ 2 = P / 2 := by
    simp only [P, neg_sq, div_pow]; field_simp
  have e2 : (|r| * t) ^ 2 = r ^ 2 * t ^ 2 := by rw [mul_pow, sq_abs]
  rw [e1, e2]
  have hexp : 1 ≤ Real.exp CB * Real.exp U := by
    rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
  have hT : 0 ≤ t ^ 2 := sq_nonneg t
  have h1 : (4 * K ^ 2 + 1) * t ^ 2 ≤ (4 * K ^ 2 + 1) * Real.exp CB / r ^ 2 * (Real.exp U * (r ^ 2 * t ^ 2)) := by
    have e : (4 * K ^ 2 + 1) * Real.exp CB / r ^ 2 * (Real.exp U * (r ^ 2 * t ^ 2)) =
        (4 * K ^ 2 + 1) * t ^ 2 * (Real.exp CB * Real.exp U) := by field_simp
    rw [e]; exact le_mul_of_one_le_right (by positivity) hexp
  have h2 : 2 / q0 ^ 2 * P = 4 / q0 ^ 2 * (P / 2) := by ring
  have h3 : 0 ≤ 4 / q0 ^ 2 * (Real.exp U * (r ^ 2 * t ^ 2)) := by positivity
  have h4 : 0 ≤ (4 * K ^ 2 + 1) * Real.exp CB / r ^ 2 * (P / 2) := by positivity
  nlinarith

theorem exists_pos_mul_sq_le_comparisonForm {κ A CB r : ℝ} (hS : UniformScaledChartBounds κ A CB r) (hT : UniformScaledCoframeBounds κ A CB r) (hr : 0 < r) (hr4 : r ≤ 1 / 4)
    (hCB : 1 ≤ CB) : ∃ c'' > 0, ∀ I : AdmissibleChart κ A CB r, ∀ z ∈ I.1.domain, ∀ v,
      c'' * ‖v‖ ^ 2 ≤ (I.1.baseChartData z.1).comparisonForm I.1.exponent 0 (I.1.localChart z.2) (I.1.scaling v) := by
  obtain ⟨-, hη, -, ⟨c, hc, hlow⟩, -⟩ := hT
  obtain ⟨Cη, hCη0, hCη⟩ := InvertibleOperatorSmoothness.exists_norm_le hη
  set q0 := r / 2
  set K := 1 / 10 ^ 6 * CB / q0 + Cη * CB
  have hq0 : 0 < q0 := by positivity
  refine ⟨1 / (4 / q0 ^ 2 + (4 * K ^ 2 + 1) * Real.exp CB / r ^ 2), by positivity, ?_⟩
  rintro I ⟨σ, ξ⟩ ⟨hσ, hξ⟩ v
  obtain ⟨hd, hinv, hηb, ha0, hahx, hq, hF0⟩ := differentiableAt_localChart_and_bounds hS hr hr4 I hξ
  have hr' : I.1.scale = r := I.2.numericalHypotheses_and_params_eq.2.2.2
  have hr0 : I.1.scale ≠ 0 := by rw [hr']; exact hr.ne'
  have ha0' : I.1.centerHeight ≠ 0 := by linarith
  have hEinv : (I.1.scaledWidthShiftedCoframe (σ, ξ)).IsInvertible :=
    InvertibleOperatorSmoothness.isInvertible_of_injective (InvertibleOperatorSmoothness.injective_of_lower_bound hc fun v => (hlow I (σ, ξ) ⟨hσ, hξ⟩ v).2)
  have hE1 := ScaledCuspChart.scaledWidthShiftedCoframe_complexInlCLM I.1 hr0 ha0' (z := (σ, ξ)) hd
  have hE2 := ScaledCuspChart.secondComplexCoord_scaledWidthShiftedCoframe I.1 hr0 (z := (σ, ξ)) hd
  have hEn : ‖I.1.scaledWidthShiftedCoframe (σ, ξ)‖ ≤ Cη := hCη I (σ, ξ) ⟨hσ, hξ⟩
  have hDz := I.2.baseChart.norm_le_fderiv_coord σ hσ _ hηb
  have hF1 := ScaledCuspChart.fderiv_localChart_complexInlCLM I.1 hd
  have key := sq_norm_le_of_coframe_bounds hEinv hE1 hE2 hEn hDz hF1 hF0 (by linarith) hq hq0 (by norm_num) hCη0 v
  have hTT : ∀ v, I.1.scaling (I.1.scalingInv v) = v := fun v => by
    rw [ScaledCuspChart.scaling_eq_diagonalCLM, ScaledCuspChart.scalingInv_eq_diagonalCLM]; exact diagonalCLM_apply_diagonalCLM_inv (mul_ne_zero hr0 ha0') hr0 v
  have hTi : Function.Injective I.1.scaling := by rw [ScaledCuspChart.scaling_eq_diagonalCLM]; exact diagonalCLM_injective (mul_ne_zero hr0 ha0') hr0
  have hid := (isInvertible_and_inverse_comp_of_eq_comp hTT hTi hEinv hinv (ScaledCuspChart.scaledWidthShiftedCoframe_eq I.1 (σ, ξ))).2
  have hα : ∀ u, (fderiv ℝ BubblingData.height (I.1.localChart ξ) ∘L ((I.1.baseChartData σ).widthShiftedCoframe I.1.exponent 0 (I.1.localChart ξ)).inverse) (I.1.scaling u) =
      -(fderiv ℝ I.1.localChart ξ ((I.1.scaledWidthShiftedCoframe (σ, ξ)).inverse u) 0) := by
    intro u
    have := congrArg (fun T : RealFourSpace →L[ℝ] RealFourSpace => T u) hid
    simp only [ContinuousLinearMap.comp_apply] at this ⊢
    rw [this, fderiv_height]; simp
  have hJ : complexStructure (I.1.scaling v) = I.1.scaling (complexStructure v) := by rw [ScaledCuspChart.scaling_eq_diagonalCLM]; exact (diagonalCLM_complexStructure _ _ v).symm
  have hU : |I.1.heightFunction (σ, (realFourSpaceToComplexPair (I.1.localChart ξ)).2)| ≤ CB := by
    have := (I.2.baseChart.jetBound.2.2.1 (σ, (realFourSpaceToComplexPair (I.1.localChart ξ)).2) ⟨hσ, hηb⟩).2 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  show _ ≤ ⟪complexSymmProduct _ _ (I.1.scaling v), I.1.scaling v⟫ / BubblingData.height (I.1.localChart ξ) ^ 2 +
    Real.exp (I.1.heightFunction (σ, (realFourSpaceToComplexPair (I.1.localChart ξ)).2)) * ‖secondComplexCoord (I.1.scaling v)‖ ^ 2
  rw [ComplexSymmetricProduct.inner_complexSymmProduct_diag_apply_self, hJ, hα, hα, ScaledCuspChart.scaling_eq_diagonalCLM, secondComplexCoord_diagonalCLM, norm_mul, Complex.norm_real, Real.norm_eq_abs, hr']
  exact inv_mul_le_add_of_le_add_sq (by linarith) hr hq0 key (by linarith [(abs_le.1 hU).1])

end ScaledChartComparisonBounds
end MonopoleEquations
