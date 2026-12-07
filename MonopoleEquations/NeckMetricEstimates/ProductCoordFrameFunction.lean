import MonopoleEquations.NeckMetricEstimates.SwapHalfMatrix
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ModelPotentialSwapChart
open MonopoleEquations.BubbleGluing

theorem isSmoothNear_productCoord_and_carriesFrameFunctionAtPoint (hLC : CoframeComplexSecondDerivCalculus) (hTh : CoframeSpec) (hHy : StandingHypothesesConsequences) (hP : ProfileFunctionProperties)
    (K : BubblingData) (D : ℝ × ℝ → ℂ) (CB c : ℝ) (hK : K.StandingHypotheses D CB) (hL : K.UniformlyPositive c) (p σ : ℝ) (hσ : K.baseData.deformationTime ≤ σ)
    (x : RealFourSpace) (hx : x ∈ K.gluingRegion p) (hZ : |((K.baseData.baseData σ).coord (realFourSpaceToComplexPair x).2).re| < π / K.baseData.periodScale σ - K.baseData.stripMargin)
    (hc : 2 * K.kappa * K.gluing.depth < BubblingData.height x ∨ p ≤ 0) :
    IsSmoothNear (K.productCoord p σ) x ∧ CarriesFrameFunctionAtPoint (K.frame p σ) (potentialFrame (TubeModelGeometry.logCosPotential (K.baseData.periodScale σ) (π / K.widthOfDepth p 0))) (K.logVolumeRatio p σ)
      (fun w => potentialLogVolume (TubeModelGeometry.logCosPotential (K.baseData.periodScale σ) (π / K.widthOfDepth p 0)) w + K.productOffset p σ) (K.productCoord p σ) 1 x := by
  have hNum : K.NumericalHypotheses := hK.1
  have hbase : BaseGeometry K.constants K.gluing D K.baseData CB := hK.2.2.2.2.2.2.2
  obtain ⟨hA, hk, hL1, -, -⟩ := bounds_of_numericalHypotheses hNum
  have hML := two_mul_lengthOffset_add_two_le_fullWidth hNum
  have hfull := fullWidth_le_widthOfDepth_zero hNum p
  have hM0 : 0 < K.widthOfDepth p 0 := by linarith
  obtain ⟨hl0, -, -, -⟩ := hbase.length_bounds_and_period σ hσ
  have hmg : 1 ≤ K.baseData.stripMargin := hbase.threshold_margin_bounds.2.2.1
  have hZB : (realFourSpaceToComplexPair x).2 ∈ K.gluing.cuspComplement := hx.1
  have hBR := ((hHy K D CB hK).1 _ hZB).2.2.2.1 σ
  have hZc : ContinuousAt (K.baseData.baseData σ).coord (realFourSpaceToComplexPair x).2 := hBR.1.self_of_nhds.continuousAt
  have hNz : ∀ᶠ y in 𝓝 (realFourSpaceToComplexPair x).2, y ∈ K.gluing.cuspComplement ∧ |((K.baseData.baseData σ).coord y).re| < π / K.baseData.periodScale σ - K.baseData.stripMargin :=
    (hbase.isOpen_cuspComplement.eventually_mem hZB).and
      (ContinuousAt.eventually_lt ((Complex.continuous_re.continuousAt.comp hZc).abs) continuousAt_const hZ)
  have hbe0 : ∀ᶠ y in 𝓝 (realFourSpaceToComplexPair x).2, K.baseData.depth y = 0 :=
    hNz.mono fun y hy => ((hbase.coord_surjOn_strip σ hσ).2 y hy.1 hy.2.le).1
  have hbe : K.baseDepth x = 0 := hbe0.self_of_nhds
  have hxz : Tendsto (fun y : RealFourSpace => (realFourSpaceToComplexPair y).2) (𝓝 x) (𝓝 (realFourSpaceToComplexPair x).2) :=
    (continuous_snd.comp continuous_realFourSpaceToComplexPair).continuousAt
  have hah_c : Continuous BubblingData.height := (contDiff_coord_apply 0).continuous.neg
  have hax0 : 0 < BubblingData.height x := lt_trans (Real.rpow_pos_of_pos (by linarith) _) hx.2.1
  have haxM : BubblingData.height x < 11 / 20 * K.widthOfDepth p 0 := by
    have := hx.2.2; simpa [BubblingData.shiftedHeight, BubblingData.widthAt, hbe] using this
  have hNx : ∀ᶠ y in 𝓝 x, (realFourSpaceToComplexPair y).2 ∈ K.gluing.cuspComplement ∧ |((K.baseData.baseData σ).coord (realFourSpaceToComplexPair y).2).re| < π / K.baseData.periodScale σ - K.baseData.stripMargin ∧
      K.baseData.depth (realFourSpaceToComplexPair y).2 = 0 ∧ 0 < BubblingData.height y ∧ BubblingData.height y < K.widthOfDepth p 0 ∧ (2 * K.kappa * K.gluing.depth < BubblingData.height y ∨ p ≤ 0) := by
    have h1 := hxz.eventually (hNz.and hbe0)
    have h2 : ∀ᶠ y in 𝓝 x, 0 < BubblingData.height y := continuousAt_const.eventually_lt hah_c.continuousAt hax0
    have h3 : ∀ᶠ y in 𝓝 x, BubblingData.height y < K.widthOfDepth p 0 :=
      hah_c.continuousAt.eventually_lt continuousAt_const (by linarith)
    have h4 : ∀ᶠ y in 𝓝 x, 2 * K.kappa * K.gluing.depth < BubblingData.height y ∨ p ≤ 0 := by
      rcases hc with hc | hc
      · exact (continuousAt_const.eventually_lt hah_c.continuousAt hc).mono fun y hy => Or.inl hy
      · exact Filter.Eventually.of_forall fun y => Or.inr hc
    filter_upwards [h1, h2, h3, h4] with y hy1 hy2 hy3 hy4
    exact ⟨hy1.1.1, hy1.1.2, hy1.2, hy2, hy3, hy4⟩
  obtain ⟨⟨ph, hph, hα, hPrim⟩, hetaInv, -, -, -, -, -, -, -, -, -⟩ :=
    hTh K p σ x hNum ((hHy K D CB hK).2 p σ x hx)
  have hα0 : ∀ᶠ y in 𝓝 (realFourSpaceToComplexPair x).2, (K.baseData.baseData σ).phaseDifferential y = 0 := by
    filter_upwards [hNz, hbe0.eventually_nhds] with y hy hy'
    rw [hbase.form_eq_fderiv_neg_half_depth σ hσ y hy.1]
    have : (fun y => ((-(K.baseData.depth y) / 2 : ℝ) : ℂ)) =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
      filter_upwards [hy'] with w hw; simp [hw]
    rw [this.fderiv_eq]; simp
  have hphc : ∀ᶠ y in 𝓝 (realFourSpaceToComplexPair x).2, ph y = ph (realFourSpaceToComplexPair x).2 := eventually_eq_of_eventually_fderiv_eq_zero (by
    filter_upwards [hph, hα, hα0] with y h1 h2 h3
    exact ⟨h1.differentiableAt (by simp), h2.symm.trans h3⟩)
  have hev : ∀ᶠ y in 𝓝 x, K.productCoord p σ y = swapHalfTranslate (((K.widthOfDepth p 0 / 2 : ℝ) : ℂ) - ph (realFourSpaceToComplexPair x).2)
      (complexPairToRealFourSpace ((realFourSpaceToComplexPair y).1 + ph (realFourSpaceToComplexPair y).2, (K.baseData.baseData σ).coord (realFourSpaceToComplexPair y).2)) := by
    filter_upwards [hxz.eventually hphc] with y hy
    rw [← complexPairToRealFourSpace_realFourSpaceToComplexPair (swapHalfTranslate _ _)]
    simp only [swapHalfTranslate, realFourSpaceToComplexPair_add, realFourSpaceToComplexPair_realMatrixActionCLM_swapHalfMatrix, realFourSpaceToComplexPair_complexPairToRealFourSpace, BubblingData.productCoord, hy]
    congr 1
    refine Prod.ext ?_ (Complex.ext ?_ ?_)
    · simp; ring
    · simp [realFourSpaceToComplexPair, BubblingData.height]; ring
    · simp [realFourSpaceToComplexPair, BubblingData.height]
  have hsmooth : IsSmoothNear (K.productCoord p σ) x :=
    isSmoothNear_of_eventuallyEq hev (hPrim.1.mono fun y hy => (contDiff_swapHalfTranslate _).contDiffAt.comp y hy)
  have e0 : ∀ y, K.productCoord p σ y 0 = ((K.baseData.baseData σ).coord (realFourSpaceToComplexPair y).2).re / 2 := fun y => by simp [BubblingData.productCoord, complexPairToRealFourSpace]
  have e2 : ∀ y, K.productCoord p σ y 2 = K.widthOfDepth p 0 / 2 - BubblingData.height y := fun y => by simp [BubblingData.productCoord, complexPairToRealFourSpace]
  have hcosl : ∀ y : RealFourSpace, |((K.baseData.baseData σ).coord (realFourSpaceToComplexPair y).2).re| < π / K.baseData.periodScale σ - K.baseData.stripMargin →
      |K.baseData.periodScale σ * (((K.baseData.baseData σ).coord (realFourSpaceToComplexPair y).2).re / 2)| < π / 2 := by
    intro y hy
    have h1 : |((K.baseData.baseData σ).coord (realFourSpaceToComplexPair y).2).re| < π / K.baseData.periodScale σ := by linarith
    rw [lt_div_iff₀ hl0] at h1
    rw [abs_mul, abs_div, abs_of_pos hl0, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  have hcosM : ∀ y : RealFourSpace, 0 < BubblingData.height y → BubblingData.height y < K.widthOfDepth p 0 →
      |π / K.widthOfDepth p 0 * (K.widthOfDepth p 0 / 2 - BubblingData.height y)| < π / 2 := by
    intro y h1 h2
    have e : π / K.widthOfDepth p 0 * (K.widthOfDepth p 0 / 2 - BubblingData.height y) = π / 2 - π * (BubblingData.height y / K.widthOfDepth p 0) := by field_simp
    have h3 : 0 < BubblingData.height y / K.widthOfDepth p 0 := by positivity
    have h4 : BubblingData.height y / K.widthOfDepth p 0 < 1 := (div_lt_one hM0).mpr h2
    rw [e, abs_lt]
    constructor <;> nlinarith [Real.pi_pos]
  have hupS : IsSmoothNear (TubeModelGeometry.logCosPotential (K.baseData.periodScale σ) (π / K.widthOfDepth p 0)) (K.productCoord p σ x) :=
    isSmoothNear_logCosPotential (by rw [e0]; exact hcosl x hZ) (by rw [e2]; exact hcosM x hax0 (by linarith)) hl0.ne'
      (by positivity)
  have hs0 : 0 < Real.sin (π * (K.constants.lengthOffset / K.widthOfDepth p 0)) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    have : K.constants.lengthOffset / K.widthOfDepth p 0 < 1 := (div_lt_one hM0).mpr (by linarith)
    nlinarith [Real.pi_pos]
  have hurel : ∀ᶠ y in 𝓝 x, K.potential p σ y = TubeModelGeometry.logCosPotential (K.baseData.periodScale σ) (π / K.widthOfDepth p 0) (K.productCoord p σ y) +
      (fun _ : RealFourSpace => K.baseData.offsetCoeff σ + 2 * Real.log (K.widthOfDepth p 0 * Real.sin (π * (K.constants.lengthOffset / K.widthOfDepth p 0)) / π) -
        2 * Real.log 2) (complexPairToRealFourSpace ((realFourSpaceToComplexPair y).1 + ph (realFourSpaceToComplexPair y).2, (K.baseData.baseData σ).coord (realFourSpaceToComplexPair y).2)) := by
    filter_upwards [hNx] with y ⟨h1, h2, h3, h4, h5, h6⟩
    have hU := ((hbase.coord_surjOn_strip σ hσ).2 _ h1 h2.le).2
    have hPP := potentialPerturbation_eq_log_sin hNum hP p (BubblingData.height y) h4 h5 h6
    have hcl := hcosl y h2
    have c1 : 0 < Real.cos (K.baseData.periodScale σ * (((K.baseData.baseData σ).coord (realFourSpaceToComplexPair y).2).re / 2)) :=
      Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hcl).1, (abs_lt.mp hcl).2⟩
    have s1 : 0 < Real.sin (π * (BubblingData.height y / K.widthOfDepth p 0)) := by
      apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
      have : BubblingData.height y / K.widthOfDepth p 0 < 1 := (div_lt_one hM0).mpr h5
      nlinarith [Real.pi_pos]
    simp only [BubblingData.potential, BubblingData.baseDepth, h3, hU, hPP, TubeModelGeometry.logCosPotential, e0, e2, cos_pi_div_mul_half_sub_eq_sin _ _ hM0.ne']
    rw [mul_div_assoc]
    exact two_mul_log_div_two_div_add_eq hl0 c1 s1 hs0 hM0
  obtain ⟨hcomp, -, hinner, hdetr⟩ := hLC.holomorphic_coord_change (φ := K.productCoord p σ) (Φ' := id)
    (T := swapHalfTranslate (((K.widthOfDepth p 0 / 2 : ℝ) : ℂ) - ph (realFourSpaceToComplexPair x).2)) (u := K.potential p σ)
    (u' := TubeModelGeometry.logCosPotential (K.baseData.periodScale σ) (π / K.widthOfDepth p 0)) hPrim (isCoordinatePrimitive_one_id _) hsmooth hupS
    (Filter.Eventually.of_forall fun _ => (contDiff_swapHalfTranslate _).contDiffAt)
    (Filter.Eventually.of_forall fun y => by rw [fderiv_swapHalfTranslate]; exact Or.inl realMatrixActionCLM_swapHalfMatrix_complexStructure)
    (by rw [fderiv_swapHalfTranslate]; exact isInvertible_realMatrixActionCLM_swapHalfMatrix) hev
    (Filter.Eventually.of_forall fun _ => contDiffAt_const)
    (by have := complexSecondDerivCalculus_holds.complexSecondDeriv_const_add_linear (K.baseData.offsetCoeff σ + 2 * Real.log (K.widthOfDepth p 0 * Real.sin (π * (K.constants.lengthOffset / K.widthOfDepth p 0)) / π) -
          2 * Real.log 2) 0 (complexPairToRealFourSpace ((realFourSpaceToComplexPair x).1 + ph (realFourSpaceToComplexPair x).2, (K.baseData.baseData σ).coord (realFourSpaceToComplexPair x).2))
        simpa using this) hurel
  rw [fderiv_swapHalfTranslate] at hcomp hdetr
  simp only [fderiv_swapHalfTranslate] at hinner
  rw [hLC.coframeComplexSecondDeriv_one] at hdetr
  simp only [hLC.coframeComplexSecondDeriv_one] at hinner
  have hze : K.interpolationWeight p x = 1 := interpolationWeight_eq_one_of_baseDepth_eq_zero hNum p x hbe
  have hHm : K.blendedMetricMatrix p σ x = coframeComplexSecondDeriv (K.coframe σ) (K.potential p σ) x := by simp [BubblingData.blendedMetricMatrix, hze, BubblingData.complexSecondDerivMatrix]
  have hMM : K.widthAt p =ᶠ[𝓝 x] fun _ => K.widthOfDepth p 0 := by
    filter_upwards [hNx] with y hy; simp [BubblingData.widthAt, BubblingData.baseDepth, hy.2.2.1]
  have hdMM : fderiv ℝ (K.widthAt p) x = 0 := by rw [hMM.fderiv_eq]; simp
  have heta : K.widthShiftedCoframe p σ x = K.coframe σ x := by simp [BubblingData.widthShiftedCoframe, hdMM, ofComplexCoords_zero]
  have hHmPos : K.blendedMetricMatrix p σ x ∈ posDefComplexLinearOperators := (hL.2 p σ x hx).2.1
  have hherm := complexSecondDerivCalculus_holds.complexSecondDeriv_selfAdjoint_complexLinear hupS
  have hinner' : ∀ v w, ⟪complexSecondDeriv (TubeModelGeometry.logCosPotential (K.baseData.periodScale σ) (π / K.widthOfDepth p 0)) (K.productCoord p σ x) (realMatrixActionCLM swapHalfMatrix v), realMatrixActionCLM swapHalfMatrix w⟫ =
      ⟪K.blendedMetricMatrix p σ x v, w⟫ := fun v w => by rw [hinner, hHm]
  have hlevPos : complexSecondDeriv (TubeModelGeometry.logCosPotential (K.baseData.periodScale σ) (π / K.widthOfDepth p 0)) (K.productCoord p σ x) ∈ posDefComplexLinearOperators := by
    refine ⟨⟨hherm.1, fun v hv => ?_⟩, hherm.2⟩
    have hv' : realMatrixActionCLM swapDoubleMatrix v ≠ 0 := by
      intro h0; apply hv; rw [← realMatrixActionCLM_swapHalfMatrix_swapDoubleMatrix_apply v, h0, map_zero]
    have h1 := hinner' (realMatrixActionCLM swapDoubleMatrix v) (realMatrixActionCLM swapDoubleMatrix v)
    rw [realMatrixActionCLM_swapHalfMatrix_swapDoubleMatrix_apply] at h1
    rw [h1]
    exact hHmPos.1.2 _ hv'
  have hcomp' : (fun _ : RealFourSpace => (1 : RealFourSpace →L[ℝ] RealFourSpace)) (K.productCoord p σ x) ∘L fderiv ℝ (K.productCoord p σ) x =
      realMatrixActionCLM swapHalfMatrix ∘L K.widthShiftedCoframe p σ x := by rw [heta]; exact hcomp
  have hone : ((fun _ : RealFourSpace => (1 : RealFourSpace →L[ℝ] RealFourSpace)) (K.productCoord p σ x)).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩
  refine ⟨hsmooth, ?_⟩
  show IsOrientedOrthogonalNormalizingIf (frameChangeDerivative (frameOfMetric (K.widthShiftedCoframe p σ) (K.blendedMetricMatrix p σ)) (potentialFrame (TubeModelGeometry.logCosPotential (K.baseData.periodScale σ) (π / K.widthOfDepth p 0)))
      (K.productCoord p σ) x) True ∧
    complexStructureSign (frameChangeDerivative (frameOfMetric (K.widthShiftedCoframe p σ) (K.blendedMetricMatrix p σ)) (potentialFrame (TubeModelGeometry.logCosPotential (K.baseData.periodScale σ) (π / K.widthOfDepth p 0)))
      (K.productCoord p σ) x) = 1 ∧
    K.interpolationWeight p x * halfLogDetSub (K.complexSecondDerivMatrix p σ) (K.potential p σ) x = potentialLogVolume (TubeModelGeometry.logCosPotential (K.baseData.periodScale σ) (π / K.widthOfDepth p 0)) (K.productCoord p σ x) + K.productOffset p σ
  rw [frameOfMetricCalculus_holds.potentialFrame_eq_frameOfMetric]
  refine ⟨frameOfMetricCalculus_holds.isOrientedOrthogonal_frameChangeDerivative (realMatrixActionCLM swapHalfMatrix) True hetaInv hone hHmPos.1 hlevPos.1 hcomp' hinner'
      (by rw [det_realMatrixActionCLM_swapHalfMatrix]; norm_num) (fun _ => ⟨Or.inl realMatrixActionCLM_swapHalfMatrix_complexStructure, hHmPos, hlevPos⟩),
    (frameChangeSignEqCoframeSign_holds (realMatrixActionCLM swapHalfMatrix) hetaInv hone hHmPos hlevPos hcomp' hinner').1 realMatrixActionCLM_swapHalfMatrix_complexStructure, ?_⟩
  have hDpos := det_pos_of_mem_posDefOperators hlevPos.1
  have hpotF := hLC.log_volumeDensity_potentialFrame_sub _ _ hlevPos.1
  have hux := hurel.self_of_nhds
  have hlog : Real.log ((1 / 4 : ℝ) ^ 2) = -4 * Real.log 2 := by
    rw [Real.log_pow, one_div, Real.log_inv, show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  rw [hze, one_mul]
  simp only [potentialLogVolume, hpotF, halfLogDetSub, BubblingData.complexSecondDerivMatrix, hdetr, det_realMatrixActionCLM_swapHalfMatrix, hux, BubblingData.productOffset]
  rw [Real.log_mul hDpos.ne' (by norm_num), hlog, mul_div_assoc π]
  ring

end MonopoleEquations.ModelPotentialSwapChart
