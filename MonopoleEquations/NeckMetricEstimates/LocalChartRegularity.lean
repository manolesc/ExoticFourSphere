import MonopoleEquations.NeckMetricEstimates.UnscaledChartSmoothness
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ChartRescaling
open MonopoleEquations.BubbleGluing IsSmoothNearCalculus UniformDerivBoundsComposition

theorem isInvertible_fderiv_of_leftInverse {f g : RealFourSpace → RealFourSpace} {x : RealFourSpace} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (hgf : ∀ y, g (f y) = y) : (fderiv ℝ f x).IsInvertible := by
  apply isInvertible_of_injective
  have h1 := fderiv_comp x hg hf
  have h2 : g ∘ f = id := funext hgf
  rw [h2, fderiv_id] at h1
  have key : ∀ v, fderiv ℝ g (f x) (fderiv ℝ f x v) = v := fun v => by
    have := congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L v) h1
    simpa using this.symm
  intro v w h
  rw [← key v, ← key w, h]

variable {κ A CB ρ₀ : ℝ} {I : ScaledChart}

theorem realFourSpaceToComplexPair_smul_snd_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {ξ : RealFourSpace} (hξ : ξ ∈ ball (0 : RealFourSpace) 1) :
    (realFourSpaceToComplexPair (r • ξ)).2 ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  have h1 := norm_realFourSpaceToComplexPair_snd_le (r • ξ)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0] at h1
  have h2 := mem_ball_zero_iff.1 hξ
  nlinarith [norm_nonneg ξ]

theorem contDiffAt_localChart (hB : BaseConditions κ A CB I) (hr0 : 0 ≤ I.scale) (hr1 : I.scale ≤ 1) {ξ : RealFourSpace} (hξ : ξ ∈ ball (0 : RealFourSpace) 1) :
    ContDiffAt ℝ ∞ I.localChart ξ := by
  have e : I.localChart = fun ξ => unscaledChart I (I.scale • ξ) := funext (localChart_eq_unscaledChart_smul I)
  rw [e]
  exact (contDiffAt_unscaledChart hB (realFourSpaceToComplexPair_smul_snd_mem_ball hr0 hr1 hξ)).comp ξ (contDiff_const_smul I.scale).contDiffAt

theorem contDiffAt_chartMap (hB : BaseConditions κ A CB I) (hr0 : 0 ≤ I.scale) (hr1 : I.scale ≤ 1) {ξ : RealFourSpace} (hξ : ξ ∈ ball (0 : RealFourSpace) 1) :
    ContDiffAt ℝ ∞ I.chartMap ξ := by
  have e : I.chartMap = fun ξ => liftedUnscaledChart I (I.scale • ξ) := funext (chartMap_eq_liftedUnscaledChart_smul I)
  rw [e]
  exact (contDiffAt_liftedUnscaledChart hB (realFourSpaceToComplexPair_smul_snd_mem_ball hr0 hr1 hξ)).comp ξ (contDiff_const_smul I.scale).contDiffAt

theorem realFourSpaceToComplexPair_localChart_snd (I : ScaledChart) (ξ : RealFourSpace) : (realFourSpaceToComplexPair (I.localChart ξ)).2 = (realFourSpaceToComplexPair (I.scale • ξ)).2 := by
  rw [localChart_eq_unscaledChart_smul, unscaledChart, realFourSpaceToComplexPair_complexPairToRealFourSpace]

theorem isInvertible_fderiv_localChart (hB : BaseConditions κ A CB I) (hr0 : 0 < I.scale) (hr1 : I.scale ≤ 1) {ξ : RealFourSpace} (hξ : ξ ∈ ball (0 : RealFourSpace) 1) :
    (fderiv ℝ I.localChart ξ).IsInvertible := by
  have ha : I.centerHeight ≠ 0 := by linarith [hB.chartConstant_le_centerHeight, hB.one_le_chartConstant]
  refine isInvertible_fderiv_of_leftInverse (g := fun x => I.scale⁻¹ • chartLeftInverse I x) ((contDiffAt_localChart hB hr0.le hr1 hξ).differentiableAt (by simp))
    ?_ fun y => ?_
  · have h2 : (realFourSpaceToComplexPair (I.localChart ξ)).2 ∈ ball (0 : ℂ) 1 := by rw [realFourSpaceToComplexPair_localChart_snd]; exact realFourSpaceToComplexPair_smul_snd_mem_ball hr0.le hr1 hξ
    exact ((contDiffAt_chartLeftInverse hB h2).differentiableAt (by simp)).const_smul I.scale⁻¹
  · simp only [localChart_eq_unscaledChart_smul, chartLeftInverse_unscaledChart I ha, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]

theorem smul_mem_ball_of_lt {r : ℝ} (hr0 : 0 < r) (hrρ : r < ρ₀) {ξ : RealFourSpace} (hξ : ξ ∈ ball (0 : RealFourSpace) 1) :
    r • ξ ∈ ball (0 : RealFourSpace) ρ₀ := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
  have := mem_ball_zero_iff.1 hξ
  nlinarith [norm_nonneg ξ]

theorem height_localChart (I : ScaledChart) (ξ : RealFourSpace) : BubblingData.height (I.localChart ξ) = BubblingData.height (liftedUnscaledChart I (I.scale • ξ)) := by
  rw [height_eq_neg_re_fst, height_eq_neg_re_fst, liftedUnscaledChart, Function.comp, realFourSpaceToComplexPair_baseMapLift_fst, localChart_eq_unscaledChart_smul]

theorem isRegularPoint_localChart (hB : BaseConditions κ A CB I) (hρ : ρ₀ ≤ 1 / 1000) (hρL : smoothStepDiffQuotientBound * ρ₀ ≤ 1 / 1000) (hr0 : 0 < I.scale)
    (hrρ : I.scale < ρ₀) {ξ : RealFourSpace} (hξ : ξ ∈ ball (0 : RealFourSpace) 1) {σ : ℝ} (hσ : σ ∈ I.parameterWindow) :
    (I.baseChartData σ).IsRegularPoint I.exponent 0 (I.localChart ξ) := by
  have hr1 : I.scale ≤ 1 := by linarith
  have hη : (realFourSpaceToComplexPair (I.localChart ξ)).2 ∈ ball (0 : ℂ) 1 := by rw [realFourSpaceToComplexPair_localChart_snd]; exact realFourSpaceToComplexPair_smul_snd_mem_ball hr0.le hr1 hξ
  have hP := smallBallPointConditions_of_mem_ball hB hρ hρL (smul_mem_ball_of_lt hr0 hrρ hξ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show IsRegularFibreDataAt (chartBaseData I.complexCoordinate I.phaseMap I.heightFunction I.localKappa σ) (realFourSpaceToComplexPair (I.localChart ξ)).2
    have hZ := hB.isAdaptedChart.jetBound.1 (σ, _) ⟨hσ, hη⟩
    have hph := hB.isAdaptedChart.jetBound.2.1 (σ, _) ⟨hσ, hη⟩
    have hU := hB.isAdaptedChart.jetBound.2.2.1 (σ, _) ⟨hσ, hη⟩
    have hsl : IsSmoothNear (fun y : ℂ => (σ, y)) (realFourSpaceToComplexPair (I.localChart ξ)).2 :=
      isSmoothNear_of_contDiff (contDiff_const.prodMk contDiff_id) _
    have hk : IsSmoothNear I.localKappa (realFourSpaceToComplexPair (I.localChart ξ)).2 := by
      filter_upwards [isOpen_ball.mem_nhds hη] with y hy using hB.isAdaptedChart.contDiffOn_shear.contDiffAt (isOpen_ball.mem_nhds hy)
    have s1 : IsSmoothNear (fun y => I.complexCoordinate (σ, y)) (realFourSpaceToComplexPair (I.localChart ξ)).2 := isSmoothNear_comp hZ.1 hsl
    have s2 : IsSmoothNear (fun y => I.heightFunction (σ, y)) (realFourSpaceToComplexPair (I.localChart ξ)).2 := isSmoothNear_comp hU.1 hsl
    have s3 : (fderiv ℝ (fun y => I.complexCoordinate (σ, y)) (realFourSpaceToComplexPair (I.localChart ξ)).2).IsInvertible := by
      apply isInvertible_of_injective
      intro v w h
      have hl := hB.isAdaptedChart.norm_le_fderiv_coord σ hσ _ hη (v - w)
      rw [map_sub, h, sub_self, norm_zero, mul_zero] at hl
      exact sub_eq_zero.1 (norm_le_zero_iff.1 hl)
    have s4 : IsSmoothNear (fun y => I.phaseMap (σ, y) + I.localKappa y * Complex.I) (realFourSpaceToComplexPair (I.localChart ξ)).2 := by
      filter_upwards [isSmoothNear_comp hph.1 hsl, hk] with y h1 h2
      exact h1.add ((Complex.ofRealCLM.contDiff.comp_contDiffAt y h2).mul contDiffAt_const)
    exact ⟨s1, s2, s3, _, s4, Filter.Eventually.of_forall fun _ => rfl⟩
  · show IsSmoothNear (I.bubblingData.baseData.depth ∘ I.complexChart) (realFourSpaceToComplexPair (I.localChart ξ)).2
    obtain ⟨G, h, -, -, -, hψ, -⟩ := hB.isAdaptedChart.carriesHolomorphicallyAt σ hσ _ hη
    exact isSmoothNear_comp (hB.baseDepth_nonneg_le_smooth _ (hB.isAdaptedChart.mapsTo_ball hη)).2.2 hψ
  · show ∀ᶠ y in 𝓝 (realFourSpaceToComplexPair (I.localChart ξ)).2, 0 ≤ I.bubblingData.baseData.depth (I.complexChart y)
    filter_upwards [isOpen_ball.mem_nhds hη] with y hy using (hB.baseDepth_nonneg_le_smooth _ (hB.isAdaptedChart.mapsTo_ball hy)).1
  · show I.bubblingData.IsAdmissibleHeightDepth I.exponent (BubblingData.height (I.localChart ξ)) (I.bubblingData.baseData.depth (I.complexChart (realFourSpaceToComplexPair (I.localChart ξ)).2))
    have e : I.bubblingData.baseData.depth (I.complexChart (realFourSpaceToComplexPair (I.localChart ξ)).2) = I.bubblingData.baseDepth (liftedUnscaledChart I (I.scale • ξ)) := by
      rw [realFourSpaceToComplexPair_localChart_snd]; simp only [BubblingData.baseDepth, realFourSpaceToComplexPair_liftedUnscaledChart_snd]
    rw [e, height_localChart]
    exact hP.isInRange_height_baseDepth

end MonopoleEquations.ChartRescaling
