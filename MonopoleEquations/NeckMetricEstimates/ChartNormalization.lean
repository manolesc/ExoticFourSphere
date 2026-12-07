import MonopoleEquations.NeckMetricEstimates.ChartScaling
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.SeamChartEstimates
open BubbleGluing

def ChartNormalization (I : ScaledChart) (r : ℝ) : Prop := I.chartMap 0 = I.center ∧ ContDiffOn ℝ ∞ I.localChart (ball 0 1) ∧
  ContDiffOn ℝ ∞ I.chartMap (ball 0 1) ∧ MapsTo I.chartMap (ball 0 1) (I.bubblingData.gluingRegion I.exponent) ∧ ∀ ξ ∈ ball (0 : RealFourSpace) 1,
    |BubblingData.height (I.chartMap ξ) / I.centerHeight - 1| ≤ 2 * r ∧ (fderiv ℝ I.localChart ξ).IsInvertible ∧ (realFourSpaceToComplexPair (I.localChart ξ)).2 ∈ ball (0 : ℂ) 1 ∧
    (∀ σ ∈ I.parameterWindow, (I.baseChartData σ).IsRegularPoint I.exponent 0 (I.localChart ξ)) ∧ (∀ a, IsSmoothNear (I.bubblingData.logScales I.exponent a ∘ I.chartMap) ξ ∧
      ‖fderiv ℝ (I.bubblingData.logScales I.exponent a ∘ I.chartMap) ξ‖ ≤ 1 / 10 ^ 6 ∧
      |I.bubblingData.logScales I.exponent a (I.chartMap ξ) - I.bubblingData.logScales I.exponent a I.center| ≤ 1 / 10 ^ 6)

theorem baseMapLift_apply_add_zero_shift (ψ : ℂ → ℂ) (y : RealFourSpace) : BubblingData.baseMapLift ψ y + complexPairToRealFourSpace (((0 : ℝ) : ℂ) * Complex.I, 0) = BubblingData.baseMapLift ψ y := by
  simp [complexPairToRealFourSpace_zero]

variable {κ A CB r c : ℝ}

theorem isUniformlyPositive_and_carries_at_localChart [Fact CovariantUnderBaseDataChange] (I : ScaledChart) (hG : I.IsAdmissible κ A CB r) (hS : ChartNormalization I r) (hAll : I.bubblingData.UniformlyPositive c)
    (σ : ℝ) (hσ : σ ∈ I.parameterWindow) (ξ : RealFourSpace) (hξ : ξ ∈ ball (0 : RealFourSpace) 1) :
    (I.baseChartData σ).IsUniformlyPositive I.exponent 0 (I.localChart ξ) c ∧ DifferentiableAt ℝ (BubblingData.baseMapLift I.complexChart) (I.localChart ξ) ∧
    CarriesFrameFunctionAtPoint ((I.baseChartData σ).frame I.exponent 0) (I.bubblingData.frame I.exponent σ) ((I.baseChartData σ).logVolumeRatio I.exponent 0) (I.bubblingData.logVolumeRatio I.exponent σ) (BubblingData.baseMapLift I.complexChart) 1 (I.localChart ξ) := by
  have hx : I.chartMap ξ ∈ I.bubblingData.gluingRegion I.exponent := hS.2.2.2.1 hξ
  obtain ⟨hPt', hLow'⟩ := hAll.2 I.exponent σ _ hx
  have hcar := hG.baseChart.carriesHolomorphicallyAt σ hσ _ (hS.2.2.2.2 ξ hξ).2.2.1
  have hpt := (hS.2.2.2.2 ξ hξ).2.2.2.1 σ hσ
  obtain ⟨h1, h2, h3⟩ := (Fact.out : CovariantUnderBaseDataChange) I.bubblingData (chartBaseData I.complexCoordinate I.phaseMap I.heightFunction I.localKappa σ) (I.bubblingData.baseData.baseData σ) (I.bubblingData.baseData.depth ∘ I.complexChart)
    I.bubblingData.baseData.depth I.complexChart I.exponent (I.localChart ξ) 0 c hG.numericalHypotheses_and_params_eq.1 hpt hPt' hcar (Eventually.of_forall fun y => rfl)
  simp only [baseMapLift_apply_add_zero_shift] at h2
  have hL : (I.baseChartData σ).IsUniformlyPositive I.exponent 0 (I.localChart ξ) c := h2.2 hLow'
  refine ⟨hL, ?_, ?_⟩
  · have := h1.self_of_nhds.differentiableAt (by simp)
    rwa [baseMapLift_add_zero_shift] at this
  · have := h3 hL
    rwa [baseMapLift_add_zero_shift] at this

theorem scale_pos_and_centerHeight_pos_of_isAdmissible (I : ScaledChart) (hG : I.IsAdmissible κ A CB r) (hr : 0 < r) (hCB : 1 ≤ CB) : 0 < I.scale ∧ 0 < I.centerHeight := by
  have h1 : I.scale = r := hG.numericalHypotheses_and_params_eq.2.2.2
  have h2 := hG.constant_div_radius_le; have h3 := hG.height_ge_and_shiftedHeight_le.1
  have : 0 < 10 * CB / r := by positivity
  exact ⟨h1 ▸ hr, by linarith⟩

theorem isOrientedOrthogonal_frameChange_and_logVolumeRatio_eq [Fact CovariantUnderBaseDataChange] [Fact CoframeSpec] (I : ScaledChart) (hG : I.IsAdmissible κ A CB r) (hS : ChartNormalization I r) (hAll : I.bubblingData.UniformlyPositive c)
    (hr : 0 < r) (hCB : 1 ≤ CB) (hHm : ∀ z ∈ I.domain, I.scaledBlendedMetricMatrix z ∈ posDefComplexLinearOperators)
    (σ' : RealFourSpace → ℝ) (ξ : RealFourSpace) (hξ : ξ ∈ ball (0 : RealFourSpace) 1) (hσ : σ' ξ ∈ I.parameterWindow) :
    IsOrientedOrthogonalNormalizingIf (frameChangeDerivative (frameOfMetric (fun y => I.scaledWidthShiftedCoframe (σ' y, y)) (fun y => I.scaledBlendedMetricMatrix (σ' y, y))) (I.bubblingData.frame I.exponent (σ' ξ)) I.chartMap ξ) True ∧
    I.chartLogVolumeRatio (σ' ξ, ξ) = I.bubblingData.logVolumeRatio I.exponent (σ' ξ) (I.chartMap ξ) := by
  obtain ⟨hr', ha'⟩ := scale_pos_and_centerHeight_pos_of_isAdmissible I hG hr hCB
  obtain ⟨hLow, hdl, hCar⟩ := isUniformlyPositive_and_carries_at_localChart I hG hS hAll (σ' ξ) hσ ξ hξ
  have hpt := (hS.2.2.2.2 ξ hξ).2.2.2.1 (σ' ξ) hσ
  have hth := (Fact.out : CoframeSpec) (I.baseChartData (σ' ξ)) I.exponent 0 (I.localChart ξ) hG.numericalHypotheses_and_params_eq.1 hpt
  have hdφ := (hS.2.2.2.2 ξ hξ).2.1
  have hinvθ : (I.scaledWidthShiftedCoframe (σ' ξ, ξ)).IsInvertible :=
    (ChartScaling.isInvertible_scalingInv I hr'.ne' ha'.ne').comp (hth.2.1.comp hdφ)
  have hmem : (σ' ξ, ξ) ∈ I.domain := ⟨hσ, hξ⟩
  have hL1 := frameOfMetricCalculus_holds.isOrientedOrthogonal_frameChangeDerivative (θ := fun y => I.scaledWidthShiftedCoframe (σ' y, y)) (H := fun y => I.scaledBlendedMetricMatrix (σ' y, y))
    (θ' := (I.baseChartData (σ' ξ)).widthShiftedCoframe I.exponent 0) (H' := (I.baseChartData (σ' ξ)).blendedMetricMatrix I.exponent 0) (φ := I.localChart) (x := ξ) I.scaling True hinvθ hth.2.1
    (hHm _ hmem).1 hLow.1.1 (by
      show _ = I.scaling ∘L (I.scalingInv ∘L _ ∘L _)
      rw [← ContinuousLinearMap.comp_assoc, ChartScaling.scaling_comp_scalingInv I hr'.ne' ha'.ne']; ext v; rfl)
    (by
      intro v w
      show _ = ⟪I.scaling ((I.baseChartData (σ' ξ)).blendedMetricMatrix I.exponent 0 (I.localChart ξ) (I.scaling v)), w⟫
      rw [ChartScaling.inner_scaling_left_eq_right])
    (ChartScaling.det_scaling_pos I hr'.ne' ha'.ne') (fun _ => ⟨Or.inl (ChartScaling.scaling_complexStructure I), hHm _ hmem, hLow.1⟩)
  have hdφl : DifferentiableAt ℝ I.localChart ξ :=
    (hS.2.1.contDiffAt (isOpen_ball.mem_nhds hξ)).differentiableAt (by simp)
  have hinv2 : ((I.baseChartData (σ' ξ)).frame I.exponent 0 (I.localChart ξ)).IsInvertible :=
    (frameOfMetricCalculus_holds.isInvertible_frameOfMetric hth.2.1 hLow.1.1).1
  refine ⟨?_, hCar.2.2⟩
  show IsOrientedOrthogonalNormalizingIf (frameChangeDerivative _ _ (BubblingData.baseMapLift I.complexChart ∘ I.localChart) ξ) True
  rw [FrameChangeLocalDiffeomorph.frameChangeDerivative_comp hdφl hdl hinv2]
  exact orthogonalComplexStructureFacts_holds.isOrientedOrthogonalNormalizingIf_comp hCar.1 hL1

theorem isOrientedOrthogonal_frameChange_trans (e : Frame) (e₁ e₂ : Frame) (φ : RealFourSpace → RealFourSpace) (ξ : RealFourSpace) (hd : DifferentiableAt ℝ φ ξ)
    (hinv : (e₁ (φ ξ)).IsInvertible) (h1 : IsOrientedOrthogonalNormalizingIf (frameChangeDerivative e e₁ φ ξ) True) (h2 : IsOrientedOrthogonalNormalizingIf (frameChangeDerivative e₁ e₂ id (φ ξ)) True) :
    IsOrientedOrthogonalNormalizingIf (frameChangeDerivative e e₂ φ ξ) True := by
  have := FrameChangeLocalDiffeomorph.frameChangeDerivative_comp (e := e) (φ' := id) (e'' := e₂) hd differentiableAt_id hinv
  rw [Function.id_comp] at this
  rw [this]; exact orthogonalComplexStructureFacts_holds.isOrientedOrthogonalNormalizingIf_comp h2 h1

end MonopoleEquations.SeamChartEstimates
