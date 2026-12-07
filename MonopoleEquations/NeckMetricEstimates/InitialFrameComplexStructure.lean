import MonopoleEquations.NeckMetricEstimates.RescaledSeamFunction
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.SeamChartEstimates
open BubbleGluing

theorem det_comp_eq_mul (f g : RealFourSpace →L[ℝ] RealFourSpace) : (f ∘L g).det = f.det * g.det := by
  show LinearMap.det ((f : RealFourSpace →ₗ[ℝ] RealFourSpace) ∘ₗ (g : RealFourSpace →ₗ[ℝ] RealFourSpace)) = LinearMap.det (f : RealFourSpace →ₗ[ℝ] RealFourSpace) * LinearMap.det (g : RealFourSpace →ₗ[ℝ] RealFourSpace)
  exact LinearMap.det_comp _ _

theorem det_ne_zero_of_positive {S : RealFourSpace →L[ℝ] RealFourSpace} (h : S ∈ posDefOperators) : S.det ≠ 0 := by
  intro h0
  have := (inverseSqrtProperties_holds.isInvertible_invSqrt_of_mem S h).2.2.1
  rw [h0, mul_zero] at this; exact zero_ne_one this

variable {κ A CB r c : ℝ}

theorem isApproxParallelComplexStructureAt_initialFrame [Fact CoframeComplexSecondDerivCalculus] (I : ScaledChart) (hG : I.IsAdmissible κ A CB r) (hS : ChartNormalization I r) (hr : 0 < r) (hCB : 1 ≤ CB)
    (hTh : ∀ z ∈ I.domain, (∀ᶠ w in 𝓝 z, I.scaledComplexSecondDerivMatrix w = coframeComplexSecondDeriv (fun y => I.scaledCoframe (w.1, y)) (fun y => I.scaledPotential (w.1, y)) w.2) ∧
      ∃ Φ, IsCoordinatePrimitive (fun y => I.scaledCoframe (z.1, y)) Φ z.2)
    (hu : ∀ z ∈ I.domain, IsSmoothNear I.scaledPotential z) (hHm : ∀ z ∈ I.domain, I.scaledBlendedMetricMatrix z ∈ posDefComplexLinearOperators) (hLw : I.IsUniformlyPositiveOnImage c)
    (hze : ∀ᶠ y in 𝓝 I.center, I.bubblingData.interpolationWeight I.exponent y = 1) (g : RealFourSpace → ℝ) (hg : ∀ ξ ∈ ball (0 : RealFourSpace) 1, g ξ = I.chartLogVolumeRatio (I.initialParameter, ξ)) :
    (frameOfMetric (fun y => I.scaledWidthShiftedCoframe (I.initialParameter, y)) (fun y => I.scaledBlendedMetricMatrix (I.initialParameter, y))).IsApproxParallelComplexStructureAt g 0 0 := by
  obtain ⟨hr', ha'⟩ := scale_pos_and_centerHeight_pos_of_isAdmissible I hG hr hCB
  have hσ0 : I.initialParameter ∈ I.parameterWindow := hG.time_mem_window
  have h0 : (0 : RealFourSpace) ∈ ball (0 : RealFourSpace) 1 := mem_ball_self one_pos
  obtain ⟨hHl, Φ, hPrim⟩ := hTh (I.initialParameter, 0) ⟨hσ0, h0⟩
  have htend : Tendsto (fun ξ : RealFourSpace => (I.initialParameter, ξ)) (𝓝 0) (𝓝 (I.initialParameter, 0)) :=
    (continuous_const.prodMk continuous_id).tendsto 0
  have hφc : ContinuousAt I.chartMap 0 := (hS.2.2.1.contDiffAt (isOpen_ball.mem_nhds h0)).continuousAt
  have hzeφ : ∀ᶠ ξ in 𝓝 (0 : RealFourSpace), I.bubblingData.interpolationWeight I.exponent (I.chartMap ξ) = 1 := by
    have := hφc.tendsto; rw [hS.1] at this; exact this.eventually hze
  have hHl' : ∀ᶠ ξ in 𝓝 (0 : RealFourSpace), I.scaledComplexSecondDerivMatrix (I.initialParameter, ξ) =
      coframeComplexSecondDeriv (fun y => I.scaledCoframe (I.initialParameter, y)) (fun y => I.scaledPotential (I.initialParameter, y)) ξ := htend.eventually hHl
  have hball : ∀ᶠ ξ in 𝓝 (0 : RealFourSpace), ξ ∈ ball (0 : RealFourSpace) 1 := isOpen_ball.mem_nhds h0
  have key : ∀ ξ ∈ ball (0 : RealFourSpace) 1, I.bubblingData.interpolationWeight I.exponent (I.chartMap ξ) = 1 →
      I.scaledWidthShiftedCoframe (I.initialParameter, ξ) = I.scaledCoframe (I.initialParameter, ξ) ∧ I.scaledBlendedMetricMatrix (I.initialParameter, ξ) = I.scaledComplexSecondDerivMatrix (I.initialParameter, ξ) ∧
      (I.baseChartData I.initialParameter).blendedMetricMatrix I.exponent 0 (I.localChart ξ) ∈ posDefComplexLinearOperators ∧ (I.baseChartData I.initialParameter).interpolationWeight I.exponent (I.localChart ξ) = 1 := by
    intro ξ hξ h1
    have hzeK : (I.baseChartData I.initialParameter).interpolationWeight I.exponent (I.localChart ξ) = 1 := by
      rw [ScaledChart.baseChartData, interpolationWeight_withBaseData]; exact h1
    have hLow := hLw I.initialParameter hσ0 ξ hξ
    refine ⟨?_, ?_, hLow.1, hzeK⟩
    · rcases hLow.2.2 with h | h
      · simp only [ScaledChart.scaledWidthShiftedCoframe, ScaledChart.scaledCoframe, h.2.1]
      · have := h.self_of_nhds; simp only at this; rw [hzeK] at this; exact absurd this one_ne_zero
    · simp only [ScaledChart.scaledBlendedMetricMatrix, ScaledChart.scaledComplexSecondDerivMatrix, blendedMetricMatrix_eq_of_interpolationWeight_eq_one _ _ _ _ hzeK]
  have hE : frameOfMetric (fun y => I.scaledWidthShiftedCoframe (I.initialParameter, y)) (fun y => I.scaledBlendedMetricMatrix (I.initialParameter, y)) =ᶠ[𝓝 (0 : RealFourSpace)]
      frameOfMetric (fun y => I.scaledCoframe (I.initialParameter, y)) (coframeComplexSecondDeriv (fun y => I.scaledCoframe (I.initialParameter, y)) (fun y => I.scaledPotential (I.initialParameter, y))) := by
    filter_upwards [hball, hzeφ, hHl'] with ξ hξ h1 h2
    obtain ⟨k1, k2, -, -⟩ := key ξ hξ h1
    simp only [frameOfMetric, k1, k2, h2]
  have hF : g =ᶠ[𝓝 (0 : RealFourSpace)] fun y => halfLogDetSub (coframeComplexSecondDeriv (fun y => I.scaledCoframe (I.initialParameter, y)) (fun y => I.scaledPotential (I.initialParameter, y))) (fun y => I.scaledPotential (I.initialParameter, y)) y + 0 := by
    filter_upwards [hball, hzeφ, hHl'] with ξ hξ h1 h2
    obtain ⟨-, -, k3, k4⟩ := key ξ hξ h1
    rw [hg ξ hξ, add_zero, halfLogDetSub, ← h2]
    show (I.baseChartData I.initialParameter).logVolumeRatio I.exponent 0 (I.localChart ξ) = _
    rw [logVolumeRatio_eq_of_interpolationWeight_eq_one _ _ _ _ k4, halfLogDetSub, blendedMetricMatrix_eq_of_interpolationWeight_eq_one _ _ _ _ k4] at *
    have hdX := det_ne_zero_of_positive k3.1
    have hdS : I.scaling.det ≠ 0 := (ChartScaling.det_scaling_pos I hr'.ne' ha'.ne').ne'
    simp only [ScaledChart.scaledComplexSecondDerivMatrix, ScaledChart.scaledPotential, det_comp_eq_mul]
    rw [Real.log_mul hdS (mul_ne_zero hdX hdS), Real.log_mul hdX hdS, ChartScaling.det_scaling, Real.log_pow]
    have : I.scale * I.centerHeight * I.scale = I.scale ^ 2 * I.centerHeight := by ring
    rw [this]; push_cast; ring
  have hsmu : IsSmoothNear (fun y => I.scaledPotential (I.initialParameter, y)) 0 := by
    filter_upwards [htend.eventually (hu (I.initialParameter, 0) ⟨hσ0, h0⟩)] with ξ hξ
    exact hξ.comp ξ (contDiffAt_const.prodMk contDiffAt_id)
  have hpos : coframeComplexSecondDeriv (fun y => I.scaledCoframe (I.initialParameter, y)) (fun y => I.scaledPotential (I.initialParameter, y)) 0 ∈ posDefOperators := by
    have e1 : I.scaledComplexSecondDerivMatrix (I.initialParameter, 0) = coframeComplexSecondDeriv (fun y => I.scaledCoframe (I.initialParameter, y)) (fun y => I.scaledPotential (I.initialParameter, y)) 0 := hHl'.self_of_nhds
    have e2 : I.scaledBlendedMetricMatrix (I.initialParameter, 0) = I.scaledComplexSecondDerivMatrix (I.initialParameter, 0) := (key 0 h0 hzeφ.self_of_nhds).2.1
    have := (hHm (I.initialParameter, 0) ⟨hσ0, h0⟩).1
    rw [e2, e1] at this; exact this
  have hkv := (Fact.out : CoframeComplexSecondDerivCalculus).isApproxParallelComplexStructureAt_frameOfMetric (θ := fun y => I.scaledCoframe (I.initialParameter, y)) (Φ := Φ) (x := 0)
    (u := fun y => I.scaledPotential (I.initialParameter, y)) 0 hPrim hsmu hpos
  exact (curvatureConditionIsLocal_holds 0 hE hF).mpr hkv

end MonopoleEquations.SeamChartEstimates
