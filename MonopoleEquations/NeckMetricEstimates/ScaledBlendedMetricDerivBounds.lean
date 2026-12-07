import MonopoleEquations.NeckMetricEstimates.DepthRatioDerivBounds
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledChartComparisonBounds
open HolomorphicMapRealForm BubbleGluing

variable {κ A CB r : ℝ}

theorem hasUniformDerivBounds_fderivLogScales (hS : UniformScaledChartBounds κ A CB r) (a : Fin 4) :
    HasUniformDerivBounds 13 (fun _ : AdmissibleChart κ A CB r => ball (0 : RealFourSpace) 1) 1 (fun I => ScaledCuspChart.fderivLogScales I.1 a) := by
  have := ((HasUniformDerivBounds.succ_iff _).1 (hS.2.1 a)).2
  refine this.congr_eventuallyEq fun I ξ _ => Filter.Eventually.of_forall fun y => ?_
  simp only [ScaledCuspChart.fderivLogScales]; rw [fderiv_sub_const]; rfl

theorem hasUniformDerivBounds_normalCovectorDivWidth (hS : UniformScaledChartBounds κ A CB r) (hP : ProfileJetBounds) :
    HasUniformDerivBounds 13 (fun _ : AdmissibleChart κ A CB r => ball (0 : RealFourSpace) 1) 1 (fun I => ScaledCuspChart.normalCovectorDivWidth I.1) := by
  obtain ⟨h0, h1⟩ := hasUniformDerivBounds_depth_ratios hS hP
  have hmu := hS.2.2.2.1
  have T1 := hasUniformDerivBounds_bilinear_apply (ContinuousLinearMap.lsmul ℝ ℝ) (hasUniformDerivBounds_of_le_order hmu (by norm_num)) (hasUniformDerivBounds_fderivLogScales hS 3)
  have T2 := hasUniformDerivBounds_bilinear_apply (ContinuousLinearMap.lsmul ℝ ℝ) (hasUniformDerivBounds_of_le_order h0 (by norm_num)) (hasUniformDerivBounds_fderivLogScales hS 0)
  have T3 := hasUniformDerivBounds_bilinear_apply (ContinuousLinearMap.lsmul ℝ ℝ) (hasUniformDerivBounds_of_le_order h1 (by norm_num)) (hasUniformDerivBounds_fderivLogScales hS 1)
  refine ((T1.sub T2).sub T3).congr_eventuallyEq fun I ξ _ => Filter.Eventually.of_forall fun y => ?_
  simp [ScaledCuspChart.normalCovectorDivWidth]

theorem scaledBlendedMetricMatrix_eventuallyEq_weighted_add (hS : UniformScaledChartBounds κ A CB r) (hT : UniformScaledCoframeBounds κ A CB r) (hP : ProfileJetBounds) (hr : 0 < r) (hr4 : r ≤ 1 / 4)
    (I : AdmissibleChart κ A CB r) {z : ℝ × RealFourSpace} (hz : z ∈ I.1.domain) :
    I.1.scaledBlendedMetricMatrix =ᶠ[𝓝 z] fun w => I.1.bubblingData.interpolationWeight I.1.exponent (I.1.chartMap w.2) • I.1.scaledComplexSecondDerivMatrix w + (1 - I.1.bubblingData.interpolationWeight I.1.exponent (I.1.chartMap w.2)) • ScaledCuspChart.normalPart I.1 w := by
  obtain ⟨-, hη, -, ⟨c, hc, hlow⟩, -⟩ := hT
  have hsm : IsSmoothNear I.1.scaledWidthShiftedCoframe z := hη.1 I z hz
  have hcont : ContinuousAt (fun w => (I.1.scaledWidthShiftedCoframe w).det) z :=
    ContinuousLinearMap.continuous_det.continuousAt.comp hsm.self_of_nhds.continuousAt
  have hdet : (I.1.scaledWidthShiftedCoframe z).det ≠ 0 := InvertibleOperatorSmoothness.det_ne_zero_of_lower_bound hc (fun v => (hlow I z hz v).2)
  have hev : ∀ᶠ w in 𝓝 z, (I.1.scaledWidthShiftedCoframe w).det ≠ 0 := hcont.eventually_ne hdet
  have hball : ∀ᶠ w in 𝓝 z, w.2 ∈ ball (0 : RealFourSpace) 1 :=
    (continuous_snd.tendsto z).eventually (isOpen_ball.mem_nhds hz.2)
  filter_upwards [hev, hball] with w hw1 hw2
  obtain ⟨hd, hinv, -, ha0, -, -, -⟩ := differentiableAt_localChart_and_bounds hS hr hr4 I hw2
  have hPt := ((hS.1 I).2.2.2.2 w.2 hw2).2.2.2.1 I.1.initialParameter I.2.time_mem_window
  have hr0 : I.1.scale ≠ 0 := by rw [I.2.numericalHypotheses_and_params_eq.2.2.2]; exact hr.ne'
  exact ScaledCuspChart.scaledBlendedMetricMatrix_eq_weighted_add I.1 I.2.numericalHypotheses_and_params_eq.1 hP I.1.initialParameter hd hinv (InvertibleOperatorSmoothness.isInvertible_of_det_ne_zero hw1) hr0 (by linarith) hPt

theorem hasUniformDerivBounds_scaledBlendedMetricMatrix [hL : Fact CoframeComplexSecondDerivCalculus] (hS : UniformScaledChartBounds κ A CB r) (hT : UniformScaledCoframeBounds κ A CB r) (hP : ProfileJetBounds) (hr : 0 < r)
    (hr4 : r ≤ 1 / 4) : HasUniformDerivBounds 12 (fun I : AdmissibleChart κ A CB r => I.1.domain) 1 (fun I => I.1.scaledBlendedMetricMatrix) := by
  obtain ⟨hth, hη, hu, ⟨c, hc, hlow⟩, hrest⟩ := hT
  have hST : ∀ I : AdmissibleChart κ A CB r, MapsTo Prod.snd I.1.domain (ball (0 : RealFourSpace) 1) := fun I z hz => hz.2
  have hlt := hasUniformDerivBounds_comp_snd (k := 12) (hasUniformDerivBounds_normalCovectorDivWidth hS hP) hST
  have hD1 := hasUniformDerivBounds_comp_snd (k := 12) (hasUniformDerivBounds_fderivLogScales hS 1) hST
  have hinv : HasUniformDerivBounds 13 (fun I : AdmissibleChart κ A CB r => I.1.domain) 1 (fun I w => (I.1.scaledWidthShiftedCoframe w).inverse) :=
    ((uniformBoundsInvLogDetInvSqrt 13 _ 1 c _ (fun I => I.1.scaledWidthShiftedCoframe) hc hη).1 (fun I z hz v => (hlow I z hz v).2)).1
  have hlt' := hasUniformDerivBounds_bilinear_apply (ContinuousLinearMap.compL ℝ RealFourSpace RealFourSpace ℝ) hlt hinv
  have hD1' := hasUniformDerivBounds_bilinear_apply (ContinuousLinearMap.compL ℝ RealFourSpace RealFourSpace ℝ) hD1 hinv
  obtain ⟨Lm, hLm⟩ := complexSecondDerivCalculus_holds.exists_bilinear_complexSymmProduct
  have hNP : HasUniformDerivBounds 13 (fun I : AdmissibleChart κ A CB r => I.1.domain) 1 (fun I => ScaledCuspChart.normalPart I.1) := by
    refine ((hasUniformDerivBounds_bilinear_apply Lm hlt' hlt').add (hasUniformDerivBounds_bilinear_apply Lm hD1' hD1')).congr_eventuallyEq fun I z _ => Filter.Eventually.of_forall fun w => ?_
    simp [ScaledCuspChart.normalPart, hLm]
  have hze := hasUniformDerivBounds_comp_snd (k := 12) (hasUniformDerivBounds_of_le_order hS.2.2.1 (by norm_num : 13 ≤ 14)) hST
  have hHl : HasUniformDerivBounds 12 (fun I : AdmissibleChart κ A CB r => I.1.domain) 1 (fun I => I.1.scaledComplexSecondDerivMatrix) :=
    ((hL.out.hasUniformDerivBounds 12 (fun I : AdmissibleChart κ A CB r => I.1.domain) 1 (fun I => I.1.scaledCoframe) (fun I => I.1.scaledPotential) c hc hth
      (fun I z hz v => (hlow I z hz v).1) hu).1).congr_eventuallyEq fun I z hz => ((hrest I).2 z hz).1
  have hG := (hasUniformDerivBounds_bilinear_apply (ContinuousLinearMap.lsmul ℝ ℝ) (hasUniformDerivBounds_of_le_order hze (by norm_num)) hHl).add
    (hasUniformDerivBounds_bilinear_apply (ContinuousLinearMap.lsmul ℝ ℝ) ((hasUniformDerivBounds_const_one 12 _).sub (hasUniformDerivBounds_of_le_order hze (by norm_num))) (hasUniformDerivBounds_of_le_order hNP (by norm_num)))
  refine hG.congr_eventuallyEq fun I z hz => ?_
  refine (scaledBlendedMetricMatrix_eventuallyEq_weighted_add hS ⟨hth, hη, hu, ⟨c, hc, hlow⟩, hrest⟩ hP hr hr4 I hz).trans (Filter.Eventually.of_forall fun w => ?_)
  simp only [ContinuousLinearMap.lsmul_apply]

end ScaledChartComparisonBounds
end MonopoleEquations
