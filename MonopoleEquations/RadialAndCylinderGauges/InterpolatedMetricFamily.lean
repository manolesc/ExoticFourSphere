import MonopoleEquations.RadialAndCylinderGauges.InterpolatedWarpedMetricScalarCurvature
open scoped ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace InterpolatedWarpedMetric
open PlanarFieldEquations

theorem conformalCoordChange_neg_warpedMetric {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ConformalCoordChange puncturedPlane (warpedMetric τ) puncturedPlane (warpedMetric τ) (fun z => -z) (fun _ => -Real.pi) where
  isSmoothPositiveOn_source := warpedMetric_isSmoothPositiveOn_puncturedPlane hτ
  isSmoothPositiveOn_target := warpedMetric_isSmoothPositiveOn_puncturedPlane hτ
  differentiableOn := differentiable_neg.differentiableOn
  mapsTo := fun z hz => by
    simp only [puncturedPlane, Set.mem_compl_iff, Set.mem_singleton_iff, neg_eq_zero] at hz ⊢; exact hz
  contDiffOn_arg := contDiffOn_const
  deriv_eq := fun z _ => by
    rw [warpedMetric_logConformalFactor_neg, sub_self, Real.exp_zero]
    simp [Complex.exp_neg, Complex.exp_pi_mul_I]
  firstFiberWarp_eq := fun z _ => (warpedMetric_firstFiberWarp_neg τ z).symm
  secondFiberWarp_eq := fun z _ => (warpedMetric_secondFiberWarp_neg τ z).symm

end InterpolatedWarpedMetric
open PlanarFieldEquations InterpolatedWarpedMetric

theorem interpolatedMetricFamilyProperties_holds [Fact WarpedCurvatureDivergenceFormulas] : InterpolatedMetricFamilyProperties := by
  refine ⟨contDiff_radialCutoff, fun z => ⟨radialCutoff_nonneg z, radialCutoff_le_one z, radialCutoff_eq_one_of_norm_le, radialCutoff_eq_zero_of_one_le_norm, radialCutoff_neg z, radialCutoff_negConj z⟩,
    hyperbolicPlaneProductMetric_isSmoothPositiveOn_univ, warpedMetric_one, fun z => ⟨scalarCurvature_hyperbolicPlaneProductMetric z, ?_, rfl⟩, fun τ hτ => ⟨warpedMetric_isSmoothPositiveOn_puncturedPlane hτ, contDiff_firstFiberWarp τ, contDiff_secondFiberWarp τ, conformalCoordChange_neg_warpedMetric hτ,
    fun z => ⟨fun h => ⟨logConformalFactor_eq_zero_of_one_le_norm τ h, firstFiberWarp_eq_cosh_of_one_le_norm τ h, secondFiberWarp_eq_cosh_of_one_le_norm τ h⟩, fun h => scalarCurvature_warpedMetric_of_one_lt_norm hτ h,
      fun hz h => exp_logConformalFactor_of_norm_le_half τ hz h, fun h => ⟨firstFiberWarp_eq_of_norm_le_half τ h, secondFiberWarp_eq_of_norm_le_half τ h⟩, one_le_firstFiberWarp hτ z, one_le_secondFiberWarp hτ z, fiberWarpProduct_le_coshWeight hτ z,
      warpedMetric_logConformalFactor_nonneg hτ z, warpedMetric_logConformalFactor_negConj τ z, warpedMetric_firstFiberWarp_negConj τ z, warpedMetric_secondFiberWarp_negConj τ z⟩⟩, exists_uniform_scalarCurvature_bound_puncturedPlane, exists_uniform_bound_iteratedFDerivNorm_and_le_mul_norm, contDiffOn_warpedMetric_components⟩
  show Real.exp (2 * (0 : ℝ)) * (Real.cosh z.re * Real.cosh z.im) = Real.cosh z.re * Real.cosh z.im
  simp

instance instFactInterpolatedMetricFamilyProperties [Fact WarpedCurvatureDivergenceFormulas] : Fact InterpolatedMetricFamilyProperties := ⟨interpolatedMetricFamilyProperties_holds⟩

end MonopoleEquations
