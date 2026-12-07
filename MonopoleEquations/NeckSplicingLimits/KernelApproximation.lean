import MonopoleEquations.NeckSplicingLimits.ThickenedAdjointOperatorNorm
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

theorem approxKernelNearKernel [Fact UniformEllipticEstimate] [Fact ThickenedAdjointAlternative] [Fact DeformationOperatorGlobalProperties] [Fact WordValuesAreSections] [Fact IntegralPropertiesHold]
    [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] : ApproxKernelNearKernel := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p ι l k z T S g m zv lam gv κ H
  obtain ⟨C, hC⟩ := (Fact.out : UniformEllipticEstimate) r s V X P 𝒜 B hB 𝒟 hS p ι l k z T S g m zv lam gv κ H
  refine ⟨max C 0, ?_⟩
  filter_upwards [hC, H.isJetBoundedFamily] with n hCn hfam
  intro η ϖ hAK
  have hc : (𝒟.metric (z n).time).IsSmoothConfigurationSection (z n).configuration := ⟨hfam.1.isSmoothConfiguration, hfam.1.matterField_mem_smoothSections⟩
  obtain ⟨-, -, hF⟩ := (Fact.out : ThickenedAdjointAlternative) r s V X P 𝒜 B (𝒟.metric (z n).time) hS.isAdmissible p (z n).configuration H.thickening_isAdmissible hc
  obtain ⟨ϖ₀, hϖ₀, u, hu, hD, hpr⟩ := hF ϖ hAK.1
  refine ⟨ϖ₀, hϖ₀, ?_⟩
  have eN := ThickenedAdjointPairing.blockInner_self_eq_l2NormSq_add_sq hS.isAdmissible (𝒟.metric (z n).time) p (z n).configuration (ϖ - ϖ₀) u
    (Submodule.sub_mem _ hAK.1 hϖ₀.1) hD (fun i => (hpr i).1) (fun i => (hpr i).2)
  have eT := ThickenedAdjointPairing.l2Inner_thickenedAdjointOperator_eq_l2NormSq_add_sq hS.isAdmissible (𝒟.metric (z n).time) p (z n).configuration H.thickening_isAdmissible hc ϖ ϖ₀ u hAK.1 hϖ₀ hu hD
    (fun i => (hpr i).1) (fun i => (hpr i).2)
  set R := (𝒟.metric (z n).time).l2NormSq ((𝒟.metric (z n).time).localDeformationOperator (z n).configuration.potential u) +
    ∑ i, (p.spinorWordProjection (𝒟.metric (z n).time) (z n).configuration u i ^ 2 + p.formWordProjection (𝒟.metric (z n).time) (z n).configuration u i ^ 2) with hR
  have hR0 : 0 ≤ R := by
    refine add_nonneg ?_ (Finset.sum_nonneg fun i _ => by positivity)
    exact (ThickenedAdjointPairing.integralPropertiesHold _).integral_nonneg fun a x _ => by positivity
  have hsq : R ^ 2 ≤ η ^ 2 * (C * R) := by
    rw [← eT]
    exact (hAK.2 u hu).trans (mul_le_mul_of_nonneg_left (eT ▸ hCn u hu) (sq_nonneg η))
  rw [eN]
  rcases hR0.eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg (le_max_right _ _) (sq_nonneg η)
  · have : R ≤ η ^ 2 * C := by
      have h' : R * R ≤ (η ^ 2 * C) * R := by nlinarith
      exact le_of_mul_le_mul_right h' hpos
    nlinarith [le_max_left C 0, sq_nonneg η]

instance instFactKernelApproximation
    [Fact UniformEllipticEstimate] [Fact ThickenedAdjointAlternative] [Fact DeformationOperatorGlobalProperties] [Fact WordValuesAreSections] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus]
    [Fact HasAssociatedBundleCocycles] : Fact ApproxKernelNearKernel := ⟨approxKernelNearKernel⟩

end MonopoleEquations
