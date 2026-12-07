import MonopoleEquations.ProductDecompositionDegree.DeltaInfinitesimalActionIntegralIdentity
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace InfinitesimalActionAdjoint

variable {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}

set_option maxHeartbeats 1600000 in
theorem reducedPairing_delta_eq_inner_infinitesimalAction (hE : ContinuousExtensionProperties) (hV : LevelCompletionExtendsSmoothData) (hF : DeformationOperatorSplitting) (hGV : ScaledSystemValid) (S : CoupledTheoryData r s s₁ V V₁ W 𝒜)
    (hS : S.IsAdmissible) (Y : S.CompletedSpaceSplitting) (D : Y.ComponentData) (hD : Y.IsCompatibleData D) (y u : S.subConfigScale.CompletedLevel (7 + 1)) (ξ : S.subInfinitesimalScale.CompletedLevel (7 + 2)) :
    D.factorPairing ((S.reducedRealization.perturbedSystem S.pointwisePerturbation S.reducedDomain).gaugeFixing S.reducedTime y u) ξ = D.factorInner u ((S.reducedRealization.perturbedSystem S.pointwisePerturbation S.reducedDomain).infinitesimalAction S.reducedTime y ξ) := by
  have hP₁ : S.reducedRep.IsQuaternionicUnitary := hS.isSplitWithCircleFactor.isQuaternionicUnitary.2.1
  have h𝒮 : S.reducedRealization.scaledSystem.IsAdmissible := hGV X 𝒜 r s₁ V₁ S.reducedRep hP₁ S.reducedBundle S.reducedPath S.reducedRealization.scaledSystem S.reducedRealization.isGeometric
  show D.factorPairing (S.reducedRealization.gaugeSystem.gaugeFixing S.reducedTime y u) ξ = D.factorInner u (S.reducedRealization.gaugeSystem.infinitesimalAction S.reducedTime y ξ)
  refine dualPairing_eq_inner_of_smooth hE hV S.reducedRealization.scaledSystem h𝒮 S.reducedTimeSet S.reducedRealization.gaugeSystem S.reducedRealization.gaugeGroupValue S.reducedRealization.isLevelCompletion S.reducedTime D.factorPairing D.factorInner ?_ y u ξ
  intro w v ζ
  have he : ∀ a, ∀ x ∈ 𝒜.chartTarget a, S.metric.frameGeometry.frame a x = S.reducedMetric.frameGeometry.frame a x := fun a x hx => (hS.frame_eqOnTargets.1 a hx).symm
  have k1 := integral_congr_of_frame_eqOn S.metric.frameGeometry S.reducedMetric.frameGeometry he (fun a x => ⟪(S.reducedRealization.scaledSystem.sliceOperator S.reducedTime w v).1 a x, ζ.1 a x⟫)
  have k2 := integral_congr_of_frame_eqOn S.metric.frameGeometry S.reducedMetric.frameGeometry he (fun a x => ⟪v.1 a x, (S.reducedRealization.scaledSystem.infinitesimalAction S.reducedTime w ζ).1 a x⟫)
  have key := integral_inner_delta_eq_neg_integral_inner_infinitesimalAction hF S.reducedRep hP₁ S.reducedBundle S.reducedPath S.reducedRealization.scaledSystem S.reducedRealization.isGeometric S.reducedTime w v ζ
  rw [hD.isLinearData.subtheoryGaugePairing_extends_neg_l2, hD.isLinearData.subtheoryInner_extends_l2, k1, k2]
  change -1 * S.reducedMetric.frameGeometry.integral _ = 1 * S.reducedMetric.frameGeometry.integral _
  rw [key]; ring
end InfinitesimalActionAdjoint
end MonopoleEquations
