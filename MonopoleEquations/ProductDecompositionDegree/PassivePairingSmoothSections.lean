import MonopoleEquations.ProductDecompositionDegree.CircleFactorInnerProduct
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
theorem pairing_add_eq_inner_passive_infinitesimalAction_of_smooth (hE : ContinuousExtensionProperties) (hV : LevelCompletionExtendsSmoothData) (hGV : ScaledSystemValid) (hGD : GeometricSystemCorrespondence) (hPA : PassiveBlockFibreAlgebra)
    (hL : CompletedSpaceExtensionExists) (hK : BundleCocyclesOrthogonal) {S : CoupledTheoryData r s s₁ V V₁ W 𝒜} (hS : S.IsAdmissible) {Y : S.CompletedSpaceSplitting} (hY : Y.IsCompatible)
    {D : Y.ComponentData} (hD : Y.IsCompatibleData D) (w : S.bundle.configCocycle.smoothSections) (x' : S.passiveBundle.positiveActionCocycle.smoothSections) (ξ' : S.reducedBundle.adjointCocycle.smoothSections)
    (f' : (TransitionCocycle.trivial 𝒜 ℝ).smoothSections) :
    D.factorPairing (D.spinorPairingGauge (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) w)).2.2 (Y.passivePositiveScale.toCompletedLevel (7 + 1) x')) (S.subInfinitesimalScale.toCompletedLevel (7 + 2) ξ') +
      D.circlePairing (D.spinorPairingForm (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) w)).2.2 (Y.passivePositiveScale.toCompletedLevel (7 + 1) x')) (Y.functionScale.toCompletedLevel (7 + 2) f') =
    D.spinorInner (Y.passivePositiveScale.toCompletedLevel (7 + 1) x') (Y.productGaugeSystem.infinitesimalAction S.time (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) w)) (S.subInfinitesimalScale.toCompletedLevel (7 + 2) ξ', Y.functionScale.toCompletedLevel (7 + 2) f')).2.2 := by
  have hP : S.jointRepresentation.IsQuaternionicUnitary := hS.isSplitWithCircleFactor.isQuaternionicUnitary.1
  have h𝒮 : S.realization.scaledSystem.IsAdmissible := hGV X 𝒜 r s V S.jointRepresentation hP S.bundle S.path S.realization.scaledSystem S.realization.isGeometric
  obtain ⟨z₁, hz₁, -⟩ := hY.gaugeSplitting_surjective_on_smooth ξ' 0
  obtain ⟨z₂, hz₂, -⟩ := hY.gaugeSplitting_surjective_on_smooth 0 f'
  have hl : Y.infinitesimalEquiv (S.infinitesimalScale.toCompletedLevel (7 + 2) (z₁ + z₂)) = (S.subInfinitesimalScale.toCompletedLevel (7 + 2) ξ', Y.functionScale.toCompletedLevel (7 + 2) f') := by
    rw [map_add, map_add, hz₁, hz₂]; simp
  rw [productGaugeSystem_infinitesimalAction_eq, ContinuousLinearEquiv.symm_apply_apply, ← hl, ContinuousLinearEquiv.symm_apply_apply,
    infinitesimalAction_toCompletedLevel hE hV S.realization.scaledSystem h𝒮 S.timeSet S.realization.gaugeSystem S.realization.groupToAlgebra S.realization.isLevelCompletion]
  obtain ⟨φ₁, φ₂, es, es₂, hss⟩ := exists_passiveComponent_infinitesimalAction_apply hGD hPA hS hY w (z₁ + z₂)
  rw [es, es₂]
  obtain ⟨v, hv, ev⟩ := hD.isLinearData.neg_restrict_momentMap_isPointwiseBilinear φ₁ x'
  obtain ⟨v₂, hv₂, ev₂⟩ := hD.isLinearData.neg_complement_momentMap_isPointwiseBilinear φ₁ x'
  dsimp only at ev ev₂
  rw [ev, ev₂]
  obtain ⟨z₃, hz₃, -⟩ := hY.gaugeSplitting_surjective_on_smooth v v₂
  rw [hD.isLinearData.subtheoryGaugePairing_extends_neg_l2, hD.isLinearData.scalarGaugePairing_extends_neg_l2, hD.isLinearData.passiveInner_extends_l2]
  have p1 := restrict_eq_and_circleFactorCoord_eq_of_split hE hY z₁ ξ' 0 hz₁
  have p2 := restrict_eq_and_circleFactorCoord_eq_of_split hE hY z₂ 0 f' hz₂
  have p3 := restrict_eq_and_circleFactorCoord_eq_of_split hE hY z₃ v v₂ hz₃
  obtain ⟨p, hp⟩ := ((hL X 𝒜 (InfinitesimalGaugeAlgebra r s) S.bundle.adjointCocycle S.infinitesimalScale (hK X 𝒜 r s V S.jointRepresentation hP S.bundle).2.2.1 S.realization.isGeometric.infinitesimalScale_isEquivalent).1
    S.metric.frameGeometry 7 7).1 1
  have i1 : S.metric.frameGeometry.integral (fun a x => ⟪v.1 a x, ξ'.1 a x⟫) = S.metric.frameGeometry.integral (fun a x => ⟪z₃.1 a x, z₁.1 a x⟫) := by
    refine integral_congr _ fun a x hx => ?_
    exact inner_restrict_eq_inner_of_circleFactorCoord_eq_zero hPA hS _ _ _ _ (p1 a x hx).1 (p1 a x hx).2 (p3 a x hx).1
  have i2 : S.metric.frameGeometry.integral (fun a x => ⟪v₂.1 a x, f'.1 a x⟫) =
      S.metric.frameGeometry.integral (fun a x => ⟪z₃.1 a x, z₂.1 a x⟫) := by
    refine integral_congr _ fun a x hx => ?_
    exact inner_circleFactorCoord_eq_inner_of_restrict_eq_zero hPA hS _ _ _ _ (p2 a x hx).1 (p2 a x hx).2 (p3 a x hx).2
  have i3 : S.metric.frameGeometry.integral (fun a x => ⟪x'.1 a x, φ₂.1 a x⟫) =
      -S.metric.frameGeometry.integral (fun a x => ⟪z₃.1 a x, (z₁ + z₂).1 a x⟫) := by
    rw [← familyIntegral_neg]
    refine integral_congr _ fun a x hx => ?_
    rw [hss a x hx]
    exact inner_passiveAction_eq_neg_inner_of_eq_neg_moment hPA hS _ _ _ _ ((p3 a x hx).1.trans (hv a x hx)) ((p3 a x hx).2.trans (hv₂ a x hx))
  have i4 := hp z₃ (z₁ + z₂)
  rw [map_add, map_add, hp z₃ z₁, hp z₃ z₂] at i4
  rw [i1, i2, i3]
  linarith
end InfinitesimalActionAdjoint
end MonopoleEquations
