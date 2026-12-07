import MonopoleEquations.ProductDecompositionDegree.SmoothGaugeRestrictionExistence
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeActionRestriction

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {S : CoupledTheoryData r s s₁ V V₁ W 𝒜}

set_option maxHeartbeats 1600000 in
theorem configEquiv_fst_act_zero [Fact ContinuousExtensionProperties] [Fact ScaledSystemValid] [Fact LevelCompletionExtendsSmoothData] [Fact GeometricSystemCorrespondence] [Fact SolutionsRestrictToSubrepresentation] [Fact BundlesRestrictAndExtend] [Fact PassiveBlockFibreAlgebra] [Fact GaugeGroupSurjective] [ConnectedSpace X]
    (hS : S.IsAdmissible) {Y : S.CompletedSpaceSplitting} (hY : Y.IsCompatible) (γ : S.realization.gaugeGroup) {γ₁ : S.reducedRealization.gaugeGroup}
    (hγ₁ : S.reducedRealization.gaugeGroupValue γ₁ = Y.algebraRestriction (S.realization.groupToAlgebra γ)) :
    (Y.configEquiv (S.realization.gaugeSystem.action S.time γ 0)).1 = S.reducedRealization.gaugeSystem.action S.reducedTime γ₁ 0 := by
  have hGr : GaugeGroupSurjective := @Fact.out GaugeGroupSurjective _
  obtain ⟨hg1, -, hg3⟩ := hGr X 𝒜 ‹_› r s s₁ V V₁ W S hS Y hY
  let Nb : S.algebraScale.CompletedLevel (7 + 2) → S.configScale.CompletedLevel (7 + 1) := fun v => S.realization.scaledSystem.formScale.bilinearExtension S.algebraScale S.configScale (7 + 1) (7 + 2) (7 + 1)
    S.realization.scaledSystem.derivCoupling (S.algebraScale.continuousExtension S.realization.scaledSystem.formScale (7 + 2) (7 + 1) (S.realization.scaledSystem.covDeriv S.time) v) v
  have hNb : Continuous Nb := ((S.realization.scaledSystem.formScale.bilinearExtension S.algebraScale S.configScale (7 + 1) (7 + 2) (7 + 1) S.realization.scaledSystem.derivCoupling).continuous.comp
    (S.algebraScale.continuousExtension S.realization.scaledSystem.formScale (7 + 2) (7 + 1) (S.realization.scaledSystem.covDeriv S.time)).continuous).clm_apply continuous_id
  have hact : ∀ γ, S.realization.gaugeSystem.action S.time γ 0 = Nb (S.realization.groupToAlgebra γ) := fun γ => by
    rw [S.realization.isLevelCompletion.action_eq, map_zero, zero_add]
  let Nb₁ : S.subAlgebraScale.CompletedLevel (7 + 2) → S.subConfigScale.CompletedLevel (7 + 1) := fun v => S.reducedRealization.scaledSystem.formScale.bilinearExtension S.subAlgebraScale S.subConfigScale (7 + 1) (7 + 2)
    (7 + 1) S.reducedRealization.scaledSystem.derivCoupling (S.subAlgebraScale.continuousExtension S.reducedRealization.scaledSystem.formScale (7 + 2) (7 + 1) (S.reducedRealization.scaledSystem.covDeriv S.reducedTime) v) v
  have hNb₁ : Continuous Nb₁ := ((S.reducedRealization.scaledSystem.formScale.bilinearExtension S.subAlgebraScale S.subConfigScale (7 + 1) (7 + 2) (7 + 1)
    S.reducedRealization.scaledSystem.derivCoupling).continuous.comp (S.subAlgebraScale.continuousExtension S.reducedRealization.scaledSystem.formScale (7 + 2) (7 + 1) (S.reducedRealization.scaledSystem.covDeriv S.reducedTime)).continuous).clm_apply
    continuous_id
  have hact₁ : ∀ γ₁, S.reducedRealization.gaugeSystem.action S.reducedTime γ₁ 0 = Nb₁ (S.reducedRealization.gaugeGroupValue γ₁) := fun γ₁ => by
    rw [S.reducedRealization.isLevelCompletion.action_eq, map_zero, zero_add]
  have key := hg3 (S.subConfigScale.CompletedLevel (7 + 1)) (fun v => (Y.configEquiv (Nb v)).1) (fun v => Nb₁ (Y.algebraRestriction v))
    (continuous_fst.comp (Y.configEquiv.continuous.comp hNb)) (hNb₁.comp Y.algebraRestriction.continuous)
    (fun g w γ' hg hw hγ' => ?_) γ
  · exact (congrArg (fun z => (Y.configEquiv z).1) (hact γ)).trans
      (key.trans ((congrArg Nb₁ hγ₁).symm.trans (hact₁ γ₁).symm))
  · obtain ⟨γ₁', hγ₁'⟩ := hg1 γ'
    obtain ⟨w₁, hsm⟩ := exists_smoothGaugeWithRestriction hS hY hg hw hγ' hγ₁'
    exact (congrArg (fun z => (Y.configEquiv z).1) (hact γ')).symm.trans
      ((configEquiv_fst_act_zero_of_smoothGauge hS hY hsm).trans ((hact₁ γ₁').trans (congrArg Nb₁ hγ₁')))

set_option maxHeartbeats 1600000 in
theorem configEquiv_snd_snd_act_zero [Fact ContinuousExtensionProperties] [Fact ScaledSystemValid] [Fact LevelCompletionExtendsSmoothData] [Fact GeometricSystemCorrespondence] [Fact SolutionsRestrictToSubrepresentation] [Fact BundlesRestrictAndExtend] [Fact PassiveBlockFibreAlgebra] [Fact GaugeGroupSurjective] [ConnectedSpace X]
    (hS : S.IsAdmissible) {Y : S.CompletedSpaceSplitting} (hY : Y.IsCompatible) (γ : S.realization.gaugeGroup) :
    (Y.configEquiv (S.realization.gaugeSystem.action S.time γ 0)).2.2 = 0 := by
  have hGr : GaugeGroupSurjective := @Fact.out GaugeGroupSurjective _
  obtain ⟨hg1, -, hg3⟩ := hGr X 𝒜 ‹_› r s s₁ V V₁ W S hS Y hY
  let Nb : S.algebraScale.CompletedLevel (7 + 2) → S.configScale.CompletedLevel (7 + 1) := fun v => S.realization.scaledSystem.formScale.bilinearExtension S.algebraScale S.configScale (7 + 1) (7 + 2) (7 + 1)
    S.realization.scaledSystem.derivCoupling (S.algebraScale.continuousExtension S.realization.scaledSystem.formScale (7 + 2) (7 + 1) (S.realization.scaledSystem.covDeriv S.time) v) v
  have hNb : Continuous Nb := ((S.realization.scaledSystem.formScale.bilinearExtension S.algebraScale S.configScale (7 + 1) (7 + 2) (7 + 1) S.realization.scaledSystem.derivCoupling).continuous.comp
    (S.algebraScale.continuousExtension S.realization.scaledSystem.formScale (7 + 2) (7 + 1) (S.realization.scaledSystem.covDeriv S.time)).continuous).clm_apply continuous_id
  have hact : ∀ γ, S.realization.gaugeSystem.action S.time γ 0 = Nb (S.realization.groupToAlgebra γ) := fun γ => by
    rw [S.realization.isLevelCompletion.action_eq, map_zero, zero_add]
  have key := hg3 (Y.passivePositiveScale.CompletedLevel (7 + 1)) (fun v => (Y.configEquiv (Nb v)).2.2) (fun _ => 0)
    (continuous_snd.comp (continuous_snd.comp (Y.configEquiv.continuous.comp hNb))) continuous_const
    (fun g w γ' hg hw hγ' => ?_) γ
  · exact (congrArg (fun z => (Y.configEquiv z).2.2) (hact γ)).trans key
  · obtain ⟨γ₁', hγ₁'⟩ := hg1 γ'
    obtain ⟨w₁, hsm⟩ := exists_smoothGaugeWithRestriction hS hY hg hw hγ' hγ₁'
    exact (congrArg (fun z => (Y.configEquiv z).2.2) (hact γ')).symm.trans (configEquiv_snd_snd_act_zero_of_smoothGauge hS hY hsm)

end GaugeActionRestriction
end MonopoleEquations
