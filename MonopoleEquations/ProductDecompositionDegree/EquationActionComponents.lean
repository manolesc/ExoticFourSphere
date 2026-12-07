import MonopoleEquations.ProductDecompositionDegree.SmoothGaugeWithRestriction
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
theorem equationEquiv_fst_action_of_smoothGauge [Fact ContinuousExtensionProperties] [Fact ScaledSystemValid] [Fact FibreAlgebraOperationsContinuousLinear] [Fact PassiveBlockFibreAlgebra] (hS : S.IsAdmissible) {Y : S.CompletedSpaceSplitting}
    (hY : Y.IsCompatible) {γ : S.realization.gaugeGroup} {γ₁ : S.reducedRealization.gaugeGroup} {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {w : S.bundle.fibreAlgebraCocycle.smoothSections} {w₁ : S.reducedBundle.fibreAlgebraCocycle.smoothSections}
    (h : SmoothGaugeWithRestriction S γ γ₁ g w w₁) (y : S.equationScale.CompletedLevel 7) :
    (Y.equationEquiv (S.realization.gaugeSystem.equationAction γ y)).1 = S.reducedRealization.gaugeSystem.equationAction γ₁ (Y.equationEquiv y).1 := by
  have key := map_apply_comm_of_pointwise hY.equationEquiv_subsystem_extends (S.realization.gaugeSystem.equationAction γ) (S.realization.scaledSystem.equationRep w) (equationAction_toCompletedLevel (realization_scaledSystem_valid hS) S.realization.isLevelCompletion h.realization_eq_toCompletedLevel)
    (S.reducedRealization.gaugeSystem.equationAction γ₁) (S.reducedRealization.scaledSystem.equationRep w₁) (equationAction_toCompletedLevel (reducedRealization_scaledSystem_valid hS) S.reducedRealization.isLevelCompletion h.reducedRealization_eq_toCompletedLevel) (fun u v hv a x hx => by
      rw [S.realization.isGeometric.equationRep_apply w u a x hx, S.reducedRealization.isGeometric.equationRep_apply w₁ v a x hx, hv a x hx, h.section_eq_tup a x hx, h.reducedSection_eq_tup_res a x hx]
      exact restrict_actOnEquation hS.isSplitWithCircleFactor _ _)
  have hc1 : Continuous fun y : S.equationScale.CompletedLevel 7 => (Y.equationEquiv (S.realization.gaugeSystem.equationAction γ y)).1 :=
    continuous_fst.comp (Y.equationEquiv.continuous.comp (S.realization.gaugeSystem.equationAction γ).continuous)
  have hc2 : Continuous fun y : S.equationScale.CompletedLevel 7 => S.reducedRealization.gaugeSystem.equationAction γ₁ (Y.equationEquiv y).1 :=
    (S.reducedRealization.gaugeSystem.equationAction γ₁).continuous.comp (continuous_fst.comp Y.equationEquiv.continuous)
  exact congrFun ((denseRange_toCompletedLevel S.equationScale 7).equalizer hc1 hc2 (funext key)) y

set_option maxHeartbeats 1600000 in
theorem equationEquiv_snd_fst_action_of_smoothGauge [Fact ContinuousExtensionProperties] [Fact ScaledSystemValid] [Fact FibreAlgebraOperationsContinuousLinear] [Fact PassiveBlockFibreAlgebra] (hS : S.IsAdmissible) {Y : S.CompletedSpaceSplitting}
    (hY : Y.IsCompatible) {γ : S.realization.gaugeGroup} {γ₁ : S.reducedRealization.gaugeGroup} {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {w : S.bundle.fibreAlgebraCocycle.smoothSections} {w₁ : S.reducedBundle.fibreAlgebraCocycle.smoothSections}
    (h : SmoothGaugeWithRestriction S γ γ₁ g w w₁) (y : S.equationScale.CompletedLevel 7) :
    (Y.equationEquiv (S.realization.gaugeSystem.equationAction γ y)).2.1 = (Y.equationEquiv y).2.1 := by
  have key := map_apply_comm_of_pointwise hY.equationEquiv_selfDual_extends (S.realization.gaugeSystem.equationAction γ) (S.realization.scaledSystem.equationRep w) (equationAction_toCompletedLevel (realization_scaledSystem_valid hS) S.realization.isLevelCompletion h.realization_eq_toCompletedLevel)
    id id (fun _ => rfl) (fun u v hv a x hx => by
      rw [S.realization.isGeometric.equationRep_apply w u a x hx, id, hv a x hx, h.section_eq_tup a x hx]
      exact circleComponent_actOnEquation_of_mem_unitary hS.isSplitWithCircleFactor (h.isGauge.mem_unitary a x hx) _)
  have hc1 : Continuous fun y : S.equationScale.CompletedLevel 7 => (Y.equationEquiv (S.realization.gaugeSystem.equationAction γ y)).2.1 :=
    continuous_fst.comp (continuous_snd.comp (Y.equationEquiv.continuous.comp (S.realization.gaugeSystem.equationAction γ).continuous))
  have hc2 : Continuous fun y : S.equationScale.CompletedLevel 7 => (Y.equationEquiv y).2.1 :=
    continuous_fst.comp (continuous_snd.comp Y.equationEquiv.continuous)
  exact congrFun ((denseRange_toCompletedLevel S.equationScale 7).equalizer hc1 hc2 (funext key)) y

set_option maxHeartbeats 1600000 in
theorem equationEquiv_snd_snd_action_of_smoothGauge [Fact ContinuousExtensionProperties] [Fact ScaledSystemValid] [Fact FibreAlgebraOperationsContinuousLinear] [Fact PassiveBlockFibreAlgebra] (hS : S.IsAdmissible) {Y : S.CompletedSpaceSplitting}
    (hY : Y.IsCompatible) {γ : S.realization.gaugeGroup} {γ₁ : S.reducedRealization.gaugeGroup} {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {w : S.bundle.fibreAlgebraCocycle.smoothSections} {w₁ : S.reducedBundle.fibreAlgebraCocycle.smoothSections}
    (h : SmoothGaugeWithRestriction S γ γ₁ g w w₁) (y : S.equationScale.CompletedLevel 7) :
    (Y.equationEquiv (S.realization.gaugeSystem.equationAction γ y)).2.2 = (Y.equationEquiv (S.realization.gaugeSystem.equationAction γ (Y.equationEquiv.symm (0, 0, (Y.equationEquiv y).2.2)))).2.2 := by
  have key := snd_snd_map_eq_map_symm_snd_snd_of_pointwise Y.equationEquiv hY.equationEquiv_passive_extends hY.equationSplitting_surjective_on_smooth (injective_toCompletedLevel Y.passiveNegativeScale 7) (S.realization.gaugeSystem.equationAction γ) (S.realization.scaledSystem.equationRep w)
    (equationAction_toCompletedLevel (realization_scaledSystem_valid hS) S.realization.isLevelCompletion h.realization_eq_toCompletedLevel) (fun a x v => S.passiveRep.groupAction (g a x) v) (fun u a x hx => by
      beta_reduce
      rw [S.realization.isGeometric.equationRep_apply w u a x hx, h.section_eq_tup a x hx]
      exact passiveProjection_actOnEquation hS.isSplitWithCircleFactor _ _)
  have hc1 : Continuous fun y : S.equationScale.CompletedLevel 7 => (Y.equationEquiv (S.realization.gaugeSystem.equationAction γ y)).2.2 :=
    continuous_snd.comp (continuous_snd.comp (Y.equationEquiv.continuous.comp (S.realization.gaugeSystem.equationAction γ).continuous))
  have hc2 : Continuous fun y : S.equationScale.CompletedLevel 7 =>
      (Y.equationEquiv (S.realization.gaugeSystem.equationAction γ (Y.equationEquiv.symm (0, 0, (Y.equationEquiv y).2.2)))).2.2 := by
    refine continuous_snd.comp (continuous_snd.comp (Y.equationEquiv.continuous.comp
      ((S.realization.gaugeSystem.equationAction γ).continuous.comp (Y.equationEquiv.symm.continuous.comp ?_))))
    exact continuous_const.prodMk (continuous_const.prodMk
      (continuous_snd.comp (continuous_snd.comp Y.equationEquiv.continuous)))
  exact congrFun ((denseRange_toCompletedLevel S.equationScale 7).equalizer hc1 hc2 (funext key)) y

end GaugeActionRestriction
end MonopoleEquations
