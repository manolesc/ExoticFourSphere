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
theorem configEquiv_snd_snd_action_of_smoothGauge [Fact ContinuousExtensionProperties] [Fact ScaledSystemValid] [Fact FibreAlgebraOperationsContinuousLinear] [Fact PassiveBlockFibreAlgebra] (hS : S.IsAdmissible) {Y : S.CompletedSpaceSplitting}
    (hY : Y.IsCompatible) {γ : S.realization.gaugeGroup} {γ₁ : S.reducedRealization.gaugeGroup} {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {w : S.bundle.fibreAlgebraCocycle.smoothSections} {w₁ : S.reducedBundle.fibreAlgebraCocycle.smoothSections}
    (h : SmoothGaugeWithRestriction S γ γ₁ g w w₁) (x : S.configScale.CompletedLevel (7 + 1)) :
    (Y.configEquiv (S.realization.gaugeSystem.configurationAction γ x)).2.2 = (Y.configEquiv (S.realization.gaugeSystem.configurationAction γ (Y.configEquiv.symm (0, 0, (Y.configEquiv x).2.2)))).2.2 := by
  have key := snd_snd_map_eq_map_symm_snd_snd_of_pointwise Y.configEquiv hY.configEquiv_passive_extends hY.configSplitting_surjective_on_smooth (injective_toCompletedLevel Y.passivePositiveScale (7 + 1)) (S.realization.gaugeSystem.configurationAction γ) (S.realization.scaledSystem.configRep w)
    (configAction_toCompletedLevel (realization_scaledSystem_valid hS) S.realization.isLevelCompletion h.realization_eq_toCompletedLevel) (fun a x v => S.passiveRep.groupAction (g a x) v) (fun u a x hx => by
      beta_reduce
      rw [S.realization.isGeometric.configRep_apply w u a x hx, h.section_eq_tup a x hx]
      exact passiveProjection_actOnConfig hS.isSplitWithCircleFactor _ _)
  have hc1 : Continuous fun x : S.configScale.CompletedLevel (7 + 1) => (Y.configEquiv (S.realization.gaugeSystem.configurationAction γ x)).2.2 :=
    continuous_snd.comp (continuous_snd.comp (Y.configEquiv.continuous.comp (S.realization.gaugeSystem.configurationAction γ).continuous))
  have hc2 : Continuous fun x : S.configScale.CompletedLevel (7 + 1) =>
      (Y.configEquiv (S.realization.gaugeSystem.configurationAction γ (Y.configEquiv.symm (0, 0, (Y.configEquiv x).2.2)))).2.2 := by
    refine continuous_snd.comp (continuous_snd.comp (Y.configEquiv.continuous.comp
      ((S.realization.gaugeSystem.configurationAction γ).continuous.comp (Y.configEquiv.symm.continuous.comp ?_))))
    exact continuous_const.prodMk (continuous_const.prodMk
      (continuous_snd.comp (continuous_snd.comp Y.configEquiv.continuous)))
  exact congrFun ((denseRange_toCompletedLevel S.configScale (7 + 1)).equalizer hc1 hc2 (funext key)) x

end GaugeActionRestriction
end MonopoleEquations
