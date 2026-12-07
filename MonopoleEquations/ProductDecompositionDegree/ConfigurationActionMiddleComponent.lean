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
theorem configEquiv_snd_fst_action_of_smoothGauge [Fact ContinuousExtensionProperties] [Fact ScaledSystemValid] [Fact FibreAlgebraOperationsContinuousLinear] [Fact PassiveBlockFibreAlgebra] (hS : S.IsAdmissible) {Y : S.CompletedSpaceSplitting}
    (hY : Y.IsCompatible) {γ : S.realization.gaugeGroup} {γ₁ : S.reducedRealization.gaugeGroup} {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {w : S.bundle.fibreAlgebraCocycle.smoothSections} {w₁ : S.reducedBundle.fibreAlgebraCocycle.smoothSections}
    (h : SmoothGaugeWithRestriction S γ γ₁ g w w₁) (x : S.configScale.CompletedLevel (7 + 1)) :
    (Y.configEquiv (S.realization.gaugeSystem.configurationAction γ x)).2.1 = (Y.configEquiv x).2.1 := by
  have key : ∀ u, (Y.configEquiv (S.realization.gaugeSystem.configurationAction γ (S.configScale.toCompletedLevel (7 + 1) u))).2.1 = (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) u)).2.1 := by
    intro u
    obtain ⟨v₀, hv₀, he₀⟩ := hY.configEquiv_oneForm_extends u
    obtain ⟨v, hv, he⟩ := hY.configEquiv_oneForm_extends (S.realization.scaledSystem.configRep w u)
    beta_reduce at hv₀ he₀ hv he
    rw [configAction_toCompletedLevel (realization_scaledSystem_valid hS) S.realization.isLevelCompletion h.realization_eq_toCompletedLevel, he, he₀]
    congr 1
    apply smoothSections_ext
    intro a x hx
    rw [hv a hx, hv₀ a hx]
    beta_reduce
    rw [S.realization.isGeometric.configRep_apply w u a x hx, h.section_eq_tup a x hx]
    exact circleComponent_actOnConfig_of_mem_unitary hS.isSplitWithCircleFactor (h.isGauge.mem_unitary a x hx) _
  have hc1 : Continuous fun x : S.configScale.CompletedLevel (7 + 1) => (Y.configEquiv (S.realization.gaugeSystem.configurationAction γ x)).2.1 :=
    continuous_fst.comp (continuous_snd.comp (Y.configEquiv.continuous.comp (S.realization.gaugeSystem.configurationAction γ).continuous))
  have hc2 : Continuous fun x : S.configScale.CompletedLevel (7 + 1) => (Y.configEquiv x).2.1 :=
    continuous_fst.comp (continuous_snd.comp Y.configEquiv.continuous)
  exact congrFun ((denseRange_toCompletedLevel S.configScale (7 + 1)).equalizer hc1 hc2 (funext key)) x

end GaugeActionRestriction
end MonopoleEquations
