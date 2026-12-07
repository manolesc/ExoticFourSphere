import MonopoleEquations.ProductDecompositionDegree.GaugeActionRestriction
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

structure SmoothGaugeWithRestriction (S : CoupledTheoryData r s s₁ V V₁ W 𝒜) (γ : S.realization.gaugeGroup) (γ₁ : S.reducedRealization.gaugeGroup) (g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s))
    (w : S.bundle.fibreAlgebraCocycle.smoothSections) (w₁ : S.reducedBundle.fibreAlgebraCocycle.smoothSections) : Prop where
  isGauge : S.bundle.IsGaugeTransformation g
  section_eq_tup : ∀ a, ∀ x ∈ 𝒜.chartTarget a, w.1 a x = S.jointRepresentation.gaugeToFibreAlgebra (g a x)
  reducedSection_eq_tup_res : ∀ a, ∀ x ∈ 𝒜.chartTarget a, w₁.1 a x = S.reducedRep.gaugeToFibreAlgebra (GaugeAmbientAlgebra.restrict S.factorMap (g a x))
  realization_eq_toCompletedLevel : S.realization.groupToAlgebra γ = S.algebraScale.toCompletedLevel (7 + 2) w
  reducedRealization_eq_toCompletedLevel : S.reducedRealization.gaugeGroupValue γ₁ = S.subAlgebraScale.toCompletedLevel (7 + 2) w₁

theorem realization_scaledSystem_valid [Fact ScaledSystemValid] (hS : S.IsAdmissible) : S.realization.scaledSystem.IsAdmissible :=
  (Fact.out : ScaledSystemValid) X 𝒜 r s V S.jointRepresentation hS.isSplitWithCircleFactor.isQuaternionicUnitary.1 S.bundle S.path S.realization.scaledSystem S.realization.isGeometric

theorem reducedRealization_scaledSystem_valid [Fact ScaledSystemValid] (hS : S.IsAdmissible) : S.reducedRealization.scaledSystem.IsAdmissible :=
  (Fact.out : ScaledSystemValid) X 𝒜 r s₁ V₁ S.reducedRep hS.isSplitWithCircleFactor.isQuaternionicUnitary.2.1 S.reducedBundle S.reducedPath S.reducedRealization.scaledSystem S.reducedRealization.isGeometric

set_option maxHeartbeats 1600000 in
theorem configEquiv_fst_action_of_smoothGauge [Fact ContinuousExtensionProperties] [Fact ScaledSystemValid] [Fact FibreAlgebraOperationsContinuousLinear] [Fact PassiveBlockFibreAlgebra] (hS : S.IsAdmissible) {Y : S.CompletedSpaceSplitting}
    (hY : Y.IsCompatible) {γ : S.realization.gaugeGroup} {γ₁ : S.reducedRealization.gaugeGroup} {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {w : S.bundle.fibreAlgebraCocycle.smoothSections} {w₁ : S.reducedBundle.fibreAlgebraCocycle.smoothSections}
    (h : SmoothGaugeWithRestriction S γ γ₁ g w w₁) (x : S.configScale.CompletedLevel (7 + 1)) :
    (Y.configEquiv (S.realization.gaugeSystem.configurationAction γ x)).1 = S.reducedRealization.gaugeSystem.configurationAction γ₁ (Y.configEquiv x).1 := by
  have key : ∀ u, (Y.configEquiv (S.realization.gaugeSystem.configurationAction γ (S.configScale.toCompletedLevel (7 + 1) u))).1 =
      S.reducedRealization.gaugeSystem.configurationAction γ₁ (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) u)).1 := by
    intro u
    obtain ⟨v₀, hv₀, he₀⟩ := hY.configEquiv_subsystem_extends u
    obtain ⟨v, hv, he⟩ := hY.configEquiv_subsystem_extends (S.realization.scaledSystem.configRep w u)
    beta_reduce at hv₀ he₀ hv he
    rw [configAction_toCompletedLevel (realization_scaledSystem_valid hS) S.realization.isLevelCompletion h.realization_eq_toCompletedLevel, he, he₀, configAction_toCompletedLevel (reducedRealization_scaledSystem_valid hS) S.reducedRealization.isLevelCompletion h.reducedRealization_eq_toCompletedLevel]
    congr 1
    apply smoothSections_ext
    intro a x hx
    rw [hv a hx, S.reducedRealization.isGeometric.configRep_apply w₁ v₀ a x hx, hv₀ a hx]
    beta_reduce
    rw [S.realization.isGeometric.configRep_apply w u a x hx, h.section_eq_tup a x hx, h.reducedSection_eq_tup_res a x hx]
    exact restrict_actOnConfig hS.isSplitWithCircleFactor _ _
  have hc1 : Continuous fun x : S.configScale.CompletedLevel (7 + 1) => (Y.configEquiv (S.realization.gaugeSystem.configurationAction γ x)).1 :=
    continuous_fst.comp (Y.configEquiv.continuous.comp (S.realization.gaugeSystem.configurationAction γ).continuous)
  have hc2 : Continuous fun x : S.configScale.CompletedLevel (7 + 1) => S.reducedRealization.gaugeSystem.configurationAction γ₁ (Y.configEquiv x).1 :=
    (S.reducedRealization.gaugeSystem.configurationAction γ₁).continuous.comp (continuous_fst.comp Y.configEquiv.continuous)
  exact congrFun ((denseRange_toCompletedLevel S.configScale (7 + 1)).equalizer hc1 hc2 (funext key)) x

end GaugeActionRestriction
end MonopoleEquations
