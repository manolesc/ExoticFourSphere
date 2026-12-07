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

theorem act_zero_fibre_eq_gaugeA [Fact GeometricSystemCorrespondence] {P : QuaternionicRepresentation r s V} (hP : P.IsQuaternionicUnitary) {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B}
    {𝒮 : B.ScaledSystem} (hG : 𝒟.IsGeometric 𝒮) (t : ℝ) {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hg : B.IsGaugeTransformation g) {w : B.fibreAlgebraCocycle.smoothSections}
    (hw : ∀ a, ∀ x ∈ 𝒜.chartTarget a, w.1 a x = P.gaugeToFibreAlgebra (g a x)) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    𝒟.referencePotential t a x + ((𝒮.gaugeAction t w 0).1 a x).fst = gaugeTransform ((𝒟.metric t).frame a) (g a) (𝒟.referencePotential t a) x ∧
      ((𝒮.gaugeAction t w 0).1 a x).snd = 0 := by
  obtain ⟨hA, hΦ⟩ := ((Fact.out : GeometricSystemCorrespondence) X 𝒜 r s V P hP B 𝒟 𝒮 hG t).2.2.2.1 g w hg hw 0
  refine ⟨(hA a hx).trans (gaugeTransform_congr _ rfl ?_), (hΦ a hx).trans ?_⟩
  · show 𝒟.referencePotential t a x + ((0 : B.configCocycle.smoothSections).1 a x).fst = 𝒟.referencePotential t a x
    simp
  · show P.groupAction (g a x) (((0 : B.configCocycle.smoothSections).1 a x).snd) = 0
    simp

theorem isGauge_reducedBundle_restrict [Fact SolutionsRestrictToSubrepresentation] [Fact BundlesRestrictAndExtend] (hS : S.IsAdmissible) {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hg : S.bundle.IsGaugeTransformation g) :
    S.reducedBundle.IsGaugeTransformation fun a x => GaugeAmbientAlgebra.restrict S.factorMap (g a x) := by
  have hpas := hS.isSplitWithCircleFactor
  have hRB : BundlesRestrictAndExtend := @Fact.out BundlesRestrictAndExtend _
  have hRS : SolutionsRestrictToSubrepresentation := @Fact.out SolutionsRestrictToSubrepresentation _
  obtain ⟨M₁, hM₁⟩ := ((hRB hpas.isQuaternionicUnitary.1 hpas.isQuaternionicUnitary.2.1 hpas.isSubrepresentation_base).2.2 S.bundle S.reducedBundle
    hS.isRestriction_and_liftedTransition_eq.1).1 S.metric
  exact (hRS hpas.isQuaternionicUnitary.1 hpas.isQuaternionicUnitary.2.1 hpas.isSubrepresentation_base S.metric M₁ hS.isRestriction_and_liftedTransition_eq.1 hM₁).2.2.2.2.1 g hg

theorem exists_smoothGaugeWithRestriction [Fact PassiveBlockFibreAlgebra] (hS : S.IsAdmissible) {Y : S.CompletedSpaceSplitting} (hY : Y.IsCompatible) {γ : S.realization.gaugeGroup} {γ₁ : S.reducedRealization.gaugeGroup}
    {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {w : S.bundle.fibreAlgebraCocycle.smoothSections} (hg : S.bundle.IsGaugeTransformation g)
    (hw : ∀ a, ∀ x ∈ 𝒜.chartTarget a, w.1 a x = S.jointRepresentation.gaugeToFibreAlgebra (g a x)) (hγ : S.realization.groupToAlgebra γ = S.algebraScale.toCompletedLevel (7 + 2) w)
    (hγ₁ : S.reducedRealization.gaugeGroupValue γ₁ = Y.algebraRestriction (S.realization.groupToAlgebra γ)) : ∃ w₁, SmoothGaugeWithRestriction S γ γ₁ g w w₁ := by
  obtain ⟨w₁, hw₁, he⟩ := exists_section_of_isPointwise hY.algebraRestriction_extends w
  refine ⟨w₁, hg, hw, fun a x hx => ?_, hγ, ?_⟩
  · rw [hw₁ a x hx, hw a x hx]
    exact restrict_gaugeToFibreAlgebra_of_mem_unitary hS.isSplitWithCircleFactor (hg.mem_unitary a x hx)
  · rw [hγ₁, hγ]
    exact he

set_option maxHeartbeats 1600000 in
theorem configEquiv_fst_act_zero_of_smoothGauge [Fact ContinuousExtensionProperties] [Fact ScaledSystemValid] [Fact LevelCompletionExtendsSmoothData] [Fact GeometricSystemCorrespondence] [Fact SolutionsRestrictToSubrepresentation] [Fact BundlesRestrictAndExtend]
    (hS : S.IsAdmissible) {Y : S.CompletedSpaceSplitting} (hY : Y.IsCompatible) {γ : S.realization.gaugeGroup} {γ₁ : S.reducedRealization.gaugeGroup} {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
    {w : S.bundle.fibreAlgebraCocycle.smoothSections} {w₁ : S.reducedBundle.fibreAlgebraCocycle.smoothSections} (h : SmoothGaugeWithRestriction S γ γ₁ g w w₁) :
    (Y.configEquiv (S.realization.gaugeSystem.action S.time γ 0)).1 = S.reducedRealization.gaugeSystem.action S.reducedTime γ₁ 0 := by
  rw [action_zero_eq_toCompletedLevel (realization_scaledSystem_valid hS) S.realization.isLevelCompletion h.realization_eq_toCompletedLevel, action_zero_eq_toCompletedLevel (reducedRealization_scaledSystem_valid hS) S.reducedRealization.isLevelCompletion h.reducedRealization_eq_toCompletedLevel]
  obtain ⟨v, hv, he⟩ := exists_section_of_isPointwise hY.configEquiv_subsystem_extends (S.realization.scaledSystem.gaugeAction S.time w 0)
  beta_reduce at he
  rw [he]
  congr 1
  apply smoothSections_ext
  intro a x hx
  rw [hv a x hx]
  have hd : DifferentiableAt ℝ (g a) x :=
    ((h.isGauge.smooth a).contDiffAt ((𝒜.chart a).open_target.mem_nhds hx)).differentiableAt (by simp)
  obtain ⟨hp1, hp2⟩ := act_zero_fibre_eq_gaugeA hS.isSplitWithCircleFactor.isQuaternionicUnitary.1 S.realization.isGeometric S.time h.isGauge h.section_eq_tup hx
  obtain ⟨hq1, hq2⟩ := act_zero_fibre_eq_gaugeA hS.isSplitWithCircleFactor.isQuaternionicUnitary.2.1 S.reducedRealization.isGeometric S.reducedTime (isGauge_reducedBundle_restrict hS h.isGauge) h.reducedSection_eq_tup_res hx
  exact fibre_restriction_eq_of_gauge_restrict S.factorMap S.reducedProjection hd (hS.restrict_referencePotential_eq_reduced a x hx).1.symm (hS.frame_eqOnTargets.1 a hx) hp1 hp2 hq1 hq2

set_option maxHeartbeats 1600000 in
theorem configEquiv_snd_snd_act_zero_of_smoothGauge [Fact ContinuousExtensionProperties] [Fact ScaledSystemValid] [Fact LevelCompletionExtendsSmoothData] [Fact GeometricSystemCorrespondence]
    (hS : S.IsAdmissible) {Y : S.CompletedSpaceSplitting} (hY : Y.IsCompatible) {γ : S.realization.gaugeGroup} {γ₁ : S.reducedRealization.gaugeGroup} {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
    {w : S.bundle.fibreAlgebraCocycle.smoothSections} {w₁ : S.reducedBundle.fibreAlgebraCocycle.smoothSections} (h : SmoothGaugeWithRestriction S γ γ₁ g w w₁) :
    (Y.configEquiv (S.realization.gaugeSystem.action S.time γ 0)).2.2 = 0 := by
  rw [action_zero_eq_toCompletedLevel (realization_scaledSystem_valid hS) S.realization.isLevelCompletion h.realization_eq_toCompletedLevel]
  obtain ⟨v, hv, he⟩ := exists_section_of_isPointwise hY.configEquiv_passive_extends (S.realization.scaledSystem.gaugeAction S.time w 0)
  beta_reduce at he
  rw [he]
  have : v = 0 := smoothSections_ext fun a x hx => by
    rw [hv a x hx, (act_zero_fibre_eq_gaugeA hS.isSplitWithCircleFactor.isQuaternionicUnitary.1 S.realization.isGeometric S.time h.isGauge h.section_eq_tup hx).2]
    simp
  rw [this, map_zero]

end GaugeActionRestriction
end MonopoleEquations
