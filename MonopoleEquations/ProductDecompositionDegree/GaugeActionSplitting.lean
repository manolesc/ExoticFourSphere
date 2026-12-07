import MonopoleEquations.ProductDecompositionDegree.ConfigEquivFirstComponentAction
import MonopoleEquations.ProductDecompositionDegree.ConfigEquivSecondComponentAction
import MonopoleEquations.ProductDecompositionDegree.EquationEquivLeadingComponentsAction
import MonopoleEquations.ProductDecompositionDegree.EquationEquivLastComponentAction
import MonopoleEquations.ProductDecompositionDegree.ConfigEquivActionAtZero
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
theorem splitting_configAction_eq [Fact ContinuousExtensionProperties] [Fact ScaledSystemValid] [Fact LevelCompletionExtendsSmoothData] [Fact GeometricSystemCorrespondence] [Fact SolutionsRestrictToSubrepresentation]
    [Fact BundlesRestrictAndExtend] [Fact PassiveBlockFibreAlgebra] [Fact GaugeGroupSurjective] [Fact FibreAlgebraOperationsContinuousLinear] [ConnectedSpace X] (hS : S.IsAdmissible) {Y : S.CompletedSpaceSplitting}
    (hY : Y.IsCompatible) {D : Y.ComponentData} (hD : Y.IsCompatibleData D) (g : S.realization.gaugeGroup)
    (z : S.subConfigScale.CompletedLevel (7 + 1) × Y.oneFormScale.CompletedLevel (7 + 1) × Y.passivePositiveScale.CompletedLevel (7 + 1)) :
    Y.configEquiv (S.realization.gaugeSystem.action S.time g (Y.configEquiv.symm z)) = (S.reducedRealization.gaugeSystem.action S.reducedTime (D.groupProjection g) z.1, z.2.1 + D.baseTranslation g, D.fiberAction g z.2.2) := by
  have hq := hD.val_gaugeMap_eq_projection g
  have hz : Y.configEquiv (Y.configEquiv.symm z) = z := Y.configEquiv.apply_symm_apply z
  have e1 : Y.configEquiv (S.realization.gaugeSystem.action S.time g (Y.configEquiv.symm z)) =
      Y.configEquiv (S.realization.gaugeSystem.configurationAction g (Y.configEquiv.symm z)) + Y.configEquiv (S.realization.gaugeSystem.action S.time g 0) := by
    rw [action_eq_configAction_add_action_zero S.realization.isLevelCompletion S.time g (Y.configEquiv.symm z), map_add]
  have c1 : (Y.configEquiv (S.realization.gaugeSystem.configurationAction g (Y.configEquiv.symm z))).1 + (Y.configEquiv (S.realization.gaugeSystem.action S.time g 0)).1 =
      S.reducedRealization.gaugeSystem.action S.reducedTime (D.groupProjection g) z.1 := by
    rw [configEquiv_fst_action hS hY g hq (Y.configEquiv.symm z), configEquiv_fst_act_zero hS hY g hq, hz, ← action_eq_configAction_add_action_zero S.reducedRealization.isLevelCompletion S.reducedTime (D.groupProjection g) z.1]
  have c2 : (Y.configEquiv (S.realization.gaugeSystem.configurationAction g (Y.configEquiv.symm z))).2.1 + (Y.configEquiv (S.realization.gaugeSystem.action S.time g 0)).2.1 = z.2.1 + D.baseTranslation g := by
    rw [configEquiv_snd_fst_action hS hY g (Y.configEquiv.symm z), hz, hD.complementAction_eq g]
  have c3 : (Y.configEquiv (S.realization.gaugeSystem.configurationAction g (Y.configEquiv.symm z))).2.2 + (Y.configEquiv (S.realization.gaugeSystem.action S.time g 0)).2.2 = D.fiberAction g z.2.2 := by
    rw [configEquiv_snd_snd_action hS hY g (Y.configEquiv.symm z), configEquiv_snd_snd_act_zero hS hY g, add_zero, hz, hD.passiveConfigAction_eq g]
  refine e1.trans (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact (Prod.fst_add _ _).trans c1
  · exact (congrArg Prod.fst (Prod.snd_add _ _)).trans ((Prod.fst_add _ _).trans c2)
  · exact (congrArg Prod.snd (Prod.snd_add _ _)).trans ((Prod.snd_add _ _).trans c3)

set_option maxHeartbeats 1600000 in
theorem splitting_equationAction_eq [Fact ContinuousExtensionProperties] [Fact ScaledSystemValid] [Fact PassiveBlockFibreAlgebra] [Fact GaugeGroupSurjective] [Fact FibreAlgebraOperationsContinuousLinear] [ConnectedSpace X]
    (hS : S.IsAdmissible) {Y : S.CompletedSpaceSplitting} (hY : Y.IsCompatible) {D : Y.ComponentData} (hD : Y.IsCompatibleData D) (g : S.realization.gaugeGroup)
    (y : S.subEquationScale.CompletedLevel 7 × Y.selfDualFormScale.CompletedLevel 7 × Y.passiveNegativeScale.CompletedLevel 7) :
    Y.equationEquiv (S.realization.gaugeSystem.equationAction g (Y.equationEquiv.symm y)) = (S.reducedRealization.gaugeSystem.equationAction (D.groupProjection g) y.1, y.2.1, D.fiberEquationAction g y.2.2) := by
  have hq := hD.val_gaugeMap_eq_projection g
  have hy : Y.equationEquiv (Y.equationEquiv.symm y) = y := Y.equationEquiv.apply_symm_apply y
  have c1 : (Y.equationEquiv (S.realization.gaugeSystem.equationAction g (Y.equationEquiv.symm y))).1 = S.reducedRealization.gaugeSystem.equationAction (D.groupProjection g) y.1 := by
    rw [equationEquiv_fst_action hS hY g hq (Y.equationEquiv.symm y), hy]
  have c2 : (Y.equationEquiv (S.realization.gaugeSystem.equationAction g (Y.equationEquiv.symm y))).2.1 = y.2.1 := by
    rw [equationEquiv_snd_fst_action hS hY g (Y.equationEquiv.symm y), hy]
  have c3 : (Y.equationEquiv (S.realization.gaugeSystem.equationAction g (Y.equationEquiv.symm y))).2.2 = D.fiberEquationAction g y.2.2 := by
    rw [equationEquiv_snd_snd_action hS hY g (Y.equationEquiv.symm y), hy, hD.passiveEquationAction_eq g]
  exact Prod.ext c1 (Prod.ext c2 c3)
end GaugeActionRestriction

set_option maxHeartbeats 1600000 in
theorem gaugeAction_splits [Fact ContinuousExtensionProperties] [Fact ScaledSystemValid] [Fact LevelCompletionExtendsSmoothData] [Fact GeometricSystemCorrespondence] [Fact SolutionsRestrictToSubrepresentation]
    [Fact BundlesRestrictAndExtend] [Fact PassiveBlockFibreAlgebra] [Fact GaugeGroupSurjective] [Fact FibreAlgebraOperationsContinuousLinear] : ComponentActionSplits := by
  intro X _ _ _ _ _ _ _ 𝒜 hconn r s s₁ V _ _ _ V₁ _ _ _ W _ _ _ S hS Y hY D hD
  have : ConnectedSpace X := hconn
  exact ⟨fun g z => GaugeActionRestriction.splitting_configAction_eq hS hY hD g z,
    fun g y => Prod.ext (GaugeActionRestriction.splitting_equationAction_eq hS hY hD g y.1) rfl⟩

instance instFactComponentActionSplits
    [Fact ContinuousExtensionProperties] [Fact ScaledSystemValid] [Fact LevelCompletionExtendsSmoothData] [Fact GeometricSystemCorrespondence] [Fact SolutionsRestrictToSubrepresentation]
    [Fact BundlesRestrictAndExtend] [Fact PassiveBlockFibreAlgebra] [Fact GaugeGroupSurjective] [Fact FibreAlgebraOperationsContinuousLinear] : Fact ComponentActionSplits := ⟨gaugeAction_splits⟩
end MonopoleEquations
