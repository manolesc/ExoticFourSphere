import MonopoleEquations.ProductDecompositionDegree.CodiffSelfDualKernel
import MonopoleEquations.ProductDecompositionDegree.BilinearMomentMap
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter
noncomputable section
namespace MonopoleEquations
open InnerProductScale LinearizedDeformationComplex

theorem linearizationProperty_holds [Fact ContinuousExtensionProperties] [Fact LocalOperatorsExist] [Fact IntegralPropertiesHold] [Fact IntegrationByPartsIdentities] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus]
    [Fact CodiffSelfDualIdentities] [Fact CurvatureIdentities] [Fact ExistsOperatorsWithSymbols] [Fact OperatorsWithSymbolElliptic] [Fact BundlePairAxioms] [Fact ExistsCoordinateScale]
    [Fact HasEquivariantBundleMaps] [Fact HypoellipticConsequences] [Fact CompletedSpaceExtensionExists] [Fact HasAssociatedBundleCocycles] [Fact ParallelSectionProperties] [Fact PassiveBlockFibreAlgebra]
    [Fact BundleCocyclesOrthogonal] : LinearDataAdmissible := by
  intro X _ _ _ _ _ _ _ 𝒜 hcon r s s₁ V _ _ _ V₁ _ _ _ W _ _ _ S hS Y hY D hD
  have hE := @Fact.out ContinuousExtensionProperties _
  have hM := @Fact.out LocalOperatorsExist _
  have hMA := @Fact.out IntegralPropertiesHold _
  have hCA := @Fact.out HasSmoothSectionCalculus _
  have hL := @Fact.out CompletedSpaceExtensionExists _
  have hBA := @Fact.out HasAssociatedBundleCocycles _
  have hparts := @Fact.out IntegrationByPartsIdentities _
  have hCo := @Fact.out HasMetricConnectionCalculus _
  have hDD := @Fact.out CodiffSelfDualIdentities _
  have hRI := @Fact.out CurvatureIdentities _
  have hDR := @Fact.out ExistsOperatorsWithSymbols _
  have hCE := @Fact.out OperatorsWithSymbolElliptic _
  have hCP := @Fact.out BundlePairAxioms _
  have hCoE := @Fact.out ExistsCoordinateScale _
  have hMH := @Fact.out HasEquivariantBundleMaps _
  have hHS := @Fact.out HypoellipticConsequences _
  have hPS := @Fact.out ParallelSectionProperties _
  have hlin := hD.isLinearData
  obtain ⟨hcb, hcy, hcl, hcs, hct⟩ := hY.scales_admissible
  obtain ⟨hPv, hP₁v, hQv⟩ := hS.isSplitWithCircleFactor.isQuaternionicUnitary
  have htv : (TransitionCocycle.trivial 𝒜 ℝ).IsOrthogonalCocycle := (hCA S.metric.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)).trivial_isOrthogonalCocycle
  have hvb : S.oneFormCocycle.IsOrthogonalCocycle := (hCA S.metric.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)).cotangentTensor_isOrthogonalCocycle htv
  have hvy : S.selfDualFormCocycle.IsOrthogonalCocycle := (hBA (B := S.bundle) (TransitionCocycle.trivial 𝒜 ℝ) hPv).selfDualCocycle_isOrthogonalCocycle htv
  have hvs : S.passiveBundle.positiveActionCocycle.IsOrthogonalCocycle := (hBA (B := S.passiveBundle) (TransitionCocycle.trivial 𝒜 ℝ) hQv).positiveActionCocycle_isOrthogonalCocycle
  have hvt : S.passiveBundle.negativeActionCocycle.IsOrthogonalCocycle := (hBA (B := S.passiveBundle) (TransitionCocycle.trivial 𝒜 ℝ) hQv).negativeActionCocycle_isOrthogonalCocycle
  have hvL : S.reducedBundle.adjointCocycle.IsOrthogonalCocycle := (hBA (B := S.reducedBundle) (TransitionCocycle.trivial 𝒜 ℝ) hP₁v).adjointCocycle_isOrthogonalCocycle
  have hvX : S.reducedBundle.configCocycle.IsOrthogonalCocycle := ((Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s₁ V₁ S.reducedRep hP₁v S.reducedBundle).1
  have hcx := hS.isSplitWithCircleFactor.infinitesimalAction_circle_sq_eq_neg_one
  have hρ : ∀ v w, ⟪S.passiveRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr S.circleFactor)) v, S.passiveRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr S.circleFactor)) w⟫ = ⟪v, w⟫ := by
    intro v w
    rw [hQv.inner_infinitesimalAction_eq_neg, ← ContinuousLinearMap.mul_apply, hcx]
    simp
  have hpA := (Fact.out : PassiveBlockFibreAlgebra) r s s₁ V V₁ W S.jointRepresentation S.reducedRep S.factorMap S.reducedInclusion S.reducedProjection S.passiveRep S.passiveInclusion S.passiveProjection S.circleFactor hS.isSplitWithCircleFactor
  have hAd := hpA.2.2.2.2.2.2.2.1
  obtain ⟨u1, w₁, hu1, hv1, ho, ho'⟩ := hlin.exists_constant_sections_eq_one_neg_one
  have hps := ((hL X 𝒜 W S.passiveBundle.positiveActionCocycle Y.passivePositiveScale hvs hcs).1 S.metric.frameGeometry (7 + 1) (7 + 1)).2 D.spinorInner hlin.passiveInner_extends_l2
  have hp1 := ((hL X 𝒜 _ S.reducedBundle.configCocycle S.subConfigScale hvX S.reducedRealization.isGeometric.configScale_isEquivalentToCoordinateNorm).1 S.metric.frameGeometry (7 + 1) (7 + 1)).2 D.factorInner hlin.subtheoryInner_extends_l2
  have hpb := ((hL X 𝒜 _ S.oneFormCocycle Y.oneFormScale hvb hcb).1 S.metric.frameGeometry (7 + 1) (7 + 1)).2 D.circleInner hlin.complementInner_extends_l2
  refine ⟨⟨pointwise_comp_self_eq_neg_one hE hM hvs hcx hlin.configComplexStructure_isPointwise, pointwise_comp_self_eq_neg_one hE hM hvt hcx hlin.equationComplexStructure_isPointwise⟩, hps.1,
    ⟨hps.2, hp1.2, hpb.2⟩, pairing_apply_pointwise_eq_of_isometry hE hMA S.metric.frameGeometry hρ hlin.configComplexStructure_isPointwise hlin.passiveInner_extends_l2, ?adj, ?cplx, ?ker0, ?vol, ?inj,
    fun x => ⟨?c1, ?c2⟩⟩
  case adj =>
    exact pairing_codifferential_eq_inner_neg_covariantDeriv hE hMA hparts hCA hCo hDD S.metric.frameGeometry rfl hlin.codiff_isLocal hlin.neg_covDeriv_isLocal hlin.scalarGaugePairing_extends_neg_l2 hlin.complementInner_extends_l2
  case cplx => exact selfDualDeriv_comp_gradient_eq_zero hE hM hRI hDD S.metric.frameGeometry hvy hlin.exteriorDeriv_isLocal hlin.neg_covDeriv_isLocal
  case ker0 =>
    rw [ho]
    exact ⟨gradient_toCompletedLevel_const_one_eq_zero hM S.metric.frameGeometry hvb hlin.neg_covDeriv_isLocal hu1, exists_eq_smul_const_of_covDeriv_eq_zero hE hM hCA hCo hDR hCE hCP
      hCoE hMH hHS hL hDD hPS hPv S.bundle S.metric hcb hcl hlin.neg_covDeriv_isLocal hu1⟩
  case vol =>
    rw [ho, ho']
    exact pairing_const_neg_one_const_one_pos hMA S.metric.frameGeometry hlin.scalarGaugePairing_extends_neg_l2 hu1 hv1
  case inj =>
    exact eq_zero_of_codiffSelfDualOperator_eq_zero hE hM hCA hCo hDR hCE hCP hCoE hMH hHS hL hBA hPv
      S.bundle S.metric hS.noHarmonicOneForms hcb hcy hcl hlin.exteriorDeriv_isLocal hlin.codiff_isLocal
  case c1 =>
    have hk : ∀ a b x, S.reducedBundle.liftedTransition a b x = SpinGaugeMonoid.restrict S.factorMap (S.passiveBundle.liftedTransition a b x) := fun a b x => by
      rw [hS.isRestriction_and_liftedTransition_eq.2]; exact hS.isRestriction_and_liftedTransition_eq.1 a b x
    have hT := hlin.neg_restrict_momentMap_isPointwiseBilinear
    rw [← negRestrictBilinearMomentMap_eq] at hT
    exact compact_apply_of_pointwiseBilinear hL hvs hvL hcs S.reducedRealization.isGeometric.infinitesimalScale_isEquivalent (negRestrictBilinearMomentMap S.passiveRep S.factorMap)
      (negRestrictBilinearMomentMap_cocycle_comm hQv S.passiveBundle S.reducedBundle S.factorMap hk fun g hg ξ => (hAd g hg ξ).1) D.spinorPairingGauge hT x
  case c2 =>
    have hT := hlin.neg_complement_momentMap_isPointwiseBilinear
    rw [← negCircleCoordBilinearMomentMap_eq] at hT
    exact compact_apply_of_pointwiseBilinear hL hvs htv hcs hcl (negCircleCoordBilinearMomentMap S.passiveRep S.circleFactor)
      (negCircleCoordBilinearMomentMap_cocycle_comm hQv S.passiveBundle S.circleFactor fun g hg ξ => (hAd g hg ξ).2.1) D.spinorPairingForm hT x

instance instFactGaugeLinearization
    [Fact ContinuousExtensionProperties] [Fact LocalOperatorsExist] [Fact IntegralPropertiesHold] [Fact IntegrationByPartsIdentities] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus]
    [Fact CodiffSelfDualIdentities] [Fact CurvatureIdentities] [Fact ExistsOperatorsWithSymbols] [Fact OperatorsWithSymbolElliptic] [Fact BundlePairAxioms] [Fact ExistsCoordinateScale]
    [Fact HasEquivariantBundleMaps] [Fact HypoellipticConsequences] [Fact CompletedSpaceExtensionExists] [Fact HasAssociatedBundleCocycles] [Fact ParallelSectionProperties] [Fact PassiveBlockFibreAlgebra]
    [Fact BundleCocyclesOrthogonal] : Fact LinearDataAdmissible := ⟨linearizationProperty_holds⟩
end MonopoleEquations
