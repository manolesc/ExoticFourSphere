import MonopoleEquations.ProductDecompositionDegree.LocalFirstOrderOperatorExistence
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations.CompatibleDataExistence
open MonopoleEquations

set_option maxHeartbeats 1600000 in
theorem exists_isCompatibleData (hL : CompletedSpaceExtensionExists) (hE : ContinuousExtensionProperties) (hMk : LocalOperatorsExist) (hCn : HasMetricConnectionCalculus) (hCA : HasSmoothSectionCalculus) (hCD : CoordinateScaleDifferentialBounds)
    (hCoEx : ExistsCoordinateScale) (hDR : ExistsOperatorsWithSymbols) (hCP : BundlePairAxioms) (hKV : BundleCocyclesOrthogonal) (hBA : HasAssociatedBundleCocycles) (hMHA : HasEquivariantBundleMaps)
    (hPA : PassiveBlockFibreAlgebra) (hGE : GaugeGroupSurjective)
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} (hcX : ConnectedSpace X)
    {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (S : CoupledTheoryData r s s₁ V V₁ W 𝒜) (hS : S.IsAdmissible) (Y : S.CompletedSpaceSplitting) (hY : Y.IsCompatible) : ∃ D, Y.IsCompatibleData D := by
  have hPv : S.jointRepresentation.IsQuaternionicUnitary := hS.isSplitWithCircleFactor.isQuaternionicUnitary.1
  have hP₁v : S.reducedRep.IsQuaternionicUnitary := hS.isSplitWithCircleFactor.isQuaternionicUnitary.2.1
  have hQv : S.passiveRep.IsQuaternionicUnitary := hS.isSplitWithCircleFactor.isQuaternionicUnitary.2.2
  have hK := hKV X 𝒜 r s V S.jointRepresentation hPv S.bundle
  have hK₁ := hKV X 𝒜 r s₁ V₁ S.reducedRep hP₁v S.reducedBundle
  have hBQ := hBA (B := S.passiveBundle) (TransitionCocycle.trivial 𝒜 ℝ) hQv
  have hBB := hBA (B := S.bundle) (TransitionCocycle.trivial 𝒜 ℝ) hPv
  have hCδ := ((hCP X 𝒜 r s V S.jointRepresentation S.bundle S.metric hPv).2.2.1 ℝ (TransitionCocycle.trivial 𝒜 ℝ) trivial_valid).1
  have hκb : (S.bundle.cotangentTensor (TransitionCocycle.trivial 𝒜 ℝ)).IsOrthogonalCocycle := hCδ.isOrthogonalCocycle_source
  obtain ⟨hσb, hσy, hσl, hσs, hσt⟩ := hY.scales_admissible
  have hσX : IsEquivalentToCoordinateNorm S.configScale := S.realization.isGeometric.configScale_isEquivalentToCoordinateNorm
  have hτX : IsEquivalentToCoordinateNorm S.subConfigScale := S.reducedRealization.isGeometric.configScale_isEquivalentToCoordinateNorm
  have hτL : IsEquivalentToCoordinateNorm S.subInfinitesimalScale := S.reducedRealization.isGeometric.infinitesimalScale_isEquivalent
  have hres := hS.isRestriction_and_liftedTransition_eq.1
  have hk := hS.isRestriction_and_liftedTransition_eq.2
  have hPAs := hPA r s s₁ V V₁ W S.jointRepresentation S.reducedRep S.factorMap S.reducedInclusion S.reducedProjection S.passiveRep S.passiveInclusion S.passiveProjection S.circleFactor hS.isSplitWithCircleFactor
  obtain ⟨J, hJ⟩ := exists_extendsFibreMap (σ := Y.passivePositiveScale) (σ' := Y.passivePositiveScale) hL hBQ.positiveActionCocycle_isOrthogonalCocycle hBQ.positiveActionCocycle_isOrthogonalCocycle hσs hσs _
    (isConstantBundleMap_infinitesimalAction_of_commute hQv S.passiveBundle _ hS.isSplitWithCircleFactor.groupAction_commute_circleGenerator).1 (7 + 1)
  obtain ⟨J', hJ'⟩ := exists_extendsFibreMap (σ := Y.passiveNegativeScale) (σ' := Y.passiveNegativeScale) hL hBQ.negativeActionCocycle_isOrthogonalCocycle hBQ.negativeActionCocycle_isOrthogonalCocycle hσt hσt _
    (isConstantBundleMap_infinitesimalAction_of_commute hQv S.passiveBundle _ hS.isSplitWithCircleFactor.groupAction_commute_circleGenerator).2 7
  obtain ⟨ip, hip⟩ := exists_extendsScaledL2Inner (σ := Y.passivePositiveScale) hL hBQ.positiveActionCocycle_isOrthogonalCocycle hσs S.metric.frameGeometry (7 + 1) (7 + 1) 1
  obtain ⟨ip₁, hip₁⟩ := exists_extendsScaledL2Inner (σ := S.subConfigScale) hL hK₁.1 hτX S.metric.frameGeometry (7 + 1) (7 + 1) 1
  obtain ⟨ipb, hipb⟩ := exists_extendsScaledL2Inner (σ := Y.oneFormScale) hL hκb hσb S.metric.frameGeometry (7 + 1) (7 + 1) 1
  obtain ⟨pr₁, hpr₁⟩ := exists_extendsScaledL2Inner (σ := S.subInfinitesimalScale) hL hK₁.2.2.1 hτL S.metric.frameGeometry 7 (7 + 2) (-1)
  obtain ⟨prb, hprb⟩ := exists_extendsScaledL2Inner (σ := Y.functionScale) hL trivial_valid hσl S.metric.frameGeometry 7 (7 + 2) (-1)
  obtain ⟨σ', Tdd, hσ', hdd⟩ := exists_isLocal_divergenceSelfDualOperator hE hDR hCP hCn hCD hCoEx hPv S.metric hσb
  have hsv : ((TransitionCocycle.trivial 𝒜 ℝ).orthogonalSum (S.bundle.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))).IsOrthogonalCocycle := hCδ.isOrthogonalCocycle_target
  obtain ⟨pS, hpS⟩ := exists_extendsFibreMap (σ := σ') (σ' := Y.selfDualFormScale) hL hsv (hBB.selfDualCocycle_isOrthogonalCocycle trivial_valid) hσ' hσy _
    (hCA S.metric.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (S.bundle.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))).hom_orthogonalSumSnd 7
  obtain ⟨pF, hpF⟩ := exists_extendsFibreMap (σ := σ') (σ' := Y.functionScale) hL hsv trivial_valid hσ' hσl _
    (hCA S.metric.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (S.bundle.selfDualCocycle (TransitionCocycle.trivial 𝒜 ℝ))).hom_orthogonalSumFst 7
  have hdP := extendsLocalOperator_comp_extendsFibreMap hdd hpS
  have hdS := extendsLocalOperator_comp_extendsFibreMap hdd hpF
  obtain ⟨T0, hT0, hB0⟩ := exists_bounded_neg_differential (σ := Y.functionScale) (σ' := Y.oneFormScale) hMk hCn hCA hCD S.metric.frameGeometry hκb hσl hσb
  have hd0 := extendsLocalOperator_continuousExtension (σ := Y.functionScale) (σ' := Y.oneFormScale) (f := fun u a x => -covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (u a) x)
    hE T0 hT0 (hB0 (7 + 1))
  have hc : ∀ c : ℝ, (TransitionCocycle.trivial 𝒜 ℝ).IsSmoothSection (fun _ _ => c) := fun c =>
    ⟨fun _ => contDiffOn_const, fun _ _ _ _ => by simp [TransitionCocycle.trivial]⟩
  obtain ⟨u1, hu1⟩ := (hMk X 𝒜 ℝ (TransitionCocycle.trivial 𝒜 ℝ) trivial_valid ℝ (TransitionCocycle.trivial 𝒜 ℝ) trivial_valid).2.1 _ (hc 1)
  obtain ⟨w₁, hv1⟩ := (hMk X 𝒜 ℝ (TransitionCocycle.trivial 𝒜 ℝ) trivial_valid ℝ (TransitionCocycle.trivial 𝒜 ℝ) trivial_valid).2.1 _ (hc (-1))
  have hAd8 := hPAs.2.2.2.2.2.2.2.1
  obtain ⟨T12, hT12⟩ := exists_extendsBilinearFibreMap (σ := Y.passivePositiveScale) (σ' := Y.passivePositiveScale) (σ'' := S.subInfinitesimalScale) hL hBQ.positiveActionCocycle_isOrthogonalCocycle hBQ.positiveActionCocycle_isOrthogonalCocycle hK₁.2.2.1 hσs hσs hτL _
    (neg_restrict_momentMapBilinear_cocycle_eq hQv S.factorMap hres hk fun g hg ξ => (hAd8 g hg ξ).1)
  obtain ⟨Tm, hTm⟩ := exists_extendsBilinearFibreMap (σ := Y.passivePositiveScale) (σ' := Y.passivePositiveScale) (σ'' := Y.functionScale) hL hBQ.positiveActionCocycle_isOrthogonalCocycle hBQ.positiveActionCocycle_isOrthogonalCocycle trivial_valid hσs hσs hσl _
    (neg_circleFactorCoord_momentMapBilinear_cocycle_eq (BQ := S.passiveBundle) hQv S.circleFactor fun g hg ξ => (hAd8 g hg ξ).2.1)
  obtain ⟨Bl, hBl⟩ := exists_extendsBilinearFibreMap (σ := S.configScale) (σ' := Y.passivePositiveScale) (σ'' := Y.passiveNegativeScale) hL hK.1 hBQ.positiveActionCocycle_isOrthogonalCocycle hBQ.negativeActionCocycle_isOrthogonalCocycle hσX hσs hσt _
    (bilinearCoupling_transition_comm hQv S.passiveMetric hk (hMHA S.passiveMetric (TransitionCocycle.trivial 𝒜 ℝ) hQv trivial_valid).symbol_isConstantBundleMap)
  have hApot : S.passiveMetric.IsConnection (S.path.referencePotential S.time) :=
    ⟨(S.path.isConnection_referencePotential S.time).smooth, fun a b x hx => by rw [hS.frame_eqOnTargets.2, hk]; exact (S.path.isConnection_referencePotential S.time).eq_transitionPotential a b x hx⟩
  obtain ⟨D₀, hD₀⟩ := exists_isLocal_twistedFirstOrderOperator (σ := Y.passivePositiveScale) (σ' := Y.passiveNegativeScale) hE hDR hCP hCD hQv S.passiveMetric hApot hσs hσt
  have hf : ∀ a b, ∀ x ∈ 𝒜.overlap a b, S.reducedBundle.positiveActionCocycle a b x ∘L S.reducedActiveProjection = S.reducedActiveProjection ∘L S.reducedBundle.positiveActionCocycle a b x := by
    intro a b x _
    show S.reducedRep.positiveAction (S.reducedBundle.liftedTransition a b x) ∘L S.reducedActiveProjection = S.reducedActiveProjection ∘L S.reducedRep.positiveAction (S.reducedBundle.liftedTransition a b x)
    rw [hres a b x]
    exact compressedBlockProjection_commute hS.isSplitWithCircleFactor.isSubrepresentation_base (S.blockProjection 1) (hS.extension_isAdmissible.blocks.isEquivariantProjection (show Fin S.extension.numBlocks from (1 : Fin 3))) (fun g v => (hPAs.2.2.2.2.1 g v).1)
      (fun a v => (hPAs.2.2.2.2.2.1 a v).1) _ _
  obtain ⟨pO, hpO⟩ := exists_extendsFibreMap (σ := S.subConfigScale) (σ' := S.subConfigScale) hL hK₁.1 hK₁.1 hτX hτX _
    (orthogonalSumMap_zero_isHom_of_comm (S.reducedBundle.cotangentTensorCocycle S.reducedBundle.adjointCocycle) S.reducedBundle.positiveActionCocycle S.reducedActiveProjection hf) (7 + 1)
  have hq := (hGE X 𝒜 hcX r s s₁ V V₁ W S hS Y hY).1
  have hT12' : ExtendsPointwiseBinaryMap Y.passivePositiveScale Y.passivePositiveScale S.subInfinitesimalScale (7 + 1) (7 + 1) 7 (fun u v => -InfinitesimalGaugeAlgebra.restrict S.factorMap (S.passiveRep.infinitesimalActionDual u v))
      fun x y => T12 x y := by
    have e : ∀ v w, (ContinuousLinearMap.compL ℝ W (InfinitesimalGaugeAlgebra r s) (InfinitesimalGaugeAlgebra r s₁) (-InfinitesimalGaugeAlgebra.restrict S.factorMap) ∘L momentMapBilinear S.passiveRep) v w =
        -InfinitesimalGaugeAlgebra.restrict S.factorMap (S.passiveRep.infinitesimalActionDual v w) := fun v w => by simp [momentMapBilinear_apply]
    simpa only [e] using hT12
  have hTm' : ExtendsPointwiseBinaryMap Y.passivePositiveScale Y.passivePositiveScale Y.functionScale (7 + 1) (7 + 1) 7 (fun u v => -InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor (S.passiveRep.infinitesimalActionDual u v))
      fun x y => Tm x y := by
    have e : ∀ v w, (ContinuousLinearMap.compL ℝ W (InfinitesimalGaugeAlgebra r s) ℝ (-InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor) ∘L momentMapBilinear S.passiveRep) v w =
        -InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor (S.passiveRep.infinitesimalActionDual v w) := fun v w => by simp [momentMapBilinear_apply]
    simpa only [e] using hTm
  have hBl' : ExtendsPointwiseBinaryMap S.configScale Y.passivePositiveScale Y.passiveNegativeScale (7 + 1) (7 + 1) 7
      (fun (u : ConfigurationFibre r s V) v => ∑ i, S.passiveRep.symbol i (S.passiveRep.infinitesimalAction (u.fst i) v)) fun z x => Bl z x := by
    simpa only [bilinearCoupling_apply] using hBl
  have hD₀' : ExtendsLocalOperator Y.passivePositiveScale Y.passiveNegativeScale (7 + 1) 7 (fun u a x => S.passiveRep.chiralOperator (S.metric.frame a) (S.path.referencePotential S.time a) (u a) x) D₀ := by
    rw [← hS.frame_eqOnTargets.2]; exact hD₀
  refine ⟨{
      complexStructure := J
      targetComplexStructure := J'
      spinorInner := ip
      factorInner := ip₁
      circleInner := ipb
      factorPairing := pr₁
      circlePairing := prb
      circleSelfDualDiff := pS ∘L Tdd
      codifferential := pF ∘L Tdd
      functionDifferential := Y.functionScale.continuousExtension Y.oneFormScale (7 + 2) (7 + 1) T0
      constOne := Y.functionScale.toCompletedLevel (7 + 2) u1
      volumeForm := Y.functionScale.toCompletedLevel 7 w₁
      spinorPairingGauge := T12
      spinorPairingForm := Tm
      fiberOperator := fun w => D₀ + Bl (Y.configEquiv.symm (w.1, w.2, 0))
      groupProjection := fun g => (hq g).choose
      baseTranslation := fun g => (Y.configEquiv (S.realization.gaugeSystem.action S.time g 0)).2.1
      fiberAction := fun g => (ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _) ∘L
        Y.configEquiv.toContinuousLinearMap ∘L (S.realization.gaugeSystem.configurationAction g).toContinuousLinearMap ∘L
        Y.configEquiv.symm.toContinuousLinearMap ∘L
        (ContinuousLinearMap.inr ℝ _ _ ∘L ContinuousLinearMap.inr ℝ _ _)
      fiberEquationAction := fun g => (ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _) ∘L
        Y.equationEquiv.toContinuousLinearMap ∘L (S.realization.gaugeSystem.equationAction g).toContinuousLinearMap ∘L
        Y.equationEquiv.symm.toContinuousLinearMap ∘L
        (ContinuousLinearMap.inr ℝ _ _ ∘L ContinuousLinearMap.inr ℝ _ _)
      zeroNeighborhood := {y | S.profile.saturationPoint < ip₁ (pO y) (pO y)}
      radialProfile := fun x => S.profile.decreasingProfile x - 1
      profileZero := S.profile.unitLevelPoint
      profileBound := S.profile.halfLevelPoint }, ?_⟩
  exact {
    isLinearData := {
      configComplexStructure_isPointwise := hJ
      equationComplexStructure_isPointwise := hJ'
      passiveInner_extends_l2 := hip
      subtheoryInner_extends_l2 := hip₁
      complementInner_extends_l2 := hipb
      subtheoryGaugePairing_extends_neg_l2 := hpr₁
      scalarGaugePairing_extends_neg_l2 := hprb
      exteriorDeriv_isLocal := hdP
      codiff_isLocal := hdS
      neg_covDeriv_isLocal := hd0
      exists_constant_sections_eq_one_neg_one := ⟨u1, w₁, hu1, hv1, rfl, rfl⟩
      neg_restrict_momentMap_isPointwiseBilinear := hT12'
      neg_complement_momentMap_isPointwiseBilinear := hTm' }
    passiveDeriv_eq_local_add_bilinear := ⟨D₀, Bl, hD₀', hBl', fun w => rfl⟩
    val_gaugeMap_eq_projection := fun g => (hq g).choose_spec
    complementAction_eq := fun g => rfl
    passiveConfigAction_eq := fun g x => rfl
    passiveEquationAction_eq := fun g y => rfl
    openSet_eq_inner_projection_gt := ⟨pO, hpO, rfl⟩
    cutoff_and_constants_eq := ⟨rfl, rfl, rfl⟩ }
end MonopoleEquations.CompatibleDataExistence
