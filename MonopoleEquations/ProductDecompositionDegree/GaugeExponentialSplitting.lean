import MonopoleEquations.ProductDecompositionDegree.GaugeExponentialCovariantDeriv
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeExponential

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s s₁ : ℕ}
  {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {S : CoupledTheoryData r s s₁ V V₁ W 𝒜} {Y : S.CompletedSpaceSplitting}

set_option maxHeartbeats 1600000 in
theorem reducedProjection_val_expMap_eq [Fact ContinuousExtensionProperties] [Fact PointEvaluationProperties] [Fact LocalOperatorsExist] [Fact FibreAlgebraOperationsContinuousLinear] [Fact FibreAlgebraGaugeGroupProperties] [Fact BundleCocyclesOrthogonal]
    [Fact HasGaugeActionLaws] [Fact ScaledSystemValid] [Fact PassiveBlockFibreAlgebra] (hS : S.IsAdmissible) (hY : Y.IsCompatible) (η : S.infinitesimalScale.CompletedLevel (7 + 2)) :
    Y.algebraRestriction (S.realization.groupToAlgebra (S.realization.gaugeSystem.expMap η)) = S.reducedRealization.gaugeGroupValue (S.reducedRealization.gaugeSystem.expMap (Y.infinitesimalEquiv η).1) := by
  have hE : ContinuousExtensionProperties := Fact.out
  have hP : S.jointRepresentation.IsQuaternionicUnitary := hS.isSplitWithCircleFactor.isQuaternionicUnitary.1
  have hP₁ : S.reducedRep.IsQuaternionicUnitary := hS.isSplitWithCircleFactor.isQuaternionicUnitary.2.1
  have hV : S.realization.scaledSystem.IsAdmissible := (Fact.out : ScaledSystemValid) X 𝒜 r s V S.jointRepresentation hP S.bundle S.path S.realization.scaledSystem S.realization.isGeometric
  have hV₁ : S.reducedRealization.scaledSystem.IsAdmissible := (Fact.out : ScaledSystemValid) X 𝒜 r s₁ V₁ S.reducedRep hP₁ S.reducedBundle S.reducedPath S.reducedRealization.scaledSystem S.reducedRealization.isGeometric
  obtain ⟨-, -, -, -, -, -, -, hU, -, hJ, -⟩ :=
    (Fact.out : PassiveBlockFibreAlgebra) r s s₁ V V₁ W S.jointRepresentation S.reducedRep S.factorMap S.reducedInclusion S.reducedProjection S.passiveRep S.passiveInclusion S.passiveProjection S.circleFactor hS.isSplitWithCircleFactor
  refine (hE _ S.infinitesimalScale _ S.infinitesimalScale (7 + 2) (7 + 2)).2.2.1.induction_on
    (p := fun η => Y.algebraRestriction (S.realization.groupToAlgebra (S.realization.gaugeSystem.expMap η)) = S.reducedRealization.gaugeGroupValue (S.reducedRealization.gaugeSystem.expMap (Y.infinitesimalEquiv η).1)) η
    (isClosed_eq (Y.algebraRestriction.continuous.comp (continuous_val_expMap S.realization.isLevelCompletion))
      ((continuous_val_expMap S.reducedRealization.isLevelCompletion).comp (continuous_fst.comp Y.infinitesimalEquiv.continuous))) ?_
  intro u
  obtain ⟨w, hw, hval⟩ := exists_expMap_eq_pointwise_exp hP S.realization.isGeometric hV S.realization.isLevelCompletion u
  obtain ⟨v, hv, hpA⟩ := hY.algebraRestriction_extends w
  obtain ⟨u₁, hu₁, hl⟩ := hY.infinitesimalEquiv_subsystem_extends u
  obtain ⟨w₁, hw₁, hval₁⟩ := exists_expMap_eq_pointwise_exp hP₁ S.reducedRealization.isGeometric hV₁ S.reducedRealization.isLevelCompletion u₁
  have hl' : (Y.infinitesimalEquiv (S.infinitesimalScale.toCompletedLevel (7 + 2) u)).1 = S.subInfinitesimalScale.toCompletedLevel (7 + 2) u₁ := hl
  have hpA' : Y.algebraRestriction (S.algebraScale.toCompletedLevel (7 + 2) w) = S.subAlgebraScale.toCompletedLevel (7 + 2) v := hpA
  show Y.algebraRestriction (S.realization.groupToAlgebra (S.realization.gaugeSystem.expMap (S.infinitesimalScale.toCompletedLevel (7 + 2) u))) = S.reducedRealization.gaugeGroupValue (S.reducedRealization.gaugeSystem.expMap (Y.infinitesimalEquiv (S.infinitesimalScale.toCompletedLevel (7 + 2) u)).1)
  rw [hval, hpA', hl', hval₁]
  congr 1
  apply smoothSections_ext
  intro a x hx
  rw [show v.1 a x = FibreAlgebra.restrict S.factorMap S.reducedInclusion S.reducedProjection (w.1 a x) from hv a hx, (hw₁ a x hx).1, (hw a x hx).1,
    (hU _ (hw a x hx).2 0).2.2, restrict_exp, (hJ _).2,
    show u₁.1 a x = InfinitesimalGaugeAlgebra.restrict S.factorMap (u.1 a x) from hu₁ a hx]

set_option maxHeartbeats 1600000 in
theorem splitting_action_expMap_fst_eq [Fact ContinuousExtensionProperties] [Fact PointEvaluationProperties] [Fact LocalOperatorsExist] [Fact FibreAlgebraOperationsContinuousLinear] [Fact FibreAlgebraGaugeGroupProperties] [Fact BundleCocyclesOrthogonal]
    [Fact HasGaugeActionLaws] [Fact ScaledSystemValid] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGlobalAxioms] (hS : S.IsAdmissible) (hY : Y.IsCompatible) {D : Y.ComponentData}
    (hD : Y.IsCompatibleData D) (η : S.infinitesimalScale.CompletedLevel (7 + 2)) :
    (Y.configEquiv (S.realization.gaugeSystem.action S.time (S.realization.gaugeSystem.expMap η) 0)).2.1 = D.functionDifferential (Y.infinitesimalEquiv η).2 := by
  have hE : ContinuousExtensionProperties := Fact.out
  have hP : S.jointRepresentation.IsQuaternionicUnitary := hS.isSplitWithCircleFactor.isQuaternionicUnitary.1
  have hV : S.realization.scaledSystem.IsAdmissible := (Fact.out : ScaledSystemValid) X 𝒜 r s V S.jointRepresentation hP S.bundle S.path S.realization.scaledSystem S.realization.isGeometric
  obtain ⟨-, -, -, -, -, -, -, ⟨Lg, hLg⟩, -, -, -, -, -, -, hmk, -, -⟩ :=
    (Fact.out : FibreAlgebraOperationsContinuousLinear) r s V S.jointRepresentation hP
  have hpre := (Fact.out : LevelCompletionGlobalAxioms) _ _ _ _ _ S.realization.scaledSystem hV 7 le_rfl S.timeSet S.realization.gaugeGroup S.realization.gaugeSystem S.realization.groupToAlgebra S.realization.isLevelCompletion
  have hc : Continuous fun η => S.realization.gaugeSystem.action S.time (S.realization.gaugeSystem.expMap η) 0 :=
    hpre.contDiff_action_expMap.continuous.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  refine (hE _ S.infinitesimalScale _ S.infinitesimalScale (7 + 2) (7 + 2)).2.2.1.induction_on
    (p := fun η => (Y.configEquiv (S.realization.gaugeSystem.action S.time (S.realization.gaugeSystem.expMap η) 0)).2.1 = D.functionDifferential (Y.infinitesimalEquiv η).2) η
    (isClosed_eq (continuous_fst.comp (continuous_snd.comp (Y.configEquiv.continuous.comp hc)))
      (D.functionDifferential.continuous.comp (continuous_snd.comp Y.infinitesimalEquiv.continuous))) ?_
  intro u
  obtain ⟨w, hw, hval⟩ := exists_expMap_eq_pointwise_exp hP S.realization.isGeometric hV S.realization.isLevelCompletion u
  have hvl := ((Fact.out : LevelCompletionExtendsSmoothData) _ _ _ _ _ S.realization.scaledSystem hV 7 le_rfl S.timeSet S.realization.gaugeGroup S.realization.gaugeSystem S.realization.groupToAlgebra
    S.realization.isLevelCompletion).2.1 w _ hval
  have hact : S.realization.gaugeSystem.action S.time (S.realization.gaugeSystem.expMap (S.infinitesimalScale.toCompletedLevel (7 + 2) u)) 0 = S.configScale.toCompletedLevel (7 + 1) (S.realization.scaledSystem.gaugeAction S.time w 0) := by
    have h := hvl.2.1 S.time 0
    rwa [map_zero] at h
  obtain ⟨v, hv, ha⟩ := hY.configEquiv_oneForm_extends (S.realization.scaledSystem.gaugeAction S.time w 0)
  obtain ⟨f₀, hf₀, hl⟩ := hY.infinitesimalEquiv_function_extends u
  obtain ⟨v', hv', hd⟩ := hD.isLinearData.neg_covDeriv_isLocal f₀
  have ha' : (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) (S.realization.scaledSystem.gaugeAction S.time w 0))).2.1 = Y.oneFormScale.toCompletedLevel (7 + 1) v := ha
  have hl' : (Y.infinitesimalEquiv (S.infinitesimalScale.toCompletedLevel (7 + 2) u)).2 = Y.functionScale.toCompletedLevel (7 + 2) f₀ := hl
  show (Y.configEquiv (S.realization.gaugeSystem.action S.time (S.realization.gaugeSystem.expMap (S.infinitesimalScale.toCompletedLevel (7 + 2) u)) 0)).2.1 = D.functionDifferential (Y.infinitesimalEquiv (S.infinitesimalScale.toCompletedLevel (7 + 2) u)).2
  rw [hact, ha', hl', hd]
  congr 1
  apply smoothSections_ext
  intro a x hx
  rw [show v.1 a x = oneFormMap (InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor) ((S.realization.scaledSystem.gaugeAction S.time w 0).1 a x).fst from hv a hx,
    show v'.1 a x = -covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (f₀.1 a) x from hv' a hx]
  exact circleComponent_action_exp_eq_neg_covariantDeriv Lg hLg (fun g a p m => (hmk g a p m).1) S.realization.isGeometric S.circleFactor S.time u w (fun a x hx => (hw a x hx).1)
    f₀.1 (fun a x hx => hf₀ a hx) a x hx
end
end GaugeExponential
end MonopoleEquations
