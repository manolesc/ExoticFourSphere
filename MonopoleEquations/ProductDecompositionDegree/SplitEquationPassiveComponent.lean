import MonopoleEquations.ProductDecompositionDegree.SplitEquationReducedComponent
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations.SplitFieldEquation
open MonopoleEquations

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {r s s₁ : ℕ}
  {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  (S : CoupledTheoryData r s s₁ V V₁ W 𝒜) (Y : S.CompletedSpaceSplitting) (D : Y.ComponentData)

set_option maxHeartbeats 1600000 in
theorem splitEquation_snd_fst_eq_selfDualDeriv (hDD : CodiffSelfDualIdentities) (hGD : GeometricSystemCorrespondence) (hPA : PassiveBlockFibreAlgebra) (hS : S.IsAdmissible) (hY : Y.IsCompatible)
    (hD : Y.IsCompatibleData D) (u : S.bundle.configCocycle.smoothSections)
    (hwt : S.extension.weightOperator (S.extension.blockSqNorms (S.path.metric S.time) (S.path.configuration S.time u.1)) = S.reducedInclusion ∘L S.reducedProjection) :
    (Y.equationEquiv (S.equationScale.toCompletedLevel 7 (S.realization.scaledSystem.equation S.time u + S.realization.extensionTerm S.time u))).2.1 = D.circleSelfDualDiff (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) u)).2.1 := by
  obtain ⟨w₂, hv2, hb⟩ := hY.equationEquiv_selfDual_extends (S.realization.scaledSystem.equation S.time u + S.realization.extensionTerm S.time u)
  obtain ⟨ub, hub, ha⟩ := hY.configEquiv_oneForm_extends u
  obtain ⟨vb, hvb, hd⟩ := hD.isLinearData.exteriorDeriv_isLocal ub
  have hPv := hS.isSplitWithCircleFactor.isQuaternionicUnitary
  have hA := passiveFibreCondition_of_passive hPA hS.isSplitWithCircleFactor
  beta_reduce at hb ha
  rw [hb, ha, hd]
  congr 1
  apply Subtype.ext
  funext a x
  by_cases hx : x ∈ 𝒜.chartTarget a
  · have e1 := hv2 a hx
    have e2 := ((hGD X 𝒜 r s V S.jointRepresentation hPv.1 S.bundle S.path S.realization.scaledSystem S.realization.isGeometric S.time).2.2.2.2.2.2 u a x hx).1
    have e3 := S.realization.isGeometricExtension.extensionTerm_eq S.time u a x hx
    have e5 := hvb a hx
    rw [e1, e5]
    beta_reduce
    rw [Submodule.coe_add, Pi.add_apply, Pi.add_apply, e2, e3, hwt]
    exact circleFactorCoord_fieldEquation_eq_codiffSelfDual hDD S.jointRepresentation S.reducedRep S.passiveRep S.factorMap S.reducedInclusion S.reducedProjection S.passiveProjection S.circleFactor hA.polarizedMomentMap_eq_add hA.circleFactorCoord_extendByZero hA.complementProj_inclusion_eq_zero hA.circleFactorCoord_bracket_eq_zero
      (𝒜.chart a).open_target hx _ (S.path.referencePotential S.time a) ((S.path.isConnection_referencePotential S.time).smooth a) (fun m => (hS.restrict_referencePotential_eq_reduced a x hx).2 m)
      (u.1 a) (u.2.1.1 a) (ub.1 a) (fun y hy => hub a hy) (S.path.coupling S.time) _ (hS.perturbation_eqOnTargets_zero.1 a hx)
  · rw [w₂.2.2 a x hx, vb.2.2 a x hx]

set_option maxHeartbeats 1600000 in
theorem splitEquation_snd_snd_eq_passiveOperator (hES : ContinuousExtensionProperties) (hGD : GeometricSystemCorrespondence) (hPA : PassiveBlockFibreAlgebra) (hS : S.IsAdmissible) (hY : Y.IsCompatible)
    (hD : Y.IsCompatibleData D) (u : S.bundle.configCocycle.smoothSections) :
    (Y.equationEquiv (S.equationScale.toCompletedLevel 7 (S.realization.scaledSystem.equation S.time u + S.realization.extensionTerm S.time u))).2.2 =
      D.fiberOperator ((Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) u)).1, (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) u)).2.1) (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) u)).2.2 := by
  obtain ⟨vpass, hv3, hb⟩ := hY.equationEquiv_passive_extends (S.realization.scaledSystem.equation S.time u + S.realization.extensionTerm S.time u)
  obtain ⟨u1, hu1, ha1⟩ := hY.configEquiv_subsystem_extends u
  obtain ⟨ub, hub, ha2⟩ := hY.configEquiv_oneForm_extends u
  obtain ⟨us, hus, ha3⟩ := hY.configEquiv_passive_extends u
  obtain ⟨D₀, Bl, hD₀, hBl, hDr⟩ := hD.passiveDeriv_eq_local_add_bilinear
  obtain ⟨z', hz'⟩ := hY.configSplitting_surjective_on_smooth u1 ub 0
  obtain ⟨w1, hw1, hz1⟩ := hY.configEquiv_subsystem_extends z'
  obtain ⟨wb, hwb, hz2⟩ := hY.configEquiv_oneForm_extends z'
  obtain ⟨vD, hvD, hd0⟩ := hD₀ us
  obtain ⟨vB, hvB, hbl⟩ := hBl z' us
  have hPv := hS.isSplitWithCircleFactor.isQuaternionicUnitary
  have hA := passiveFibreCondition_of_passive hPA hS.isSplitWithCircleFactor
  beta_reduce at hb ha1 ha2 ha3 hz1 hz2 hbl
  have hsymm : Y.configEquiv.symm (S.subConfigScale.toCompletedLevel (7 + 1) u1, Y.oneFormScale.toCompletedLevel (7 + 1) ub, 0) = S.configScale.toCompletedLevel (7 + 1) z' := by
    rw [ContinuousLinearEquiv.symm_apply_eq, hz', map_zero]
  have hw1' : w1 = u1 := (hES _ S.subConfigScale _ S.subConfigScale 0 (7 + 1)).2.2.2.1 (by rw [← hz1, hz'])
  have hwb' : wb = ub := (hES _ Y.oneFormScale _ Y.oneFormScale 0 (7 + 1)).2.2.2.1 (by rw [← hz2, hz'])
  have hDr' : D.fiberOperator (S.subConfigScale.toCompletedLevel (7 + 1) u1, Y.oneFormScale.toCompletedLevel (7 + 1) ub) = D₀ + Bl (S.configScale.toCompletedLevel (7 + 1) z') := by
    rw [hDr]
    show D₀ + Bl (Y.configEquiv.symm (S.subConfigScale.toCompletedLevel (7 + 1) u1, Y.oneFormScale.toCompletedLevel (7 + 1) ub, 0)) = _
    rw [hsymm]
  rw [hb, ha1, ha2, ha3, hDr', ContinuousLinearMap.add_apply, hd0, hbl, ← map_add]
  congr 1
  apply Subtype.ext
  funext a x
  by_cases hx : x ∈ 𝒜.chartTarget a
  · have e1 := hv3 a hx
    have e2 := ((hGD X 𝒜 r s V S.jointRepresentation hPv.1 S.bundle S.path S.realization.scaledSystem S.realization.isGeometric S.time).2.2.2.2.2.2 u a x hx).1
    have e3 := S.realization.isGeometricExtension.extensionTerm_eq S.time u a x hx
    have e5 := hvD a hx
    have e6 := hvB a x hx
    have h1 : oneFormMap (InfinitesimalGaugeAlgebra.restrict S.factorMap) (z'.1 a x).fst = oneFormMap (InfinitesimalGaugeAlgebra.restrict S.factorMap) (u.1 a x).fst :=
      congrArg WithLp.fst ((hw1 a hx).symm.trans ((congrArg (fun q : S.reducedBundle.configCocycle.smoothSections => q.1 a x) hw1').trans
        (hu1 a hx)))
    have h2 : oneFormMap (InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor) (z'.1 a x).fst = oneFormMap (InfinitesimalGaugeAlgebra.circleFactorCoord S.circleFactor) (u.1 a x).fst :=
      (hwb a hx).symm.trans ((congrArg (fun q : S.oneFormCocycle.smoothSections => q.1 a x) hwb').trans (hub a hx))
    rw [e1]
    beta_reduce
    rw [Submodule.coe_add, Pi.add_apply, Pi.add_apply, Submodule.coe_add, Pi.add_apply, Pi.add_apply,
      e2, e3, e5, e6]
    exact passiveMap_fieldEquation_snd_eq S.jointRepresentation S.passiveRep S.passiveProjection hA.complementProj_quaternionMul hA.complementProj_infinitesimalAction (𝒜.chart a).open_target hx _ (S.path.referencePotential S.time a) (u.1 a)
      (u.2.1.1 a) (us.1 a) (fun y hy => hus a hy) _ (oneForm_ext_of_restrict_circleFactorCoord S.factorMap S.circleFactor hA.extendByZero_restrict_add_circleFactorCoord_smul _ _ h1 h2) _ _
  · rw [vpass.2.2 a x hx, Submodule.coe_add, Pi.add_apply, Pi.add_apply, vD.2.2 a x hx, vB.2.2 a x hx,
      add_zero]
end
end MonopoleEquations.SplitFieldEquation
