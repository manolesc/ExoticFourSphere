import MonopoleEquations.ProductDecompositionDegree.PassiveBlockSplitting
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

theorem coefficient_eq_profile_smul_of_lt (hD : Y.IsCompatibleData D) (u : S.bundle.configCocycle.smoothSections) (n : Fin 3 → ℝ)
    (hn : S.extension.blockSqNorms (S.path.metric S.time) (S.path.configuration S.time u.1) = n) (hn1 : S.profile.saturationPoint < n 1)
    (hip : D.spinorInner (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) u)).2.2 (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) u)).2.2 = n 2) :
    S.realization.constraintMap S.time u = D.radialProfile (D.spinorInner (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) u)).2.2 (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) u)).2.2) • unitVector := by
  rw [hip, hD.cutoff_and_constants_eq.1]
  refine piLp_ext (W := ℝ) (ι := Fin 1) fun j => ?_
  rw [S.realization.isGeometricExtension.constraint_eq S.time u j, hn, blockWeightedExtension_coeff_eq S.profile S.blockProjection S.normDomain _ hn1]
  fin_cases j
  simp [unitVector]

set_option maxHeartbeats 1600000 in
theorem splitEquation_fst_eq_reducedEquation (hGD : GeometricSystemCorrespondence) (hPA : PassiveBlockFibreAlgebra) (hSV : LevelCompletionExtendsSmoothData) (hGV : ScaledSystemValid) (hNE : SmoothCompositionDifferentiable)
    (hKV : BundleCocyclesOrthogonal) (hS : S.IsAdmissible) (hY : Y.IsCompatible) (u : S.bundle.configCocycle.smoothSections)
    (hwt : S.extension.weightOperator (S.extension.blockSqNorms (S.path.metric S.time) (S.path.configuration S.time u.1)) = S.reducedInclusion ∘L S.reducedProjection) :
    (Y.equationEquiv (S.equationScale.toCompletedLevel 7 (S.realization.scaledSystem.equation S.time u + S.realization.extensionTerm S.time u))).1 =
      (S.reducedRealization.perturbedSystem S.pointwisePerturbation S.reducedDomain).fieldEquation S.reducedTime (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) u)).1 := by
  obtain ⟨w₁, hv1, hb⟩ := hY.equationEquiv_subsystem_extends (S.realization.scaledSystem.equation S.time u + S.realization.extensionTerm S.time u)
  obtain ⟨u1, hu1, ha⟩ := hY.configEquiv_subsystem_extends u
  have hPv := hS.isSplitWithCircleFactor.isQuaternionicUnitary
  have hA := passiveFibreCondition_of_passive hPA hS.isSplitWithCircleFactor
  have hV₁ := hGV X 𝒜 r s₁ V₁ S.reducedRep hPv.2.1 S.reducedBundle S.reducedPath S.reducedRealization.scaledSystem S.reducedRealization.isGeometric
  have hF₁ := ((hSV _ _ _ _ _ S.reducedRealization.scaledSystem hV₁ 7 le_rfl S.reducedTimeSet S.reducedRealization.gaugeGroup S.reducedRealization.gaugeSystem S.reducedRealization.gaugeGroupValue S.reducedRealization.isLevelCompletion).2.2.2.2
    S.reducedTime u1).1
  beta_reduce at hb ha
  rw [hb, ha]
  show S.subEquationScale.toCompletedLevel 7 w₁ = S.reducedRealization.gaugeSystem.fieldEquation S.reducedTime (S.subConfigScale.toCompletedLevel (7 + 1) u1) + S.reducedRealization.perturbationTerm S.pointwisePerturbation S.reducedTime (S.subConfigScale.toCompletedLevel (7 + 1) u1)
  rw [hF₁, perturbation_toCompletedLevel_eq_zero hNE hKV hPv.2.1 S.reducedRealization hS.pointwisePerturbation_isEquivariant.1 S.reducedTime hS.pointwisePerturbation_isEquivariant.2 u1, add_zero]
  congr 1
  apply Subtype.ext
  funext a x
  by_cases hx : x ∈ 𝒜.chartTarget a
  · have e1 := hv1 a hx
    have e2 := ((hGD X 𝒜 r s V S.jointRepresentation hPv.1 S.bundle S.path S.realization.scaledSystem S.realization.isGeometric S.time).2.2.2.2.2.2 u a x hx).1
    have e3 := S.realization.isGeometricExtension.extensionTerm_eq S.time u a x hx
    have e4 := ((hGD X 𝒜 r s₁ V₁ S.reducedRep hPv.2.1 S.reducedBundle S.reducedPath S.reducedRealization.scaledSystem S.reducedRealization.isGeometric S.reducedTime).2.2.2.2.2.2 u1 a x hx).1
    rw [e1, e4]
    beta_reduce
    rw [Submodule.coe_add, Pi.add_apply, Pi.add_apply, e2, e3, hwt, hS.reducedCoupling_eq_coupling_comp_inclusion]
    exact restrict_fieldEquation_eq_reducedEquation S.jointRepresentation S.reducedRep S.passiveRep S.factorMap S.reducedInclusion S.reducedProjection S.passiveProjection hA.polarizedMomentMap_eq_add hA.restrict_extendByZero hA.restrict_couplingScale
      hA.restrict_bracket hA.subrepProj_quaternionMul hA.subrepProj_infinitesimalAction hS.isSplitWithCircleFactor.isSubrepresentation_base.proj_incl hA.complementProj_inclusion_eq_zero
      (𝒜.chart a).open_target hx _ _ (hS.frame_eqOnTargets.1 a) (S.path.referencePotential S.time a) (S.reducedPath.referencePotential S.reducedTime a)
      (fun y hy => (hS.restrict_referencePotential_eq_reduced a y hy).1.symm) ((S.path.isConnection_referencePotential S.time).smooth a) (u.1 a) (u1.1 a)
      (fun y hy => hu1 a hy) (u.2.1.1 a) (S.path.coupling S.time) _ _ (hS.perturbation_eqOnTargets_zero.1 a hx) (hS.perturbation_eqOnTargets_zero.2 a hx)
  · rw [w₁.2.2 a x hx, (S.reducedRealization.scaledSystem.equation S.reducedTime u1).2.2 a x hx]
end
end MonopoleEquations.SplitFieldEquation
