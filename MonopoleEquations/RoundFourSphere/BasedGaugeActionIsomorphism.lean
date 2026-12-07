import MonopoleEquations.RoundFourSphere.GaugeOrbitDenseExtension
open scoped Topology ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeOrbitIsomorphism
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {T : InversionChartPair X} {r s : ℕ} {v : TwoChartConnection r s}

lemma scaledSystem_isAdmissible [Fact ScaledSystemValid] (Γ : AntiSelfDualGaugeSystem v T) : Γ.scaledSystem.IsAdmissible :=
  (Fact.out : ScaledSystemValid) X T.toFiniteAtlas r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) (zeroRepresentation_isQuaternionicUnitary r s) Γ.bundleData.bundle Γ.deformationPath Γ.scaledSystem Γ.isGeodesic

set_option maxHeartbeats 1600000 in
lemma equation_action_eq_zero_of_equation_eq_zero [Fact ScaledSystemValid] [Fact LevelCompletionGlobalAxioms] (Γ : AntiSelfDualGaugeSystem v T) (γ : Γ.completedRealization.gaugeGroup) (x : Γ.ConfigCompletion)
    (hx : Γ.gaugeSystem.fieldEquation 0 x = 0) : Γ.gaugeSystem.fieldEquation 0 (Γ.gaugeSystem.action 0 γ x) = 0 := by
  have hPre := (Fact.out : LevelCompletionGlobalAxioms) _ _ _ _ _ Γ.scaledSystem (scaledSystem_isAdmissible Γ) 7 le_rfl univ Γ.completedRealization.gaugeGroup Γ.completedRealization.gaugeSystem Γ.completedRealization.groupEmbedding
    Γ.completedRealization.isLevelCompletion
  rw [hPre.fieldEquation_action 0 x γ, hx, map_zero]

set_option maxHeartbeats 1600000 in
lemma exists_action_expMap_toConfigCompletion_eq [Fact ScaledSystemValid] [Fact LevelCompletionExtendsSmoothData] [Fact ContinuousExtensionProperties] (Γ : AntiSelfDualGaugeSystem v T) (ζ : Γ.bundleData.bundle.adjointCocycle.smoothSections)
    (u : Γ.smoothConfigSections) : ∃ u', Γ.gaugeSystem.action 0 (Γ.gaugeSystem.expMap (Γ.scaledSystem.infinitesimalScale.toCompletedLevel (7 + 2) ζ)) (Γ.toConfigCompletion u) = Γ.toConfigCompletion u' := by
  have hV := scaledSystem_isAdmissible Γ
  obtain ⟨g, -, hgι⟩ := hV.exp_generatorInclusion_mem_image (7 + 2) (by norm_num) ζ
  have hval : Γ.completedRealization.groupEmbedding (Γ.gaugeSystem.expMap (Γ.scaledSystem.infinitesimalScale.toCompletedLevel (7 + 2) ζ)) = Γ.scaledSystem.algebraScale.toCompletedLevel (7 + 2) g := by
    rw [Γ.completedRealization.isLevelCompletion.expMap_eq_exp, continuousExtension_toCompletedLevel (hV.isBoundedLinear_generatorInclusion _), hgι]
  have hVal := (Fact.out : LevelCompletionExtendsSmoothData) _ _ _ _ _ Γ.scaledSystem hV 7 le_rfl univ Γ.completedRealization.gaugeGroup Γ.completedRealization.gaugeSystem Γ.completedRealization.groupEmbedding Γ.completedRealization.isLevelCompletion
  exact ⟨Γ.scaledSystem.gaugeAction 0 g u, (hVal.2.1 g _ hval).2.1 0 u⟩

set_option maxHeartbeats 1600000 in
lemma exists_iso_of_based_gauge_action_eq [Fact ScaledSystemValid] [Fact GeometricSystemCorrespondence] [Fact LevelCompletionGaugeRegularity] [Fact ClutchedBundleFlatCorrespondence] [Fact PointEvaluationProperties]
    [Fact BundleCocyclesOrthogonal] [Fact FibreAlgebraOperationsContinuousLinear] [Fact ContinuousExtensionProperties] (hv : v.IsSmoothAntiSelfDual) (Γ : AntiSelfDualGaugeSystem v T) (ξ : Γ.scaledSystem.infinitesimalScale.CompletedLevel (7 + 2))
    (u u' : Γ.smoothConfigSections) (hξ : Γ.evalAtInfinity ξ = 0) (h : Γ.gaugeSystem.action 0 (Γ.gaugeSystem.expMap ξ) (Γ.toConfigCompletion u) = Γ.toConfigCompletion u') :
    ∃ h0 h1, (Γ.connectionOfSection u).BasedIsomorphism (Γ.connectionOfSection u') h0 h1 := by
  have hP := zeroRepresentation_isQuaternionicUnitary r s
  have hV := scaledSystem_isAdmissible Γ
  have hG := (Fact.out : LevelCompletionGaugeRegularity) _ _ _ _ _ Γ.scaledSystem hV 7 le_rfl univ Γ.completedRealization.gaugeGroup Γ.completedRealization.gaugeSystem Γ.completedRealization.groupEmbedding Γ.completedRealization.isLevelCompletion
  obtain ⟨g, hg, hval, hgu⟩ := hG.1 0 (Γ.gaugeSystem.expMap ξ) u u' h
  obtain ⟨g0, hg0, hgt⟩ := (Γ.isGeodesic.mem_gaugeGroup_iff g).1 hg
  have hSD := (Fact.out : ClutchedBundleFlatCorrespondence) r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) (fun _ => 0) hP X T v hv
  have hU : ∀ a y, y ∈ T.toFiniteAtlas.chartTarget a := fun a y => by rw [hSD.2.2.1 a]; trivial
  have hb : g0 T.infinityChartIndex 0 = 1 := by
    have hE := pointEvaluation_exp_eq_one_of_eval_eq_zero hP Γ.isGeodesic hV (m := 7 + 2) (by norm_num) (hU T.infinityChartIndex 0) ξ hξ
    rw [← Γ.completedRealization.isLevelCompletion.expMap_eq_exp, hval, pointEvaluation_algebraScale_toCompletedLevel hP Γ.isGeodesic (by norm_num) (hU T.infinityChartIndex 0), hgt T.infinityChartIndex 0 (hU T.infinityChartIndex 0)] at hE
    have hW := ((Fact.out : FibreAlgebraOperationsContinuousLinear) r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) hP).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h1 := congrArg FibreAlgebra.gaugePart hE
    rwa [QuaternionicRepresentation.gaugeToFibreAlgebra, (hW _ _ _ _).1, (hW _ _ _ _).1] at h1
  have hD := (Fact.out : GeometricSystemCorrespondence) X T.toFiniteAtlas r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) hP Γ.bundleData.bundle Γ.deformationPath Γ.scaledSystem Γ.isGeodesic 0
  have hA := (hD.2.2.2.1 g0 g hg0 hgt u).1
  rw [hgu] at hA
  refine ⟨g0 T.originChartIndex, g0 T.infinityChartIndex, (hSD.2.2.2 Γ.bundleData).2.2.2.2.2.2.2.2 g0 (Γ.connectionOfSection u) (Γ.connectionOfSection u') hg0 hb rfl rfl ?_⟩
  intro a
  funext y
  have hy := hA a (hU a y)
  simp only [DeformationPath.configuration, CompatibleMetric.applyGauge, Γ.referencePotential_eq 0, Γ.metric_eq 0, Γ.bundleData.frame_eq_stereographicSphere] at hy
  have hr : ∀ w : Γ.smoothConfigSections, (Γ.connectionOfSection w).roundPotentials a = fun x => v.roundPotentials a x + (w.1 a x).fst :=
    fun w => funext fun x => potential_add_apply v _ a x
  rw [hr u', hr u]
  exact hy

end GaugeOrbitIsomorphism
end MonopoleEquations
