import MonopoleEquations.RoundFourSphere.LinearizedGaugeFixingEvalAtInfinity
open scoped Topology ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
open LinearizedGaugeFixing

theorem antiSelfDualSystem_linearization_finiteIndex [Fact ClutchedBundleFlatCorrespondence] [Fact BundleCocyclesOrthogonal] [Fact PointEvaluationProperties] [Fact GeometricSystemCorrespondence] [Fact HasSmoothOperations]
    [Fact ParallelSectionProperties] [Fact ExtensionByZeroProperties] [Fact ScaledSystemValid] [Fact LevelCompletionGlobalAxioms] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionFiniteIndex]
    [Fact ContinuousExtensionProperties] [Fact HypoellipticConsequences] : FiniteIndexLinearConditions := by
  intro X _ _ _ _ _ _ _ T r s v hv Γ
  have hV : Γ.scaledSystem.IsAdmissible :=
    (Fact.out : ScaledSystemValid) X T.toFiniteAtlas r s ZeroDimensionalInnerProductSpace (zeroRepresentation r s) (zeroRepresentation_isQuaternionicUnitary r s) Γ.bundleData.bundle Γ.deformationPath Γ.scaledSystem Γ.isGeodesic
  have hR := Γ.completedRealization.isLevelCompletion
  refine ⟨(Fact.out : LevelCompletionGlobalAxioms) _ _ _ _ _ Γ.scaledSystem hV 7 le_rfl univ _ Γ.completedRealization.gaugeSystem Γ.completedRealization.groupEmbedding hR,
    equation_zero_eq_zero_of_smooth_equation_zero _ _ _ hR (smooth_equation_zero_eq_zero hv Γ),
    (((Fact.out : LevelCompletionFiniteIndex) _ _ _ _ _ Γ.scaledSystem hV 7 le_rfl univ _ Γ.completedRealization.gaugeSystem Γ.completedRealization.groupEmbedding hR).1 0 0).1,
    finiteIndex_gaugeFixing_comp_infinitesimalAction _ _ _ hV hR, ?_, dense_range_infinitesimalScale_toCompletedLevel _, evalAtInfinity_toCompletedLevel Γ, ?_⟩
  · intro ξ hev hξ
    obtain ⟨u, rfl, hdu⟩ := exists_smooth_of_gaugeFixing_infinitesimalAction_eq_zero _ _ _ hV hR ξ hξ
    rw [evalAtInfinity_toCompletedLevel] at hev
    rw [eq_zero_of_parallel_of_evalAtInfinity_eq_zero hv Γ u hdu hev, map_zero]
  · intro ξ hev
    exact mem_closure_smooth_ker_of_eval_eq_zero _ (((Fact.out : ContinuousExtensionProperties) _ Γ.scaledSystem.infinitesimalScale _ Γ.scaledSystem.infinitesimalScale (7 + 2) (7 + 2)).2.2.1) Γ.evalAtInfinity
      (smoothSectionEval Γ.bundleData.bundle.adjointCocycle T.infinityChartIndex 0) (evalAtInfinity_toCompletedLevel Γ) (surjective_pointEvaluation_infinity Γ) ξ hev

instance instFactGaugeSystemLinearization
    [Fact ClutchedBundleFlatCorrespondence] [Fact BundleCocyclesOrthogonal] [Fact PointEvaluationProperties] [Fact GeometricSystemCorrespondence] [Fact HasSmoothOperations]
    [Fact ParallelSectionProperties] [Fact ExtensionByZeroProperties] [Fact ScaledSystemValid] [Fact LevelCompletionGlobalAxioms] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionFiniteIndex]
    [Fact ContinuousExtensionProperties] [Fact HypoellipticConsequences] : Fact FiniteIndexLinearConditions := ⟨antiSelfDualSystem_linearization_finiteIndex⟩

end MonopoleEquations
