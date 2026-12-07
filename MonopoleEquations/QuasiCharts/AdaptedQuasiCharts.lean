import MonopoleEquations.QuasiCharts.QuasiChartMultiplicity
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace TubeModelGeometry
open QuasiChartConstruction

theorem adaptedChartQuasiCharts [Fact IsRadialChange] [Fact IsModelMetric] [Fact ArgumentFormProperties] [Fact AdaptedChartFrameProperties] [Fact FarZonePotentialFrame] [Fact TubeAndFillingCharts]
    [Fact OrthogonalComplexStructureFacts] [Fact CurvatureQuantitiesIsometryInvariant] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions] [Fact FrameBoundsOfUniformBounds] [Fact FrameConditionStableUnderTwoJetPerturbation]
    [Fact MultiplicityCalculus] : AdaptedChartQuasiCharts := by
  have hZ : IsRadialChange := @Fact.out IsRadialChange _
  have hM : IsModelMetric := @Fact.out IsModelMetric _
  have hA : ArgumentFormProperties := @Fact.out ArgumentFormProperties _
  have hF : AdaptedChartFrameProperties := @Fact.out AdaptedChartFrameProperties _
  have hFar : FarZonePotentialFrame := @Fact.out FarZonePotentialFrame _
  have hCh : TubeAndFillingCharts := @Fact.out TubeAndFillingCharts _
  have hLO : OrthogonalComplexStructureFacts := @Fact.out OrthogonalComplexStructureFacts _
  have hKI : CurvatureQuantitiesIsometryInvariant := @Fact.out CurvatureQuantitiesIsometryInvariant _
  have hAlg : UniformDerivBoundsClosedUnderAlgebra := @Fact.out UniformDerivBoundsClosedUnderAlgebra _
  have hComp : UniformDerivBoundsClosedUnderComp := @Fact.out UniformDerivBoundsClosedUnderComp _
  have hFun : UniformDerivBoundsSpecialFunctions := @Fact.out UniformDerivBoundsSpecialFunctions _
  have hFr : FrameBoundsOfUniformBounds := @Fact.out FrameBoundsOfUniformBounds _
  have hKL : FrameConditionStableUnderTwoJetPerturbation := @Fact.out FrameConditionStableUnderTwoJetPerturbation _
  have hMu : MultiplicityCalculus := @Fact.out MultiplicityCalculus _
  intro K
  obtain ⟨C1, hC1, hfr⟩ := exists_frameBoundedOn_and_isSmoothOn_quasiChartFrame hZ hM hAlg hComp hFun hFr K
  obtain ⟨C2, hC2, hkv⟩ := exists_bound_quasiChartFrame_isApproxParallel hZ hM hA hF hFar hKI hLO hAlg hComp hFun hFr hKL K
  refine ⟨max C1 (max C2 (|K| + 1)), le_max_of_le_left hC1, ?_⟩
  intro k l ε _ hl hε κ g hg x hx
  have hle1 : C1 ≤ max C1 (max C2 (|K| + 1)) := le_max_left _ _
  have hle2 : C2 ≤ max C1 (max C2 (|K| + 1)) := (le_max_left _ _).trans (le_max_right _ _)
  have hle3 : |K| + 1 ≤ max C1 (max C2 (|K| + 1)) := (le_max_right _ _).trans (le_max_right _ _)
  have e0 : ((0 : RealFourSpace → ℝ) ∘ quasiChart K k l ε x) = fun _ => 0 := rfl
  refine ⟨quasiChart K k l ε x, quasiChartFrame K (evenCoordsToComplex x), quasiChart_zero K k l ε x, contDiffOn_quasiChart hA K k l ε hx,
    mapsTo_quasiChart K k l ε hx, (hfr _ hx).2, ?_, ?_, ?_, ?_, exists_multiplicityLe_branchedCoverMap_comp_quasiChart hCh hMu K k l ε hl hε hx, ?_⟩
  · intro ξ hξ
    have hξ' := mem_ball_zero_iff.1 hξ
    rw [frameChange_quasiChart_eq_one hZ hM hA hF K k l ε x ξ hl hε (quasiChartPlaneCoord_ne_zero K hx hξ') (quasiChartPlaneCoord_div_mem_slitPlane K hx hξ')]
    exact hLO.isOrientedOrthogonalNormalizingIf_one True
  · intro ξ hξ
    obtain ⟨h1, h2⟩ := (hfr _ hx).1 ξ hξ
    exact ⟨h1.trans hle1, fun j hj => (h2 j hj).trans hle1⟩
  · intro ξ _ j _
    rw [e0, iteratedFDeriv_zero_fun]
    simp only [Pi.zero_apply, norm_zero]
    linarith
  · rw [e0]
    split_ifs with h
    · have := quasiChartFrame_isApproxParallel_of_one_lt_norm hZ hM hA hF hFar hKI hLO K k l ε hl hε h (hfr _ hx).2
      rwa [e0] at this
    · obtain ⟨k1, k2, k3⟩ := hkv _ hx
      exact ⟨k1.trans hle2, k2.trans hle2, k3.trans hle2⟩
  · intro a
    obtain ⟨h1, h2, h3⟩ := hasBoundedDerivs_comp_quasiChartPlaneCoord K (hg a) (evenCoordsToComplex x)
    have e : ((fun y => g a (evenCoordsToComplex y)) ∘ quasiChart K k l ε x) = fun ξ => g a (quasiChartPlaneCoord K (evenCoordsToComplex x) ξ) :=
      funext fun ξ => by simp [evenCoordsToComplex_quasiChart]
    have e' : (fun ξ => g a (evenCoordsToComplex (quasiChart K k l ε x ξ)) - g a (evenCoordsToComplex x)) = fun ξ => g a (quasiChartPlaneCoord K (evenCoordsToComplex x) ξ) - g a (evenCoordsToComplex x) :=
      funext fun ξ => by rw [evenCoordsToComplex_quasiChart]
    refine ⟨?_, ?_, ?_⟩
    · show ContDiffOn ℝ ∞ ((fun y => g a (evenCoordsToComplex y)) ∘ quasiChart K k l ε x) _
      rw [e]; exact h1.contDiffOn
    · show IteratedFDerivBoundedOn (fun ξ => g a (evenCoordsToComplex (quasiChart K k l ε x ξ)) - g a (evenCoordsToComplex x)) _ _ _
      rw [e']
      exact fun ξ hξ j hj => (h2 ξ hξ j hj).trans hle3
    · intro ξ _
      show ‖fderiv ℝ ((fun y => g a (evenCoordsToComplex y)) ∘ quasiChart K k l ε x) ξ‖ ≤ _
      rw [e]; exact h3 ξ

instance instFactQuasiEstimate
    [Fact IsRadialChange] [Fact IsModelMetric] [Fact ArgumentFormProperties] [Fact AdaptedChartFrameProperties] [Fact FarZonePotentialFrame] [Fact TubeAndFillingCharts]
    [Fact OrthogonalComplexStructureFacts] [Fact CurvatureQuantitiesIsometryInvariant] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions] [Fact FrameBoundsOfUniformBounds] [Fact FrameConditionStableUnderTwoJetPerturbation]
    [Fact MultiplicityCalculus] : Fact AdaptedChartQuasiCharts := ⟨adaptedChartQuasiCharts⟩

end TubeModelGeometry
end MonopoleEquations
