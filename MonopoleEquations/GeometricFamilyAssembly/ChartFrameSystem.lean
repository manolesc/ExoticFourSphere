import MonopoleEquations.GeometricFamilyAssembly.ChartCenterCovering
open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.GluedChartAtlas

theorem chartFrameSystemExists_holds [Fact SameImageCriteria] [Fact ExtendedCoverMapProperties] [Fact TubeModelGeometry.TubeAndFillingCharts] [Fact TubeModelGeometry.AdaptedChartFrameProperties] [Fact OrthogonalComplexStructureFacts]
    [Fact LocalDiffeomorphCriteria] [Fact TopologicalPropertiesHold] [Fact BubbleGluing.CompactPiecesSaturate] : ChartFrameSystemExists := by
  intro c C₁ C₀ C R η 𝔞 hU
  refine ⟨⟨LocalFrameSystem.mk 𝔞.chartDomain 𝔞.chartMap 𝔞.chartFrame (isOpen_chartDomain 𝔞 hU) (fun i u hu => isLocalDiffeomorphAt_chartMap 𝔞 hU i u hu)
      (fun i => (contDiffOn_chartFrame_and_isInvertible 𝔞 i).1) (fun i s u hu => (contDiffOn_chartFrame_and_isInvertible 𝔞 i).2 s u hu) (fun p => ?_), rfl, rfl, rfl⟩,
    chartCenters_subset_chartDomain 𝔞 hU, exists_mem_chartCenters_chartMap_eq 𝔞 hU, isOpen_complementImageClosedBall 𝔞, chartMap_centralRegion_notMem_complementImageClosedBall 𝔞, exists_chartMap_eq_of_notMem_complementImageClosedBall 𝔞 hU,
    fun i u hu hi hP => chartMap_mem_complementImageClosedBall 𝔞 hU i u hu hi hP⟩
  obtain ⟨i, u, hu, he⟩ := exists_mem_chartCenters_chartMap_eq 𝔞 hU p
  exact ⟨i, u, chartCenters_subset_chartDomain 𝔞 hU i hu, he⟩

instance instFactSystemExists
    [Fact SameImageCriteria] [Fact ExtendedCoverMapProperties] [Fact TubeModelGeometry.TubeAndFillingCharts] [Fact TubeModelGeometry.AdaptedChartFrameProperties] [Fact OrthogonalComplexStructureFacts]
    [Fact LocalDiffeomorphCriteria] [Fact TopologicalPropertiesHold] [Fact BubbleGluing.CompactPiecesSaturate] : Fact ChartFrameSystemExists := ⟨chartFrameSystemExists_holds⟩

end MonopoleEquations.BubbleGluing
