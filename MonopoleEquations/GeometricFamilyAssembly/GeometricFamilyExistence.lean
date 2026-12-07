import MonopoleEquations.GeometricFamilyAssembly.GeometricFamilyTubeData
open scoped ContDiff Topology RealInnerProductSpace Manifold ENNReal Real
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open FourManifoldQuotient
namespace BubbleGluing
open GeometricFamilyAssembly

theorem geometricFamily_exists [Fact ExistsGluedFrame] [Fact ExistsCollarWithEndChart] [Fact ExistsFillingHomotopyFourSphere] [Fact DepthFunctionProperties] [Fact EventuallyModelFrameRegionProperties] [Fact CompactGenericLocusInShallowRegion]
    [Fact ExistsLoopThroughInterface] [Fact EventuallyCellPotentialSmooth] [Fact ChartFrameSystemExists] [Fact SameImageCriteria] [Fact GluedFunctionsExist] [Fact CutoffQualitativeConditions] [Fact PieceChartBounds]
    [Fact QuantitativeControlForAllTimes] [Fact HasThinTubeEndOfCollarEnd] [Fact VolumeLowerBoundOfMultiplicity] [Fact LinkEquivalenceAdaptedLocalIsometryProperties] [Fact AdmissibleMetricPathRealizable] [Fact QuantitativeControlOfChartsAtTime]
    [Fact SignReversingLineFamilyOfChartLevel] : ThinTubeGeometricFamilyExists := by
  have := constantChoiceFilter_nontrivial
  obtain ⟨c, hcore, hcoll, hdb, hums, hfix, hloop, huk⟩ :=
    ((Fact.out : ExistsGluedFrame).and ((Fact.out : ExistsCollarWithEndChart).and ((Fact.out : DepthFunctionProperties).and
      ((Fact.out : EventuallyModelFrameRegionProperties).and ((Fact.out : CompactGenericLocusInShallowRegion).and ((Fact.out : ExistsLoopThroughInterface).and
        (Fact.out : EventuallyCellPotentialSmooth))))))).exists
  obtain ⟨C₁, hC₁, hcoreL⟩ := hcore
  obtain ⟨C, hC, hcollR⟩ := hcoll
  have hA : 1 ≤ c.lengthOffset := hdb.2.2.1
  obtain ⟨⟨u₀, hu₀⟩, hfixK⟩ := hfix
  obtain ⟨W, K₀, hWo, hWc, hK₀c, hK₀W, hloopK⟩ := hloop
  refine ⟨W, K₀, hWo, hWc, hK₀c, hK₀W, fun K hK hK₀K hKW => ?_⟩
  obtain ⟨C₅, hC₅⟩ := hloopK K hK hK₀K hKW C₁
  obtain ⟨C'', h1, h2, h3, h5⟩ : ∃ C'' : ℝ, 1 ≤ C'' ∧ 3 * C₁ + C + admissibilityConstant ≤ C'' ∧
      1 / volumeLowerBound C₁ (16 * (C₁ * ∏ D, (c.lengthOffset + c.depth D u₀))) ≤ C'' ∧ C₅ ≤ C'' :=
    ⟨max (max (3 * C₁ + C + admissibilityConstant) (1 / volumeLowerBound C₁ (16 * (C₁ * ∏ D, (c.lengthOffset + c.depth D u₀))))) (max 1 C₅),
      le_trans (le_max_left _ _) (le_max_right _ _), le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _), le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have hCf : C₅ ≤ 2 * C'' ^ 2 := by nlinarith
  refine ⟨2 * C'' ^ 2, by nlinarith, fun R η θ hR hη hθ => ?_⟩
  obtain ⟨L, hcL, ⟨g, hk, hgL, X, G, ⟨E⟩⟩, humL, hfixL, hloopL, hukL, hL1⟩ :=
    (hcoreL.and ((hcollR (1600 * C₁ * c.lengthOffset ^ 6 + admissibilityConstant) R η (θ / 20) (by linarith) hη (by positivity)).and
      (hums.and ((hfixK {u₀} (singleton_subset_iff.2 hu₀) isCompact_singleton).and ((hC₅ _ hCf).and
        (huk.and (eventually_ge_atTop (1 : ℝ)))))))).exists
  subst hgL
  obtain ⟨hok, e, f, hcg⟩ := hcL g hk rfl
  obtain ⟨Y, tY, cY, kY, M, hsph⟩ := (Fact.out : ExistsFillingHomotopyFourSphere) g hok X.collar
  obtain ⟨Sg, tS, cS, kS, scS, ⟨Fl⟩, ⟨hh⟩⟩ :=
    hsph simplyConnectedFillingMatrix (by left; simp [simplyConnectedFillingMatrix, Matrix.det_fin_two]) (by right; simp [simplyConnectedFillingMatrix])
  let 𝔞 : AssemblyData c C₁ (1600 * C₁ * c.lengthOffset ^ 6 + admissibilityConstant) C R η :=
    { gluingData := g, gluingData_params_eq := hk, isAdmissible := hok, extendedCollar := X, frame := e, scalarFunction := f, gluedFrameData := hcg, collarGeometry := G, modelSpace := Y, instTopologicalSpaceModelSpace := tY, instChartedSpaceModelSpace := cY,
      closedFourManifold_modelSpace := kY, quotientModel := M, filledSpace := Sg, instTopologicalSpaceFilledSpace := tS, instChartedSpaceFilledSpace := cS, closedFourManifold_filledSpace := kS, quotientFilling := Fl }
  letI : MeasurableSpace 𝔞.filledSpace := borel 𝔞.filledSpace
  haveI : BorelSpace 𝔞.filledSpace := ⟨rfl⟩
  obtain ⟨𝒜, B, S, Ω, hst, hGF, hlp, hT⟩ := exists_geometricFamily_with_tubeData (θ := θ) 𝔞 (humL g hk rfl hok) (hukL g rfl) hC₁ hC hA
    hL1 rfl hR hη hθ E u₀ (hfixL g hk rfl hok (mem_singleton u₀)) C'' h1 h2 h3 K₀ K hK hK₀K
    (fun ι F Ω ζ p hc had hp => hloopL g hk rfl hok e f hcg Sg ι F Ω ζ p hc had hp)
  exact ⟨Sg, tS, inferInstance, scS, inferInstance, cS, inferInstance, borel 𝔞.filledSpace, ⟨rfl⟩, ⟨hh⟩,
    𝒜, B, S, Ω, hst, hGF, hlp, hT⟩

instance instFactThinTubeGeometricFamilyExists
    [Fact ExistsGluedFrame] [Fact ExistsCollarWithEndChart] [Fact ExistsFillingHomotopyFourSphere] [Fact DepthFunctionProperties] [Fact EventuallyModelFrameRegionProperties] [Fact CompactGenericLocusInShallowRegion]
    [Fact ExistsLoopThroughInterface] [Fact EventuallyCellPotentialSmooth] [Fact ChartFrameSystemExists] [Fact SameImageCriteria] [Fact GluedFunctionsExist] [Fact CutoffQualitativeConditions] [Fact PieceChartBounds]
    [Fact QuantitativeControlForAllTimes] [Fact HasThinTubeEndOfCollarEnd] [Fact VolumeLowerBoundOfMultiplicity] [Fact LinkEquivalenceAdaptedLocalIsometryProperties] [Fact AdmissibleMetricPathRealizable] [Fact QuantitativeControlOfChartsAtTime]
    [Fact SignReversingLineFamilyOfChartLevel] : Fact ThinTubeGeometricFamilyExists := ⟨geometricFamily_exists⟩

end BubbleGluing
end MonopoleEquations
