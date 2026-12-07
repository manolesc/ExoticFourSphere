import MonopoleEquations.CollarDepthCharts.FrameFunctionAlongDepthMap
open scoped ContDiff Topology Real ComplexConjugate
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LogConformalDepthChart
open MonopoleEquations.BubbleGluing

theorem schedule_eq_zero_of_le_depth_rpow (a : DeformationData) (hS : ScheduleProperties a) (s t : ℝ) (h1 : t ≤ a.constantData.gluing.depth ^ (1 / 5 : ℝ)) (h2 : 0 < t) :
    a.schedule s t = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hSs⟩ := hS
  exact ((hSs s).2.2.1 t).2.1 h1 h2

theorem interiorEstimate_of_scheduleProperties [Fact OrthogonalComplexStructureFacts] [Fact CarriesFrameFunctionProperties] [Fact NormalizationPropertiesHold] [Fact MonopoleEquations.BubbleGluing.TubeStripPropertiesHold] [Fact MemMiddleDomainIffTubeCoords] (a : DeformationData)
    (C₁ : ℝ) (hadm : a.IsAdmissible C₁) (hS : ScheduleProperties a) (hT : DepthMapProperties a) (hsmooth : SmoothnessCondition a)
    (hN : IsAdmissibleDepth a.constantData.constants a.constantData.kappa a.boundConstant a.constantData.gluing.depth) : TubePotentialModelCondition a := by
  intro x hx b hb hUM
  obtain ⟨-, -, -, -, -, -, -, hA, hκ, hκ8⟩ := hadm.constant_bounds
  obtain ⟨hL1, hkk, h7, h5, hCB, hb1, hs1, haM⟩ := hN
  have hA' : 1 ≤ a.constantData.constants.lengthOffset := hA
  have hab := abs_nonneg a.constantData.constants.initialDepth
  have hab' := abs_nonneg (depthThreshold a.constantData.constants.parameters)
  obtain ⟨hk1, hkA⟩ := hkk hκ
  have hg := hadm.gluing_isAdmissible
  have hk : a.constantData.gluing.params = a.constantData.constants.parameters := hadm.gluing_params_eq_parameters
  have hL : 0 < a.constantData.gluing.depth := by linarith
  obtain ⟨hUAo, -, -, -, -, hcase, -⟩ := hadm.domain_estimate a.collar hadm.isAdaptedExtendedCollar
  have hc := hcase x hx b hb hUM
  have hxZ : secondComplexCoordinate x ∈ a.constantData.gluing.cuspComplement := hx.1.1
  have hlx : sixteenthRoot a.constantData.gluing.depth < logConformalFactor a.constantData.constants a.constantData.gluing x := hx.1.2.2
  have hNrm := (Fact.out : NormalizationPropertiesHold) a.constantData.gluing hg
  have ev3 : ∀ᶠ y in 𝓝 x, y ∈ a.domainAwayFromTube := hUAo.mem_nhds hx
  rcases exists_tubePoint_of_hasExtendedCoverCoords a.constantData.gluing x b hb with ⟨hb1', j, hp, ht⟩ | ⟨hb1', j, k, hp, ht, hn⟩
  · have hM : a.constantData.gluing.normalizedTubeChart .horizontalDeck (faceTwoThreeTubePoint a.constantData.gluing j x) ∈ a.constantData.gluing.middleDomain := ht ▸ hb.1
    have hB : secondComplexCoordinate x ∈ a.constantData.gluing.sheetRegion j := mem_sheetRegion a.constantData.gluing hg hL j _ _ hp hM rfl
    have hbe : a.constantData.baseData.depth (secondComplexCoordinate x) = 0 := (hadm.baseGeometry.depth_eq_zero_of_mem_deckBase j _ hB).2
    have hlam : logConformalFactor a.constantData.constants a.constantData.gluing x < 2 * sixteenthRoot a.constantData.gluing.depth := by
      rcases hc with h | h
      · exact h
      · rw [hbe] at h; linarith
    have ev1 := eventually_mem_normalizedTubeDomain_middleDomain a.constantData.gluing hg .horizontalDeck (faceTwoThreeTubePoint a.constantData.gluing j) x (continuousAt_faceTwoThreeTubePoint _ _ _) hp hM
    have ev2 : ∀ᶠ y in 𝓝 x, logConformalFactor a.constantData.constants a.constantData.gluing y < 2 * sixteenthRoot a.constantData.gluing.depth :=
      (continuousAt_logConformalFactor a C₁ hadm x hxZ).eventually (Iio_mem_nhds hlam)
    have hh : ∀ y, secondComplexCoordinate y ∈ a.constantData.gluing.sheetRegion j →
        piecewiseDepth a.constantData.constants a.constantData.gluing (secondComplexCoordinate y) = horizontalPosDepth a.constantData.constants a.constantData.gluing (Complex.exp (secondComplexCoordinate y - j * a.constantData.gluing.depth)) :=
      fun y hy => hadm.lowest_order_estimate.1 j _ hy
    have hne := (hNrm.bijOn_fromNormalized .horizontalDeck).mapsTo ⟨hNrm.fst_ne_zero_of_mem_normalizedTubeDomain .horizontalDeck _ hp, hp.1, hp.2.1⟩
    have hraw := tubeLogWeight_horizontalDeck_eq_logConformalFactor a.constantData j x (hh x hB) hne.1
    refine ⟨.horizontalDeck, a.constantData.gluing.fromNormalized .horizontalDeck (faceTwoThreeTubePoint a.constantData.gluing j x), ⟨hne.1, hne.2.1, hne.2.2, ?_⟩,
      a.constantData.tubeCoordHorizontalDeck j ∘ logConformalDepthMap a.constantData.constants a.constantData.gluing, 1, ?_, ?_, ?_, ?_, ?_⟩
    · have := tubeLogWeight_sub_le_of_faceMultiplicity_eq_one a.constantData.constants.initialDepth (depthThreshold a.constantData.constants.parameters) .horizontalDeck (a.constantData.gluing.fromNormalized .horizontalDeck (faceTwoThreeTubePoint a.constantData.gluing j x)) (by simp [faceMultiplicity, isVertical])
      linarith
    · rw [← ht]; simp only [GluingData.normalizedTubeChart, hk]
    · rw [hraw]; linarith
    · simp only [Function.comp]; rw [← tubeCoordHorizontalDeck_logConformalDepthMap a.constantData j x (hh x hB), complexPairToRealFourSpace_realFourSpaceToComplexPair]
    · filter_upwards [ev1] with y ⟨hpy, hMy⟩
      have hBy := mem_sheetRegion a.constantData.gluing hg hL j _ _ hpy hMy rfl
      simp only [Function.comp]
      rw [tubeCoordHorizontalDeck_logConformalDepthMap a.constantData j y (hh y hBy), hb1', ← hk]
      exact hasExtendedCoverCoords_horizontalDeck a.constantData.gluing j y hpy hMy
    · intro s
      apply carriesFrameFunctionAt_comp_logConformalDepthMap a C₁ hadm hS hT hsmooth hk1 s x hx (a.constantData.tubeCoordHorizontalDeck j) _ _ 1
        (fun y' => secondComplexCoordinate y' ∈ a.constantData.gluing.sheetRegion j ∧ BubblingData.height y' < a.constantData.kappa * a.constantData.gluing.depth ∧ a.schedule s (BubblingData.height y') = 0)
      · intro y' hy' ⟨h1, h2, h3⟩
        have := hadm.geometricChartProperties.sheetChart_isSmoothNear (DeformationData.widthParameter s) j y' hy' h1 h2
        rw [h3]; exact this
      · filter_upwards [ev1, ev2, ev3] with y ⟨hpy, hMy⟩ hly hyU
        have hBy := mem_sheetRegion a.constantData.gluing hg hL j _ _ hpy hMy rfl
        have hlyl : sixteenthRoot a.constantData.gluing.depth < logConformalFactor a.constantData.constants a.constantData.gluing y := hyU.1.2.2
        refine ⟨hyU, ⟨?_, ?_, ?_⟩, geometricChart_eq_logConformalDepthMap a C₁ hadm hS hk1 s y hyU.1.1 (Or.inl (by linarith))⟩
        · show (realFourSpaceToComplexPair (logConformalDepthMap a.constantData.constants a.constantData.gluing y)).2 ∈ _; rw [realFourSpaceToComplexPair_logConformalDepthMap_snd]; exact hBy
        · rw [height_logConformalDepthMap]; linarith
        · rw [height_logConformalDepthMap]; exact schedule_eq_zero_of_le_depth_rpow a hS s _ (by linarith) (by linarith)
  · have hM : a.constantData.gluing.normalizedTubeChart .horizontalNeg (faceOneThreeTubePoint a.constantData.gluing j k x) ∈ a.constantData.gluing.middleDomain := ht ▸ hb.1
    have hB : secondComplexCoordinate x ∈ a.constantData.gluing.latticeDiskRegion j k := mem_latticeDiskRegion a.constantData.gluing hg hL j k _ _ hp hM hxZ hn rfl
    have ev1 := eventually_mem_normalizedTubeDomain_middleDomain a.constantData.gluing hg .horizontalNeg (faceOneThreeTubePoint a.constantData.gluing j k) x (continuousAt_faceOneThreeTubePoint _ _ _ x hxZ hn) hp hM
    have evn : ∀ᶠ y in 𝓝 x, ‖secondComplexCoordinate y - a.constantData.gluing.torusLattice j k‖ < 1 :=
      ((continuous_secondComplexCoord.sub continuous_const).norm.continuousAt).eventually (Iio_mem_nhds hn)
    have evc : ∀ᶠ y in 𝓝 x, logConformalFactor a.constantData.constants a.constantData.gluing y < 2 * sixteenthRoot a.constantData.gluing.depth ∨ 2 / 5 * a.constantData.gluing.depth < a.constantData.baseData.depth (secondComplexCoordinate y) := by
      rcases hc with h | h
      · exact ((continuousAt_logConformalFactor a C₁ hadm x hxZ).eventually (Iio_mem_nhds h)).mono fun y hy => Or.inl hy
      · exact ((continuousAt_depth_secondComplexCoord a C₁ hadm x hxZ).eventually (Ioi_mem_nhds h)).mono fun y hy => Or.inr hy
    have hh : ∀ y, secondComplexCoordinate y ∈ a.constantData.gluing.latticeDiskRegion j k → piecewiseDepth a.constantData.constants a.constantData.gluing (secondComplexCoordinate y) = horizontalNegDepth a.constantData.constants a.constantData.gluing (secondComplexCoordinate y - a.constantData.gluing.torusLattice j k) :=
      fun y hy => hadm.lowest_order_estimate.2.1 j k _ hy
    have hne := (hNrm.bijOn_fromNormalized .horizontalNeg).mapsTo ⟨hNrm.fst_ne_zero_of_mem_normalizedTubeDomain .horizontalNeg _ hp, hp.1, hp.2.1⟩
    have hraw := tubeLogWeight_horizontalNeg_eq_logConformalFactor a.constantData j k x (hh x hB) hne.1
    have hκL : a.constantData.kappa * a.constantData.gluing.depth ≤ a.constantData.gluing.depth / 10 ^ 8 := by
      have := mul_le_mul_of_nonneg_right hκ8 hL.le; linarith
    refine ⟨.horizontalNeg, a.constantData.gluing.fromNormalized .horizontalNeg (faceOneThreeTubePoint a.constantData.gluing j k x), ⟨hne.1, hne.2.1, hne.2.2, ?_⟩,
      a.constantData.tubeCoordHorizontalNeg j k ∘ logConformalDepthMap a.constantData.constants a.constantData.gluing, -1, ?_, ?_, ?_, ?_, ?_⟩
    · have := tubeLogWeight_sub_le_of_faceMultiplicity_eq_one a.constantData.constants.initialDepth (depthThreshold a.constantData.constants.parameters) .horizontalNeg (a.constantData.gluing.fromNormalized .horizontalNeg (faceOneThreeTubePoint a.constantData.gluing j k x)) (by simp [faceMultiplicity, isVertical])
      linarith
    · rw [← ht]; simp only [GluingData.normalizedTubeChart, hk]
    · rw [hraw]; linarith
    · simp only [Function.comp]; rw [← tubeCoordHorizontalNeg_logConformalDepthMap a.constantData j k x (hh x hB), complexPairToRealFourSpace_realFourSpaceToComplexPair]
    · filter_upwards [ev1, evn, ev3] with y ⟨hpy, hMy⟩ hny hyU
      have hBy := mem_latticeDiskRegion a.constantData.gluing hg hL j k _ _ hpy hMy hyU.1.1 hny rfl
      simp only [Function.comp]
      rw [tubeCoordHorizontalNeg_logConformalDepthMap a.constantData j k y (hh y hBy), hb1', ← hk]
      exact hasExtendedCoverCoords_horizontalNeg a.constantData.gluing j k y hpy hMy hny
    · intro s
      apply carriesFrameFunctionAt_comp_logConformalDepthMap a C₁ hadm hS hT hsmooth hk1 s x hx (a.constantData.tubeCoordHorizontalNeg j k) _ _ (-1)
        (fun y' => secondComplexCoordinate y' ∈ a.constantData.gluing.latticeDiskRegion j k ∧ (a.schedule s (BubblingData.height y') = 0 ∨ a.boundConstant ≤ a.constantData.baseDepth y') ∧
          (BubblingData.height y' < a.constantData.kappa * a.constantData.gluing.depth ∨ 3 * a.constantData.kappa * a.constantData.gluing.depth < a.constantData.constants.lengthOffset + a.constantData.baseDepth y'))
      · intro y' hy' ⟨h1, h2, h3⟩
        exact hadm.geometricChartProperties.latticeDiskChart_isSmoothNear (DeformationData.widthParameter s) (a.schedule s (BubblingData.height y')) j k y' hy' h1 h2 h3
      · filter_upwards [ev1, evn, ev3, evc] with y ⟨hpy, hMy⟩ hny hyU hcy
        have hBy := mem_latticeDiskRegion a.constantData.gluing hg hL j k _ _ hpy hMy hyU.1.1 hny rfl
        have hlyl : sixteenthRoot a.constantData.gluing.depth < logConformalFactor a.constantData.constants a.constantData.gluing y := hyU.1.2.2
        have hbeT : a.constantData.baseDepth (logConformalDepthMap a.constantData.constants a.constantData.gluing y) = a.constantData.baseData.depth (secondComplexCoordinate y) := by
          simp only [BubblingData.baseDepth]; rw [realFourSpaceToComplexPair_logConformalDepthMap_snd]
        have hbe0 : 0 ≤ a.constantData.baseData.depth (secondComplexCoordinate y) := ((hadm.lowest_order_estimate.2.2.2 _ hyU.1.1).2.1)
        rcases hcy with hly | hby
        · refine ⟨hyU, ⟨?_, Or.inl ?_, Or.inl ?_⟩, geometricChart_eq_logConformalDepthMap a C₁ hadm hS hk1 s y hyU.1.1 (Or.inl (by linarith))⟩
          · show (realFourSpaceToComplexPair (logConformalDepthMap a.constantData.constants a.constantData.gluing y)).2 ∈ _; rw [realFourSpaceToComplexPair_logConformalDepthMap_snd]; exact hBy
          · rw [height_logConformalDepthMap]; exact schedule_eq_zero_of_le_depth_rpow a hS s _ (by linarith) (by linarith)
          · rw [height_logConformalDepthMap]; linarith
        · refine ⟨hyU, ⟨?_, Or.inr ?_, Or.inr ?_⟩, geometricChart_eq_logConformalDepthMap a C₁ hadm hS hk1 s y hyU.1.1 (Or.inr (by linarith))⟩
          · show (realFourSpaceToComplexPair (logConformalDepthMap a.constantData.constants a.constantData.gluing y)).2 ∈ _; rw [realFourSpaceToComplexPair_logConformalDepthMap_snd]; exact hBy
          · rw [hbeT]; linarith
          · rw [hbeT]; linarith

end MonopoleEquations.LogConformalDepthChart

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.LogConformalDepthChart

theorem interiorEstimate_of_facts [Fact SchedulePropertiesHold] [Fact GeometricChartPropertiesHold] [Fact SmoothnessConditionHolds] [Fact CarriesFrameFunctionProperties] [Fact OrthogonalComplexStructureFacts] [Fact NormalizationPropertiesHold]
    [Fact MonopoleEquations.BubbleGluing.TubeStripPropertiesHold] [Fact MemMiddleDomainIffTubeCoords] : TubePotentialModelConditionHolds := by
  have h1 := (Fact.out : SchedulePropertiesHold).and_const ((Fact.out : GeometricChartPropertiesHold).and_const (Fact.out : SmoothnessConditionHolds))
  have h2 : HoldsForAdmissibleData fun a _ => ∃ C₁, a.IsAdmissible C₁ ∧ IsAdmissibleDepth a.constantData.constants a.constantData.kappa a.boundConstant a.depth :=
    HoldsForAdmissibleData.of_eventually_large (N := fun c κ CB _ _ _ _ _ _ _ _ L => IsAdmissibleDepth c κ CB L)
      (fun c κ CB _ _ _ _ _ _ _ => Filter.Eventually.of_forall fun _ => eventually_isAdmissibleDepth c κ CB)
  exact (h1.and_const h2).mono fun a _ C₁ _ hadm h => interiorEstimate_of_scheduleProperties a C₁ hadm h.1.1 h.1.2.1 h.1.2.2 h.2.choose_spec.2

instance instFactTubePotentialModelConditionHolds
    [Fact SchedulePropertiesHold] [Fact GeometricChartPropertiesHold] [Fact SmoothnessConditionHolds] [Fact CarriesFrameFunctionProperties] [Fact OrthogonalComplexStructureFacts] [Fact NormalizationPropertiesHold]
    [Fact MonopoleEquations.BubbleGluing.TubeStripPropertiesHold] [Fact MemMiddleDomainIffTubeCoords] : Fact TubePotentialModelConditionHolds := ⟨interiorEstimate_of_facts⟩

end MonopoleEquations.BubbleGluing
