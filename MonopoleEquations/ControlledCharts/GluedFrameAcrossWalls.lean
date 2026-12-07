import MonopoleEquations.ControlledCharts.TubeGluingFrameTransport
open scoped ContDiff Topology Real RealInnerProductSpace Manifold ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeGluingMaps
open MonopoleEquations.BubbleGluing

theorem exists_local_map_carriesFrameFunctionAt_of_gluing [Fact CarriesFrameFunctionProperties] [Fact OrthogonalComplexStructureFacts] [Fact LogAbsDetFDerivPullbackProperties] [Fact FrameOfMetricCalculus] [Fact HolomorphicMapCalculus] {c : ConstantChoice} {g : GluingData}
    (E : GluingInterfaceHypotheses c g) : ∀ a b : LabeledPiece × ComplexTwoSpace, g.PairGluingSymm a b ∨ g.TubeGluing .verticalDeck .verticalDeck true (fun p p' => p' = verticalFoldingMap p) a b ∨
      g.TubeGluing .verticalInv .verticalInv true (fun p p' => p' = verticalFoldingMap p) a b →
    IsShallow c (3 / 2 * g.depth) a.2 → IsShallow c (3 / 2 * g.depth) b.2 → ∃ Φ : ComplexTwoSpace → ComplexTwoSpace, Φ a.2 = b.2 ∧
      (∀ᶠ u in 𝓝 a.2, g.RelAfterFolds (a.1, u) (b.1, Φ u)) ∧
      CarriesFrameFunctionAt (c.gluedFrame g.depth) (c.gluedFrame g.depth) (c.gluedLogVolume g.depth) (c.gluedLogVolume g.depth) (realMapOfComplexPairMap Φ) (boolSign (xor a.1.2 b.1.2)) (complexPairToRealFourSpace a.2) := by
  intro a b hab hsa hsb
  have invol := E.isStripGluingMap_folds_involutive.2.2.2.2.2
  rcases hab with ((h | h) | (h | h)) | h | h
  · have hs : boolSign (xor a.1.2 b.1.2) = -1 := by rw [h.2.2.1]; cases a.1.2 <;> rfl
    obtain ⟨Φ, h0, hr, hC⟩ := exists_carriesFrameFunctionAt_of_tubeGluing E (by decide) (by decide)
      (fun q hq => ⟨E.isStripGluingMap_walls.1.1.mapsTo hq, E.normalCoordinateProperties.fromNormalized_horizontalGluingMap q hq.1⟩) E.tubeModelPotentialsAgreeAcross_walls.1 h hsa hsb
    refine ⟨Φ, h0, ?_, hs ▸ hC⟩
    filter_upwards [hr] with u hu
    have := mem_pieceDomain_of_tubeGluing g hu
    exact relAfterFolds_of_pairGluingSymm g this.1 this.2 (Or.inl (Or.inl hu))
  · have hs : boolSign (xor a.1.2 b.1.2) = 1 := by rw [h.2.2.1]; cases a.1.2 <;> rfl
    obtain ⟨Φ, h0, hr, hC⟩ := exists_carriesFrameFunctionAt_of_tubeGluing E (by decide) (by decide)
      (fun q hq => ⟨E.isStripGluingMap_walls.2.1.mapsTo hq, E.normalCoordinateProperties.fromNormalized_verticalGluingMap q hq.1 hq.2.1 hq.2.2.1⟩) E.tubeModelPotentialsAgreeAcross_walls.2.2.1 h hsa hsb
    refine ⟨Φ, h0, ?_, hs ▸ hC⟩
    filter_upwards [hr] with u hu
    have := mem_pieceDomain_of_tubeGluing g hu
    exact relAfterFolds_of_pairGluingSymm g this.1 this.2 (Or.inl (Or.inr hu))
  · have hs : boolSign (xor a.1.2 b.1.2) = -1 := by rw [h.2.2.1]; cases b.1.2 <;> rfl
    have hmaps : ∀ q ∈ g.tubeStrip .horizontalNegDeck 1, horizontalGluingMap q ∈ g.tubeStrip .horizontal 1 ∧ g.fromNormalized .horizontal (horizontalGluingMap q) = g.normalizedHorizontalGluingMap (g.fromNormalized .horizontalNegDeck q) := by
      intro q hq
      obtain ⟨r, hr, rfl⟩ := E.isStripGluingMap_walls.1.1.surjOn hq
      rw [invol]
      exact ⟨hr, by rw [E.normalCoordinateProperties.fromNormalized_horizontalGluingMap r hr.1, normalizedHorizontalGluingMap_apply_apply g E.expNegDepth_pos]⟩
    obtain ⟨Φ, h0, hr, hC⟩ := exists_carriesFrameFunctionAt_of_tubeGluing_symm E (D := .horizontal) (D' := .horizontalNegDeck) (by decide) (by decide) invol invol
      (fun q hq => E.isStripGluingMap_walls.1.1.mapsTo hq) hmaps
      (fun p0 h0 r0 _ h1 r1 b1' => carriesFrameFunctionAt_potentialFrame_of_pullback c g.depth E.carries_of_mem_deepLocus E.isSmoothNear_tubeModelPotential h1 r1 b1' (E.tubeModelPotentialsAgreeAcross_walls.2.1 p0 h0 h1 r0 r1)) h hsa hsb
    refine ⟨Φ, h0, ?_, hs ▸ hC⟩
    filter_upwards [hr] with u hu
    have := mem_pieceDomain_of_tubeGluing g hu
    exact relAfterFolds_of_pairGluingSymm g this.2 this.1 (Or.inr (Or.inl hu))
  · have hs : boolSign (xor a.1.2 b.1.2) = 1 := by rw [h.2.2.1]; cases b.1.2 <;> rfl
    have hmaps : ∀ q ∈ g.tubeStrip .vertical 1, verticalGluingMapInv q ∈ g.tubeStrip .verticalInvDeck 1 ∧ g.fromNormalized .verticalInvDeck (verticalGluingMapInv q) = normalizedVerticalGluingMapInv g (g.fromNormalized .vertical q) := by
      intro q hq
      obtain ⟨r, hr, rfl⟩ := E.isStripGluingMap_walls.2.1.surjOn hq
      rw [verticalGluingMapInv_verticalGluingMap]
      exact ⟨hr, by rw [E.normalCoordinateProperties.fromNormalized_verticalGluingMap r hr.1 hr.2.1 hr.2.2.1, normalizedVerticalGluingMapInv_normalizedVerticalGluingMap g E.expNegDepth_pos]⟩
    obtain ⟨Φ, h0, hr, hC⟩ := exists_carriesFrameFunctionAt_of_tubeGluing_symm E (D := .verticalInvDeck) (D' := .vertical) (by decide) (by decide) verticalGluingMap_verticalGluingMapInv verticalGluingMapInv_verticalGluingMap
      (fun q hq => E.isStripGluingMap_walls.2.1.mapsTo hq) hmaps
      (fun p0 h0 r0 b0 h1 r1 b1' => carriesFrameFunctionAt_normalizedVerticalGluingMapInv E h0 r0 b0 h1 r1 b1') h hsa hsb
    refine ⟨Φ, h0, ?_, hs ▸ hC⟩
    filter_upwards [hr] with u hu
    have := mem_pieceDomain_of_tubeGluing g hu
    exact relAfterFolds_of_pairGluingSymm g this.2 this.1 (Or.inr (Or.inr hu))
  · have hs : boolSign (xor a.1.2 b.1.2) = -1 := by rw [h.2.2.1]; cases a.1.2 <;> rfl
    obtain ⟨Φ, h0, hr, hC⟩ := exists_carriesFrameFunctionAt_of_tubeGluing E (by decide) (by decide)
      (fun q hq => ⟨E.isStripGluingMap_folds_involutive.1.1.mapsTo hq, (E.normalCoordinateProperties.fromNormalized_verticalFoldingMap q hq.1 hq.2.1 hq.2.2.1).1⟩) E.tubeModelPotentialsAgreeAcross_walls.2.2.2.1 h hsa hsb
    refine ⟨Φ, h0, ?_, hs ▸ hC⟩
    filter_upwards [hr] with u hu
    have := mem_pieceDomain_of_tubeGluing g hu
    exact relAfterFolds_of_foldGluing g this.1 this.2 (Or.inl hu)
  · have hs : boolSign (xor a.1.2 b.1.2) = -1 := by rw [h.2.2.1]; cases a.1.2 <;> rfl
    obtain ⟨Φ, h0, hr, hC⟩ := exists_carriesFrameFunctionAt_of_tubeGluing E (by decide) (by decide)
      (fun q hq => ⟨E.isStripGluingMap_folds_involutive.2.1.1.mapsTo hq, (E.normalCoordinateProperties.fromNormalized_verticalFoldingMap q hq.1 hq.2.1 hq.2.2.1).2⟩) E.tubeModelPotentialsAgreeAcross_walls.2.2.2.2 h hsa hsb
    refine ⟨Φ, h0, ?_, hs ▸ hC⟩
    filter_upwards [hr] with u hu
    have := mem_pieceDomain_of_tubeGluing g hu
    exact relAfterFolds_of_foldGluing g this.1 this.2 (Or.inr (Or.inl hu))

theorem three_mul_errorZoneDepth_lt_depth_div_hundred {L : ℝ} (hL : 90000 < L) : 3 * errorZoneDepth L < L / 100 := by
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have h1 : L ^ (1 / 24 : ℝ) ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have h2 : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hs0 : 0 ≤ L ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hs : 300 < L ^ (1 / 2 : ℝ) := by
    by_contra hc; have hc' := not_lt.mp hc; nlinarith
  show 3 * L ^ (1 / 24 : ℝ) < L / 100
  nlinarith

end MonopoleEquations.TubeGluingMaps

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.TubeGluingMaps

theorem gluedFrameCarriedAcrossWalls [Fact DeepTubeCarriesModelFrame] [Fact GluedFrameSmoothOnPotentialDomain] [Fact GluingTubeModelPotentialsAgree] [Fact NormalizedPointDepthEstimate] [Fact MiddleDomainDepthStable] [Fact PotentialsSmooth]
    [Fact DepthFunctionProperties] [Fact CarriesFrameFunctionProperties] [Fact OrthogonalComplexStructureFacts] [Fact LogAbsDetFDerivPullbackProperties] [Fact FrameOfMetricCalculus] [Fact HolomorphicMapCalculus]
    [Fact NormalizationPropertiesHold] [Fact TubeStripPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact GluingMapsAreStripGluingMaps] [Fact FoldingMapsAreInvolutions] : GluedFrameCarriedAcrossWalls := by
  unfold GluedFrameCarriedAcrossWalls
  filter_upwards [(Fact.out : DeepTubeCarriesModelFrame), (Fact.out : GluedFrameSmoothOnPotentialDomain), (Fact.out : GluingTubeModelPotentialsAgree), (Fact.out : NormalizedPointDepthEstimate),
    (Fact.out : MiddleDomainDepthStable), (Fact.out : PotentialsSmooth), (Fact.out : DepthFunctionProperties)] with c hMc hSc hWc hDpc hMtc hPSc hDBc
  obtain ⟨C, -, hSc⟩ := hSc
  obtain ⟨C', hDpc⟩ := hDpc
  filter_upwards [hMc, hSc, hWc, hDpc, hMtc, eventually_gt_atTop (90000 : ℝ)] with L hML hSL hWL hDpL hMtL hLbig
  intro g hk hL
  subst hL
  have hMt := hMtL g hk rfl
  have hadm := hMt.1
  have hDp := hDpL g hk rfl
  have ht : 0 ≤ scaleParameter c g.depth := by
    unfold scaleParameter; apply inv_nonneg.mpr; linarith [hDBc.2.2.1]
  have E : GluingInterfaceHypotheses c g :=
    { params_eq := hk
      carries_of_mem_deepLocus := fun D p h r b => hML D p h r (Or.inl b)
      isSmoothNear_tubeModelPotential := fun D p h r => hPSc.2.2.2 (scaleParameter c g.depth) D ht p h (((hPSc.2.1 (scaleParameter c g.depth) ht).2.2.1) r)
      gluedMetricOperator_pos_and_invertible := fun u hu => ⟨(hSL.2.2 u hu).2.1, (hSL.2.2 u hu).2.2.1⟩
      isOpen_potentialDomain := (hPSc.2.1 (scaleParameter c g.depth) ht).1
      normalCoordinateProperties := (Fact.out : NormalizationPropertiesHold) g hadm
      stripProperties := (Fact.out : TubeStripPropertiesHold) g hadm
      middleDomainProperties := (Fact.out : MiddleDomainPropertiesHold) g hadm
      tubeAtlas := hadm.1
      normal_mem_deepLocus := fun D p h1 h2 h3 h4 => ⟨(hDp.2 D p h1 h2 h3 h4).1, (hDp.2 D p h1 h2 h3 h4).2.1⟩
      mem_potentialDomain_of_isShallow := hMt.2.1
      three_mul_errorZoneDepth_lt_depth_div := three_mul_errorZoneDepth_lt_depth_div_hundred hLbig
      expNegDepth_pos := Real.exp_pos _
      isStripGluingMap_walls := (Fact.out : GluingMapsAreStripGluingMaps) g hadm
      isStripGluingMap_folds_involutive := (Fact.out : FoldingMapsAreInvolutions) g hadm
      tubeModelPotentialsAgreeAcross_walls := hWL g hk rfl }
  exact exists_local_map_carriesFrameFunctionAt_of_gluing E

instance instFactGeometricFaceEstimate
    [Fact DeepTubeCarriesModelFrame] [Fact GluedFrameSmoothOnPotentialDomain] [Fact GluingTubeModelPotentialsAgree] [Fact NormalizedPointDepthEstimate] [Fact MiddleDomainDepthStable] [Fact PotentialsSmooth]
    [Fact DepthFunctionProperties] [Fact CarriesFrameFunctionProperties] [Fact OrthogonalComplexStructureFacts] [Fact LogAbsDetFDerivPullbackProperties] [Fact FrameOfMetricCalculus] [Fact HolomorphicMapCalculus]
    [Fact NormalizationPropertiesHold] [Fact TubeStripPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact GluingMapsAreStripGluingMaps] [Fact FoldingMapsAreInvolutions] : Fact GluedFrameCarriedAcrossWalls := ⟨gluedFrameCarriedAcrossWalls⟩

end MonopoleEquations.BubbleGluing
