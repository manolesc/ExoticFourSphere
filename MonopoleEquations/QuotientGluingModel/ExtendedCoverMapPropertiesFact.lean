import MonopoleEquations.QuotientGluingModel.ExtendedCoverMapPieces
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.ExtendedCoverInjectivity

theorem extendedCoverInjectivityHypotheses_of_isAdmissible [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact NeighborPropertiesHold] [Fact TubeStripPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact TubeChartsCompatibleAtCrossings]
    [Fact GluingMapsAreStripGluingMaps] [Fact FoldingMapsAreInvolutions] [Fact HorizontalDeckFoldRelProperties] [Fact PairGluingIsFolding] [Fact FoldGluingIsFolding] [Fact ExtendedCoverCoordsPropertiesHold] [Fact LabelSwapIsFold]
    [Fact TopologicalPropertiesHold] [Fact FourManifoldQuotient.EtalePreservedByFolding] (g : GluingData) (hO : g.IsAdmissible) : ExtendedCoverInjectivityHypotheses g := by
  have F1 := (Fact.out : PairGluingIsFolding) g hO
  have F2 := (Fact.out : FoldGluingIsFolding) g hO
  have hES : FourManifoldQuotient.EtalePreservedByFolding := Fact.out
  have hE0 := hES.1 LabeledPiece g.pieceDomain ((Fact.out : TopologicalPropertiesHold) g hO).isOpen_pieceDomain
  have hE1 := hES.2 LabeledPiece g.pieceDomain (IdentityRel g.pieceDomain) g.PairGluingSymm g.pairGluingCutoff hE0 F1
  have hE2 := hES.2 LabeledPiece g.pieceDomain g.RelAfterWalls g.FoldGluing g.foldCutoff hE1 F2
  exact ⟨hO, (Fact.out : ParameterBoundsHold) g hO, (Fact.out : NormalizationPropertiesHold) g hO, (Fact.out : NeighborPropertiesHold) g hO,
    (Fact.out : TubeStripPropertiesHold) g hO, (Fact.out : MiddleDomainPropertiesHold) g hO, Fact.out, Fact.out, Fact.out, Fact.out,
    F1, F2, (Fact.out : ExtendedCoverCoordsPropertiesHold) g hO, Fact.out, hE2⟩

theorem extendedCoverMapProperties_holds [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact NeighborPropertiesHold] [Fact TubeStripPropertiesHold] [Fact MiddleDomainPropertiesHold]
    [Fact TubeChartsCompatibleAtCrossings] [Fact GluingMapsAreStripGluingMaps] [Fact FoldingMapsAreInvolutions] [Fact HorizontalDeckFoldRelProperties] [Fact PairGluingIsFolding] [Fact FoldGluingIsFolding] [Fact ExtendedCoverCoordsPropertiesHold]
    [Fact LabelSwapIsFold] [Fact TopologicalPropertiesHold] [Fact FourManifoldQuotient.EtalePreservedByFolding] [Fact CoverCoordsPropertiesHold] : ExtendedCoverMapProperties := by
  intro g hO C X _ _ _ M
  have H := extendedCoverInjectivityHypotheses_of_isAdmissible g hO
  have hZ := H.extendedCoverCoordsProperties
  have hB := H.neighborProperties
  have hZO : g.CoverCoordsProperties := (Fact.out : CoverCoordsPropertiesHold) g hO
  refine ⟨?_, fun y a ha => extendedCoverMap_eq_pieceMap hB hZ M ha, ?_, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro y ⟨a, ha⟩
    obtain ⟨φ, -, -, hev⟩ := hZ.exists_localDiffeomorph y a ha
    exact Filter.mem_of_superset hev (fun y' h' => ⟨_, h'⟩)
  · rintro y ⟨a, ha⟩
    obtain ⟨φ, hφ, hφy, hev⟩ := hZ.exists_localDiffeomorph y a ha
    have he : IsLocalDiffeomorphAt modelComplexTwoSpace (𝓡 4) ∞ (M.pieceMap a.1) (φ y) := by
      rw [hφy]; exact M.isQuotientPresentation.isLocalDiffeomorphAt a.1 a.2 (mem_pieceDomain_of_hasExtendedCoverCoords g hB ha)
    have hc := (hφ : IsLocalDiffeomorphAt modelComplexTwoSpace modelComplexTwoSpace ∞ φ y).comp (hg := he)
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq hc ?_
    filter_upwards [hev] with y' h'
    exact (extendedCoverMap_eq_pieceMap hB hZ M h').symm
  · rintro y ⟨a, ha⟩ y' ⟨a', ha'⟩
    rw [extendedCoverMap_eq_pieceMap hB hZ M ha, extendedCoverMap_eq_pieceMap hB hZ M ha', M.involution_pieceMap a.1 a.2 (mem_pieceDomain_of_hasExtendedCoverCoords g hB ha)]
    refine ⟨(M.isQuotientPresentation.eq_iff_rel _ _ _ (mem_pieceDomain_of_hasExtendedCoverCoords g hB ha) _ (mem_pieceDomain_of_hasExtendedCoverCoords g hB ha')).trans
      ⟨fun h => eq_add_torusLattice_of_relAfterSectors g H ha ha' h, ?_⟩,
      (M.isQuotientPresentation.eq_iff_rel _ _ _ (mem_pieceDomain_swapLabel_of_hasExtendedCoverCoords g hB ha) _ (mem_pieceDomain_of_hasExtendedCoverCoords g hB ha')).trans
      ⟨fun h => coords_of_relAfterSectors_swapLabel g H ha ha' h, ?_⟩⟩
    · rintro ⟨e1, j, k, e2⟩
      have h1 := hZ.add_torusLattice y a j k ha
      have : (y.1, y.2 + g.torusLattice j k) = y' := Prod.ext e1.symm e2.symm
      rw [this] at h1
      exact relAfterSectors_of_relAfterWalls g (hZ.pieces_related y' a a' h1 ha')
    · rintro ⟨hl, e1, j, k, hR⟩
      have hz := hZ.hasCoverCoords_of_scaledLogNorm_lt_one y a ha (abs_lt.1 hl).2
      obtain ⟨a'', hza, hR2⟩ := (H.extendedCoverCoords_fold g hO y a hz).2 _ hR
      have h1 := hZ.add_torusLattice _ a'' (-j) (-k) (hZ.of_hasCoverCoords _ _ hza)
      have e3 : y'.2 + g.torusLattice j k + g.torusLattice (-j) (-k) = y'.2 := by
        rw [add_assoc, torusLattice_add]; simp [GluingData.torusLattice]
      have : ((conj y.1)⁻¹, y'.2 + g.torusLattice j k + g.torusLattice (-j) (-k)) = y' := Prod.ext e1.symm e3
      rw [this] at h1
      exact relAfterSectors_of_relAfterFolds g (H.relAfterFolds_isEtale.trans _ _ _ hR2 (Or.inl (hZ.pieces_related y' a'' a' h1 ha')))
  · intro t₁ θ z hz
    have hr0 : 0 < g.heightUnit := by linarith [hundred_le_heightUnit g H.cutoffProfileProperties]
    have hn : ‖(C.coverCoords t₁ θ z).1‖ = Real.exp (C.heightFunction z.im) := by
      simp [FixedCurveCollar.coverCoords, Circle.norm_coe]
    have hy1 : (C.coverCoords t₁ θ z).1 ≠ 0 := by
      rw [← norm_pos_iff, hn]; exact Real.exp_pos _
    have hlr : |g.scaledLogNorm (C.coverCoords t₁ θ z).1| < 1 := by
      rw [GluingData.scaledLogNorm, logNorm, hn, Real.log_exp, abs_div, abs_of_pos hr0, div_lt_one hr0]
      exact C.abs_height_lt_heightUnit _ (lt_of_le_of_lt (Complex.abs_im_le_norm z) hz)
    have hzb : (C.coverCoords t₁ θ z).2 ∈ g.cuspComplement := C.map_mem_awayFromCusps θ z.re (lt_of_le_of_lt (Complex.abs_re_le_norm z) hz)
    obtain ⟨a, ha⟩ := hZO.exists_of_mem_cuspComplement _ hy1 hlr hzb
    have hx := hZ.of_hasCoverCoords _ _ ha
    exact ⟨⟨a, hx⟩, (M.tube_eq_pieceMap t₁ θ z a hz ha).trans (extendedCoverMap_eq_pieceMap hB hZ M hx).symm⟩

instance instFactProjectionProperties
    [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact NeighborPropertiesHold] [Fact TubeStripPropertiesHold] [Fact MiddleDomainPropertiesHold]
    [Fact TubeChartsCompatibleAtCrossings] [Fact GluingMapsAreStripGluingMaps] [Fact FoldingMapsAreInvolutions] [Fact HorizontalDeckFoldRelProperties] [Fact PairGluingIsFolding] [Fact FoldGluingIsFolding] [Fact ExtendedCoverCoordsPropertiesHold]
    [Fact LabelSwapIsFold] [Fact TopologicalPropertiesHold] [Fact FourManifoldQuotient.EtalePreservedByFolding] [Fact CoverCoordsPropertiesHold] : Fact ExtendedCoverMapProperties := ⟨extendedCoverMapProperties_holds⟩

end MonopoleEquations.BubbleGluing
