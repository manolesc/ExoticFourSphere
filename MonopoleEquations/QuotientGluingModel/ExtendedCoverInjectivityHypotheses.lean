import MonopoleEquations.QuotientGluingModel.FoldGluingPartners
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.ExtendedCoverInjectivity
open MonopoleEquations.BubbleGluing FourManifoldQuotient.LogNormEstimates

variable (g : GluingData)

theorem labelMatchesDeckTube_swapLabel_iff (c : LabeledPiece × ComplexTwoSpace) : LabelMatchesDeckTube g (swapLabel c.1, c.2) ↔ ¬ LabelMatchesDeckTube g c := by
  unfold LabelMatchesDeckTube; simp only [swapLabel]; cases c.1.2 <;> simp

structure ExtendedCoverInjectivityHypotheses : Prop where
  isAdmissible : g.IsAdmissible
  cutoffProfileProperties : g.CutoffProfileProperties
  normalizationProperties : g.FromNormalizedProperties
  neighborProperties : g.TubeNeighborProperties
  tubeStripProperties : g.NormalizedTubeChartProperties
  middleDomainProperties : g.MiddleDomainProperties
  tubeCharts_compatible : TubeChartsCompatibleAtCrossings
  gluingMaps_eq_stripGluing : GluingMapsAreStripGluingMaps
  foldingMaps_involutive : FoldingMapsAreInvolutions
  horizontalDeckFoldRel_properties : MonopoleEquations.BubbleGluing.HorizontalDeckFoldRelProperties
  pairGluing_isFolding : IsFoldingInvolution g.pieceDomain (IdentityRel g.pieceDomain) g.PairGluingSymm g.pairGluingCutoff
  foldGluing_isFolding : IsFoldingInvolution g.pieceDomain g.RelAfterWalls g.FoldGluing g.foldCutoff
  extendedCoverCoordsProperties : g.ExtendedCoverCoordsProperties
  extendedCoverCoords_fold : LabelSwapIsFold
  relAfterFolds_isEtale : IsEtaleEquivalence g.pieceDomain g.RelAfterFolds

theorem eq_add_torusLattice_of_relAfterSectors (H : ExtendedCoverInjectivityHypotheses g) {y y' : ComplexTwoSpace} {a a' : LabeledPiece × ComplexTwoSpace} (hy : g.HasExtendedCoverCoords y a) (hy' : g.HasExtendedCoverCoords y' a')
    (h : g.RelAfterSectors a a') : y'.1 = y.1 ∧ ∃ j k, y'.2 = y.2 + g.torusLattice j k := by
  obtain ⟨hta, hTa⟩ := middleTubePoint_and_label_of_hasExtendedCoverCoords g H.neighborProperties hy
  obtain ⟨hta', hTa'⟩ := middleTubePoint_and_label_of_hasExtendedCoverCoords g H.neighborProperties hy'
  have h2 := relAfterFolds_of_relAfterSectors_of_middle g h hta.1 hta'.1
  rcases relAfterWalls_or_label_swap_of_relAfterFolds g H.isAdmissible H.cutoffProfileProperties H.neighborProperties H.tubeStripProperties H.middleDomainProperties H.tubeCharts_compatible H.gluingMaps_eq_stripGluing H.foldingMaps_involutive H.horizontalDeckFoldRel_properties H.pairGluing_isFolding H.foldGluing_isFolding hta hta' h2 with h1 | ⟨-, hT⟩
  · rcases (relAfterWalls_iff g).1 h1 with ⟨-, rfl⟩ | hφ
    · exact sameModLattice_of_hasExtendedCoverCoords g H.tubeStripProperties hy hy'
    · exact sameModLattice_of_pairGluingSymm g H.isAdmissible H.cutoffProfileProperties H.normalizationProperties H.neighborProperties H.tubeStripProperties H.middleDomainProperties H.tubeCharts_compatible hy hy' hφ
  · exact absurd hTa (hT.1 hTa')

theorem coords_of_relAfterSectors_swapLabel (H : ExtendedCoverInjectivityHypotheses g) {y y' : ComplexTwoSpace} {a a' : LabeledPiece × ComplexTwoSpace} (hy : g.HasExtendedCoverCoords y a) (hy' : g.HasExtendedCoverCoords y' a')
    (h : g.RelAfterSectors (swapLabel a.1, a.2) a') :
    |g.scaledLogNorm y.1| < 1 ∧ y'.1 = (conj y.1)⁻¹ ∧ ∃ j k, g.IsReflection y.2 (y'.2 + g.torusLattice j k) := by
  obtain ⟨hta, hTa⟩ := middleTubePoint_and_label_of_hasExtendedCoverCoords g H.neighborProperties hy
  obtain ⟨hta', hTa'⟩ := middleTubePoint_and_label_of_hasExtendedCoverCoords g H.neighborProperties hy'
  have hb : IsMiddleHorizontalTubePoint g (swapLabel a.1, a.2) := ⟨hta.1, hta.2.1, hta.2.2⟩
  have h2 := relAfterFolds_of_relAfterSectors_of_middle g h hta.1 hta'.1
  rcases relAfterWalls_or_label_swap_of_relAfterFolds g H.isAdmissible H.cutoffProfileProperties H.neighborProperties H.tubeStripProperties H.middleDomainProperties H.tubeCharts_compatible H.gluingMaps_eq_stripGluing H.foldingMaps_involutive H.horizontalDeckFoldRel_properties H.pairGluing_isFolding H.foldGluing_isFolding hb hta' h2 with h1 | ⟨hlo, -⟩
  · exact absurd hTa ((labelMatchesDeckTube_swapLabel_iff g a).1 ((labelMatchesDeckTube_iff_of_relAfterWalls g H.isAdmissible H.cutoffProfileProperties H.neighborProperties h1 hb hta').2 hTa'))
  obtain ⟨D, hD, p, hp, hpa, hly⟩ := exists_horizontal_tube_preimage_of_hasExtendedCoverCoords g hy
  have hl1 : g.scaledLogNorm y.1 < 1 := by rw [hly]; exact hlo D hD p hp hpa
  have hl0 := (H.extendedCoverCoordsProperties.fst_ne_zero_and_neg_one_lt_scaledLogNorm y a hy).2
  have hz := H.extendedCoverCoordsProperties.hasCoverCoords_of_scaledLogNorm_lt_one y a hy hl1
  obtain ⟨⟨z', hz'⟩, hF⟩ := H.extendedCoverCoords_fold g H.isAdmissible y a hz
  obtain ⟨a'', hza, hR⟩ := hF z' hz'
  have hR' : g.RelAfterFolds a'' a' := H.relAfterFolds_isEtale.trans _ _ _ (H.relAfterFolds_isEtale.symm _ _ hR) h2
  obtain ⟨e1, j, k, e2⟩ := eq_add_torusLattice_of_relAfterSectors g H (H.extendedCoverCoordsProperties.of_hasCoverCoords _ _ hza) hy' (Or.inl hR')
  refine ⟨abs_lt.2 ⟨hl0, hl1⟩, e1, -j, -k, ?_⟩
  rw [e2, add_assoc, torusLattice_add]
  simp only [add_neg_cancel]
  have : g.torusLattice 0 0 = 0 := by simp [GluingData.torusLattice]
  rw [this, add_zero]; exact hz'

end MonopoleEquations.ExtendedCoverInjectivity
