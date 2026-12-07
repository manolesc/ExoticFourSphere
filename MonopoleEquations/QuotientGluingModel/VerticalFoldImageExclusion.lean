import MonopoleEquations.QuotientGluingModel.SameModLatticeOfGluing
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.ExtendedCoverInjectivity
open MonopoleEquations.BubbleGluing FourManifoldQuotient.LogNormEstimates

variable (g : GluingData)

theorem sameModLattice_of_pairGluingSymm (hO : g.IsAdmissible) (hA : g.CutoffProfileProperties) (hN : g.FromNormalizedProperties) (hB : g.TubeNeighborProperties) (hS : g.NormalizedTubeChartProperties)
    (hM : g.MiddleDomainProperties) (hJ : TubeChartsCompatibleAtCrossings) {y y' : ComplexTwoSpace} {a a' : LabeledPiece × ComplexTwoSpace} (hy : g.HasExtendedCoverCoords y a) (hy' : g.HasExtendedCoverCoords y' a')
    (h : g.PairGluingSymm a a') : SameModLattice g y y' := by
  rcases h with (h | h) | (h | h)
  · exact sameModLattice_of_horizontalGluing g hO hA hN hB hy hy' h
  · exact sameModLattice_of_verticalGluing g hO hA hB hS hM hJ hy hy' h
  · exact sameModLattice_symm g (sameModLattice_of_horizontalGluing g hO hA hN hB hy' hy h)
  · exact sameModLattice_symm g (sameModLattice_of_verticalGluing g hO hA hB hS hM hJ hy' hy h)

theorem labelMatchesDeckTube_iff_of_pairGluing (hO : g.IsAdmissible) (hA : g.CutoffProfileProperties) (hB : g.TubeNeighborProperties) {c d : LabeledPiece × ComplexTwoSpace} (h : g.PairGluing c d)
    (hc : IsMiddleHorizontalTubePoint g c) (hd : IsMiddleHorizontalTubePoint g d) : (LabelMatchesDeckTube g c ↔ LabelMatchesDeckTube g d) := by
  rcases h with h | h
  · obtain ⟨-, -, hl, -, -, p, hp, p', hp', hpc, hpd, -, rfl⟩ := h
    have h1 : InTubeImage g .horizontalDeck c.2 := hc.2.2.resolve_right
      (fun h' => false_of_inTubeImage_of_not_neighbor g hB (D := .horizontal) (D' := .horizontalNeg) (by decide) (by decide) ⟨p, hp, hpc⟩ h')
    have h2 : ¬ InTubeImage g .horizontalDeck d.2 := fun h' =>
      false_of_inTubeImage_of_not_neighbor g hB (D := .horizontalNegDeck) (D' := .horizontalDeck) (by decide) (by decide) ⟨_, hp', hpd⟩ h'
    unfold LabelMatchesDeckTube; rw [hl]
    cases c.1.2 <;> simp [h1, h2]
  · obtain ⟨-, -, hl, -, -, p, hp, p', hp', hpc, hpd, -, rfl⟩ := h
    have h2 : InTubeImage g .horizontalDeck d.2 := hd.2.2.resolve_right
      (fun h' => false_of_inTubeImage_of_not_neighbor g hB (D := .vertical) (D' := .horizontalNeg) (by decide) (by decide) ⟨_, hp', hpd⟩ h')
    have h1 : InTubeImage g .horizontalDeck c.2 := by
      refine hc.2.2.resolve_right (fun h' => ?_)
      obtain ⟨r, hr, hrc⟩ := h'
      obtain ⟨s, hs, hsd⟩ := h2
      exact false_of_verticalGluingMap_corner_mem_deckTube g hO hA hp hp' hr (hpc.trans hrc.symm) hs (hpd.trans hsd.symm)
    unfold LabelMatchesDeckTube; rw [hl]
    cases c.1.2 <;> simp [h1, h2]

theorem labelMatchesDeckTube_iff_of_relAfterWalls (hO : g.IsAdmissible) (hA : g.CutoffProfileProperties) (hB : g.TubeNeighborProperties) {c d : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterWalls c d)
    (hc : IsMiddleHorizontalTubePoint g c) (hd : IsMiddleHorizontalTubePoint g d) : (LabelMatchesDeckTube g c ↔ LabelMatchesDeckTube g d) := by
  rcases (relAfterWalls_iff g).1 h with ⟨-, rfl⟩ | h
  · exact Iff.rfl
  rcases h with h | h
  · exact labelMatchesDeckTube_iff_of_pairGluing g hO hA hB h hc hd
  · exact (labelMatchesDeckTube_iff_of_pairGluing g hO hA hB h hd hc).symm

theorem exists_preimage_of_truncLogRadius_lt_one (hS : g.NormalizedTubeChartProperties) {D : TubeFace} {u : ComplexTwoSpace} (h : g.truncLogRadius D 1 u < 1) :
    ∃ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u ∧ g.scaledLogNorm p.1 < 1 := by
  by_cases hu : u ∈ tube g.params D
  · rw [← hS.image_normalizedTubeChart D] at hu
    obtain ⟨p, hp, rfl⟩ := hu
    rw [hS.truncLogRadius_normalizedTubeChart D 1 p hp] at h
    refine ⟨p, hp, rfl, ?_⟩
    rcases min_lt_iff.1 h with h | h
    · exact h
    · exact absurd h (lt_irrefl _)
  · rw [hS.truncLogRadius_of_not_mem_tube D 1 u hu] at h
    exact absurd h (lt_irrefl _)

theorem mem_tube_of_normalizedTubeChart_eq (hS : g.NormalizedTubeChartProperties) {D : TubeFace} {p u : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D)
    (h : g.normalizedTubeChart D p = u) : u ∈ tube g.params D := by
  rw [← hS.image_normalizedTubeChart D]; exact ⟨p, hp, h⟩

def IsVerticalFoldImageOfCorner (d : LabeledPiece × ComplexTwoSpace) : Prop := ∃ p ∈ g.tubeStrip .verticalDeck 1, ∃ r ∈ g.normalizedTubeDomain .horizontalNeg,
  g.normalizedTubeChart .horizontalNeg r = g.normalizedTubeChart .verticalDeck p ∧ d.2 = g.normalizedTubeChart .verticalDeck (verticalFoldingMap p)

theorem false_of_verticalFoldImage_relAfterWalls (hO : g.IsAdmissible) (hA : g.CutoffProfileProperties) (hB : g.TubeNeighborProperties) (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties)
    (hJ : TubeChartsCompatibleAtCrossings) (hMW : GluingMapsAreStripGluingMaps) (hMF : FoldingMapsAreInvolutions) {d c' : LabeledPiece × ComplexTwoSpace} (hd : IsVerticalFoldImageOfCorner g d) (h : g.RelAfterWalls d c')
    (hc' : IsMiddleHorizontalTubePoint g c') : False := by
  obtain ⟨p, hpS, r, hr, hrp, hd2⟩ := hd
  have hfS : verticalFoldingMap p ∈ g.tubeStrip .verticalDeck 1 := (hMF g hO).1.1.mapsTo hpS
  have hlrf : g.scaledLogNorm (verticalFoldingMap p).1 = -g.scaledLogNorm p.1 := ((hMF g hO).1.2 p hpS).1
  have hfD := (mem_normalizedTubeDomain_of_mem_tubeStrip g hM hfS).1
  rcases (relAfterWalls_iff g).1 h with ⟨-, rfl⟩ | hφ
  · rcases hc'.2.2 with h' | ⟨r', hr', hr'c⟩
    · exact false_of_inTubeImage_of_not_neighbor g hB (D := .verticalDeck) (D' := .horizontalDeck) (by decide) (by decide) ⟨_, hfD, hd2.symm⟩ h'
    · exact false_of_verticalFoldingMap_corner_mem_negTube g hO hA (mem_normalizedTubeDomain_of_mem_tubeStrip g hM hpS).1 hfD hr hrp hr' (hr'c.trans hd2)
  rcases hφ with (h | h) | (h | h)
  · obtain ⟨-, -, -, hdm, -, p14, hp14, p', hp', hpd, hpc, hlr, rfl⟩ := h
    have hp14S : p14 ∈ g.tubeStrip .horizontal 1 := mem_tubeStrip_of_scaledLogNorm_lt_one g hM hp14 (hpd ▸ hdm) hlr
    have hl50 : g.scaledLogNorm (verticalFoldingMap p).1 < 50 := by linarith [(scaledLogNorm_mem_Ioo_of_mem_tubeStrip g hpS).1]
    obtain ⟨r35, hr35, hW, -⟩ := (hJ g hO).1 p14 hp14S (verticalFoldingMap p) hfD (hpd.trans hd2) hl50
    rcases hc'.2.2 with h' | ⟨r', hr', hr'c⟩
    · exact false_of_inTubeImage_of_not_neighbor g hB (D := .horizontalNegDeck) (D' := .horizontalDeck) (by decide) (by decide) ⟨_, hp', hpc⟩ h'
    · have := hB.eq_or_eq_or_eq_of_mem_tube .horizontalNegDeck .verticalInv .horizontalNeg c'.2 (mem_tube_of_normalizedTubeChart_eq g hS hp' hpc)
        (mem_tube_of_normalizedTubeChart_eq g hS hr35 (hW.symm.trans hpc)) (mem_tube_of_normalizedTubeChart_eq g hS hr' hr'c)
      simp at this
  · obtain ⟨-, -, -, -, -, p45, hp45, p', hp', hpd, -, -, -⟩ := h
    exact normalizedTubeChart_ne_of_not_neighbor g hB (D := .verticalDeck) (D' := .verticalInvDeck) (by decide) (by decide) hfD hp45
      (hd2.symm.trans hpd.symm)
  · obtain ⟨-, -, -, -, -, p14, hp14, p', hp', -, hpd, -, rfl⟩ := h
    exact normalizedTubeChart_ne_of_not_neighbor g hB (D := .verticalDeck) (D' := .horizontalNegDeck) (by decide) (by decide) hfD hp'
      (hd2.symm.trans hpd.symm)
  · obtain ⟨-, -, -, hcm, -, p45, hp45, p', hp', hpc, hpd, hlr, rfl⟩ := h
    have hp45S : p45 ∈ g.tubeStrip .verticalInvDeck 1 := mem_tubeStrip_of_scaledLogNorm_lt_one g hM hp45 (hpc ▸ hcm) hlr
    have hs15 : verticalGluingMap p45 ∈ g.tubeStrip .vertical 1 := (hMW g hO).2.1.mapsTo hp45S
    exact false_of_tubeStrip_verticalDeck_eq_vertical g hB hM hfS hs15 (hd2.symm.trans hpd.symm)

end MonopoleEquations.ExtendedCoverInjectivity
