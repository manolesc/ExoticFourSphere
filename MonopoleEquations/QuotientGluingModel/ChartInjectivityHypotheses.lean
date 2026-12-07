import MonopoleEquations.QuotientGluingModel.SymmetricCoverCoords
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.ChartInjectivity
open MonopoleEquations.BubbleGluing FourManifoldQuotient.LogNormEstimates

variable (g : GluingData)

structure ChartInjectivityHypotheses (g : GluingData) : Prop where
  parameter_bounds : g.CutoffProfileProperties
  tube_strip_properties : g.NormalizedTubeChartProperties
  neighbor_properties : g.TubeNeighborProperties
  middle_domain_properties : g.MiddleDomainProperties
  exists_horizontalNeg_of_horizontal_overlap : ∀ p ∈ g.tubeStrip .horizontal 1, ∀ p' ∈ g.normalizedTubeDomain .horizontalDeck, g.normalizedTubeChart .horizontal p = g.normalizedTubeChart .horizontalDeck p' → g.scaledLogNorm p'.1 < 50 →
      ∃ r ∈ g.normalizedTubeDomain .horizontalNeg, g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap p) = g.normalizedTubeChart .horizontalNeg r ∧ r.1 = conj p'.1 ∧
        localCoordAtOne r.2 = -g.expNegDepth ^ 2 / conj (localCoordAtOne p'.2)
  period_mem_of_verticalInvDeck_overlap : ∀ p ∈ g.tubeStrip .verticalInvDeck 1, ∀ p' ∈ g.normalizedTubeDomain .horizontalDeck, g.normalizedTubeChart .verticalInvDeck p = g.normalizedTubeChart .horizontalDeck p' →
      g.horizontalDeckPeriodMap p' ∈ g.normalizedTubeDomain .horizontalDeck ∧ g.normalizedTubeChart .vertical (verticalGluingMap p) = g.normalizedTubeChart .horizontalDeck (g.horizontalDeckPeriodMap p')
  horizontalGluingMap_isStripGluingMap : g.IsStripGluingMap .horizontal .horizontalNegDeck horizontalGluingMap
  verticalGluingMap_isStripGluingMap : g.IsStripGluingMap .verticalInvDeck .vertical verticalGluingMap
  horizontalNegFold_isStripGluingMap : g.IsStripGluingMap .horizontalNeg .horizontalNeg horizontalNegFoldingMap
  exists_deck_fold_partner : ∀ p ∈ g.tubeStrip .horizontalDeck 1, ∃ p' ∈ g.tubeStrip .horizontalDeck 1, g.HorizontalDeckFoldRel p p'
  foldData_identity : IsFoldingInvolution g.pieceDomain (IdentityRel g.pieceDomain) g.PairGluingSymm g.pairGluingCutoff
  foldData_reflection : IsFoldingInvolution g.pieceDomain g.RelAfterWalls g.FoldGluing g.foldCutoff

theorem hasCoverCoords_of_pairGluingSymm (hh : ChartInjectivityHypotheses g) {y : ComplexTwoSpace} {a b : LabeledPiece × ComplexTwoSpace} (h : g.HasCoverCoords y a) (hb : g.PairGluingSymm a b) : g.HasCoverCoords y b := by
  have hN := hh.neighbor_properties
  have hM := hh.middle_domain_properties
  rcases h with ⟨ha, p, hp, j, hpa, hp2, hy1⟩ | ⟨ha, p, hp, j, k, hpa, hn, hp2, hy1⟩
  · rcases hb with (hG | hG) | (hG | hG)
    · exact hasCoverCoords_horizontalGluing_of_horizontalDeck g hh.parameter_bounds hN hM hh.exists_horizontalNeg_of_horizontal_overlap ha hp hpa hp2 hy1 hG
    · exact hasCoverCoords_verticalGluing_of_horizontalDeck g hh.parameter_bounds hM hh.period_mem_of_verticalInvDeck_overlap ha hp hpa hp2 hy1 hG
    · exfalso
      obtain ⟨-, -, -, -, -, q, hq, q', hq', -, hqa, -, -⟩ := hG
      exact false_of_normalizedTubeChart_eq_of_not_neighbor g hN (D := .horizontalDeck) (D' := .horizontalNegDeck) (by decide) (by decide) (mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM hp).1 hq'
        (hpa.trans hqa.symm)
    · exact hasCoverCoords_verticalGluing_symm_of_horizontalDeck g hh.parameter_bounds hN hM hh.verticalGluingMap_isStripGluingMap hh.period_mem_of_verticalInvDeck_overlap hh.foldData_identity ha hp hpa hp2 hy1 hG
  · rcases hb with (hG | hG) | (hG | hG)
    · exfalso
      obtain ⟨-, -, -, -, -, q, hq, q', hq', hqa, -, -, -⟩ := hG
      exact false_of_normalizedTubeChart_eq_of_not_neighbor g hN (D := .horizontalNeg) (D' := .horizontal) (by decide) (by decide) (mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM hp).1 hq
        (hpa.trans hqa.symm)
    · exfalso
      obtain ⟨-, -, -, ham, -, q, hq, q', hq', hqa, -, hlr, -⟩ := hG
      have key := scaledLogNorm_eq_neighborLogRadius_of_chart_eq g hN (D := .horizontalNeg) (D' := .verticalInvDeck) (by decide) 0 (by decide)
        (mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM hp).1 hq (hpa.trans hqa.symm)
      have hkm := hp.2.2.2.2.2 0
      have hqS := mem_tubeStrip_one_of_mem_normalizedTubeDomain g hM hq (by rw [hqa]; exact ham) hlr
      have h1 := scaledLogNorm_bounds_of_mem_tubeStrip g hqS
      have h2 := scaledLogNorm_bounds_of_mem_tubeStrip g hp
      have e1 : neighborLogRadius .horizontalNeg 0 (g.scaledLogNorm p.1) (g.neighborOffset .horizontalNeg 0 p.2) =
          3 * g.neighborOffset .horizontalNeg 0 p.2 / 4 + g.scaledLogNorm p.1 / 4 := by simp [neighborLogRadius]
      have e2 : ‖logCellCoords .horizontalNeg 0 (g.scaledLogNorm p.1) (g.neighborOffset .horizontalNeg 0 p.2)‖ =
          max |g.neighborOffset .horizontalNeg 0 p.2| |g.scaledLogNorm p.1 - g.neighborOffset .horizontalNeg 0 p.2| := by simp [logCellCoords, Real.norm_eq_abs]
      rw [e1] at key
      rw [e2] at hkm
      have a1 : |g.neighborOffset .horizontalNeg 0 p.2| < 2 := abs_lt.2 ⟨by linarith, by linarith⟩
      have a2 : |g.scaledLogNorm p.1 - g.neighborOffset .horizontalNeg 0 p.2| < 3 := abs_lt.2 ⟨by linarith, by linarith⟩
      have := max_lt (a1.trans (by norm_num : (2 : ℝ) < 30)) (a2.trans (by norm_num : (3 : ℝ) < 30))
      linarith [hkm.2]
    · exact hasCoverCoords_horizontalGluing_symm_of_horizontalNeg g hh.parameter_bounds hN hM hh.horizontalGluingMap_isStripGluingMap hh.exists_horizontalNeg_of_horizontal_overlap hh.foldData_identity ha hp hpa hn hp2 hy1 hG
    · exfalso
      obtain ⟨-, -, -, -, -, q, hq, q', hq', -, hqa, -, -⟩ := hG
      exact false_of_normalizedTubeChart_eq_of_not_neighbor g hN (D := .horizontalNeg) (D' := .vertical) (by decide) (by decide) (mem_normalizedTubeDomain_of_mem_tubeStrip_one g hM hp).1 hq'
        (hpa.trans hqa.symm)

theorem eq_add_torusLattice_of_relAfterSectors (hh : ChartInjectivityHypotheses g) {y y' : ComplexTwoSpace} {a a' : LabeledPiece × ComplexTwoSpace} (h : g.HasCoverCoords y a) (h' : g.HasCoverCoords y' a')
    (hR : g.RelAfterSectors a a') : y'.1 = y.1 ∧ ∃ j k : ℤ, y'.2 = y.2 + g.torusLattice j k := by
  have hM := hh.middle_domain_properties
  have hR2 := relAfterFolds_of_relAfterSectors_of_middle g hR (mem_middleDomain_of_hasCoverCoords g hM h).1 (mem_middleDomain_of_hasCoverCoords g hM h').1
  unfold GluingData.RelAfterFolds FoldedRel at hR2
  rcases hR2 with hR1 | ⟨c, d, hac, hcd, hda'⟩
  · rcases (relAfterWalls_iff g).1 hR1 with ⟨_, rfl⟩ | hp1
    · exact eq_add_torusLattice_of_hasCoverCoords g hh.tube_strip_properties hM h h'
    · exact eq_add_torusLattice_of_hasCoverCoords g hh.tube_strip_properties hM (hasCoverCoords_of_pairGluingSymm g hh h hp1) h'
  · exfalso
    obtain ⟨d0, hd0, hAZ⟩ := exists_foldGluing_isOppositeTubeLabel g hM hh.exists_deck_fold_partner hh.horizontalNegFold_isStripGluingMap h
    have hd0d := hh.foldData_reflection.rel_of_fold_of_rel a c d0 d hd0 hcd hac
    have hd0a' := relAfterWalls_trans g hh.foldData_identity hd0d hda'
    rcases (relAfterWalls_iff g).1 hd0a' with ⟨_, rfl⟩ | hp1
    · exact not_isOppositeTubeLabel_of_hasCoverCoords g hh.neighbor_properties hM h' hAZ
    · exact not_isOppositeTubeLabel_of_hasCoverCoords g hh.neighbor_properties hM (hasCoverCoords_of_pairGluingSymm g hh h' (pairGluingSymm_symm g hp1)) hAZ

end MonopoleEquations.ChartInjectivity
