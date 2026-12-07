import MonopoleEquations.QuotientGluingModel.GluingClassificationPairGluing
open scoped Manifold ContDiff Topology ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace GluingClassification
variable {g : GluingData}

def ReversesHeightOnStrip (g : GluingData) (D : TubeFace) (W : ComplexTwoSpace → ComplexTwoSpace → Prop) : Prop :=
  ∀ p ∈ g.tubeStrip D 1, ∀ p', W p p' → g.scaledLogNorm p'.1 = -g.scaledLogNorm p.1

lemma reversesHeightOnStrip_of_isStripGluingMap {D : TubeFace} {f : ComplexTwoSpace → ComplexTwoSpace} (hG : g.IsStripGluingMap D D f) : ReversesHeightOnStrip g D (fun p p' => p' = f p) := by
  rintro p hp _ rfl; exact (hG.2 p hp).1

lemma exists_mem_tubeStrip_of_tubeGluing (hM : g.MiddleDomainProperties) {D : TubeFace} {W : ComplexTwoSpace → ComplexTwoSpace → Prop} (hG : ReversesHeightOnStrip g D W) {fl : Bool}
    {a b : LabeledPiece × ComplexTwoSpace} (h : g.TubeGluing D D fl W a b) :
    ∃ p ∈ g.tubeStrip D 1, ∃ p' ∈ g.tubeStrip D 1, g.normalizedTubeChart D p = a.2 ∧ g.normalizedTubeChart D p' = b.2 ∧ W p p' := by
  obtain ⟨-, -, -, haM, hbM, p, hp, p', hp', hpa, hpb, hl, hW⟩ := h
  have hpS : p ∈ g.tubeStrip D 1 := mem_tubeStrip_of_mem_middleDomain hM hp (by rw [hpa]; exact haM) hl
  have hl' : g.scaledLogNorm p'.1 = -g.scaledLogNorm p.1 := hG p hpS p' hW
  have hl1 : g.scaledLogNorm p'.1 < 1 := by rw [hl']; linarith [neg_one_lt_scaledLogNorm_of_mem_tubeStrip hpS]
  exact ⟨p, hpS, p', mem_tubeStrip_of_mem_middleDomain hM hp' (by rw [hpb]; exact hbM) hl1, hpa, hpb, hW⟩

lemma neighborOffset_horizontalDeck_inv_conj {w : ℂ} (hw : w ≠ 0) : g.neighborOffset .horizontalDeck 2 (conj w)⁻¹ = g.neighborOffset .horizontalDeck 2 w := by
  simp [GluingData.neighborOffset, GluingData.scaledLogNorm, logNorm, norm_localCoordAtOne_inv_conj hw]

lemma one_le_of_mem_tubeStrip_verticalInv {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip .verticalInv 1) :
    1 ≤ 3 * g.neighborOffset .verticalInv 0 p.2 / 4 + g.scaledLogNorm p.1 := by
  have l1 := scaledLogNorm_lt_one_of_mem_tubeStrip hp
  have l0 := neg_one_lt_scaledLogNorm_of_mem_tubeStrip hp
  obtain ⟨k1, k2⟩ := neg_one_lt_neighborLogRadius_and_logCellCoords_far hp 0 (X := 3 * g.neighborOffset .verticalInv 0 p.2 / 4 + g.scaledLogNorm p.1)
    (a := g.neighborOffset .verticalInv 0 p.2 / 4 - g.scaledLogNorm p.1) (b := g.neighborOffset .verticalInv 0 p.2) (by simp [neighborLogRadius]) (by simp [logCellCoords])
  rcases k2 with k | k | k | k <;> linarith

lemma horizontalMinLogRadius_eq_of_foldGluing (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) (hP : g.CutoffProfileProperties)
    (hF : g.IsStripGluingMap .verticalDeck .verticalDeck verticalFoldingMap ∧ g.IsStripGluingMap .verticalInv .verticalInv verticalFoldingMap ∧ g.IsStripGluingMap .horizontalNeg .horizontalNeg horizontalNegFoldingMap)
    (h23 : (∀ p p', p.1 ≠ 0 → g.HorizontalDeckFoldRel p p' → g.HorizontalDeckFoldRel p' p ∧ g.scaledLogNorm p'.1 = -g.scaledLogNorm p.1) ∧
      (∀ p ∈ g.tubeStrip .horizontalDeck 1, ∀ p' ∈ g.tubeStrip .horizontalDeck 1, g.HorizontalDeckFoldRel p p' → ‖p.2 - 1‖ < 1 / 4 → p' = horizontalNegFoldingMap p))
    {a b : LabeledPiece × ComplexTwoSpace} (h : g.FoldGluing a b) : g.horizontalMinLogRadius a.2 = g.horizontalMinLogRadius b.2 := by
  unfold GluingData.horizontalMinLogRadius
  rcases h with h | h | h | h
  · obtain ⟨p, hp, p', hp', hpa, hpb, rfl⟩ := exists_mem_tubeStrip_of_tubeGluing hM (reversesHeightOnStrip_of_isStripGluingMap hF.1) h
    have d := (mem_domain_and_middleDomain_of_mem_tubeStrip hM hp).1
    have d' := (mem_domain_and_middleDomain_of_mem_tubeStrip hM hp').1
    rw [← hpa, ← hpb,
      truncLogRadius_normalizedTubeChart_of_neighbor_eq hS hN (j := 1) (D' := .horizontal) rfl d (X := g.neighborOffset .verticalDeck 1 p.2) (by simp [neighborLogRadius]) (fun h => by linarith),
      truncLogRadius_normalizedTubeChart_of_not_neighbor hS hN (D' := .horizontalNegDeck) (by decide) (by decide) d,
      truncLogRadius_normalizedTubeChart_of_neighbor_eq hS hN (j := 1) (D' := .horizontal) rfl d' (X := g.neighborOffset .verticalDeck 1 (verticalFoldingMap p).2) (by simp [neighborLogRadius])
        (fun h => by linarith),
      truncLogRadius_normalizedTubeChart_of_not_neighbor hS hN (D' := .horizontalNegDeck) (by decide) (by decide) d',
      show (verticalFoldingMap p).2 = 1 - conj p.2 from rfl, neighborOffset_verticalDeck_one_sub_conj]
  · obtain ⟨p, hp, p', hp', hpa, hpb, rfl⟩ := exists_mem_tubeStrip_of_tubeGluing hM (reversesHeightOnStrip_of_isStripGluingMap hF.2.1) h
    have d := (mem_domain_and_middleDomain_of_mem_tubeStrip hM hp).1
    have d' := (mem_domain_and_middleDomain_of_mem_tubeStrip hM hp').1
    have o := one_le_of_mem_tubeStrip_verticalInv hp
    have o' := one_le_of_mem_tubeStrip_verticalInv hp'
    rw [← hpa, ← hpb,
      truncLogRadius_normalizedTubeChart_of_neighbor_eq hS hN (j := 0) (D' := .horizontal) rfl d (X := 3 * g.neighborOffset .verticalInv 0 p.2 / 4 + g.scaledLogNorm p.1)
        (by simp [neighborLogRadius]) (fun h => by linarith),
      truncLogRadius_normalizedTubeChart_of_neighbor_eq hS hN (j := 1) (D' := .horizontalNegDeck) rfl d (X := g.neighborOffset .verticalInv 1 p.2) (by simp [neighborLogRadius])
        (fun h => by linarith),
      truncLogRadius_normalizedTubeChart_of_neighbor_eq hS hN (j := 0) (D' := .horizontal) rfl d' (X := 3 * g.neighborOffset .verticalInv 0 (verticalFoldingMap p).2 / 4 + g.scaledLogNorm (verticalFoldingMap p).1)
        (by simp [neighborLogRadius]) (fun h => by linarith),
      truncLogRadius_normalizedTubeChart_of_neighbor_eq hS hN (j := 1) (D' := .horizontalNegDeck) rfl d' (X := g.neighborOffset .verticalInv 1 (verticalFoldingMap p).2) (by simp [neighborLogRadius])
        (fun h => by linarith),
      min_eq_right o, min_eq_right o',
      show (verticalFoldingMap p).2 = 1 - conj p.2 from rfl, neighborOffset_verticalInv_one_sub_conj]
  · obtain ⟨p, hp, p', hp', hpa, hpb, rfl⟩ := exists_mem_tubeStrip_of_tubeGluing hM (reversesHeightOnStrip_of_isStripGluingMap hF.2.2) h
    have d := (mem_domain_and_middleDomain_of_mem_tubeStrip hM hp).1
    have d' := (mem_domain_and_middleDomain_of_mem_tubeStrip hM hp').1
    rw [← hpa, ← hpb,
      truncLogRadius_normalizedTubeChart_of_not_neighbor hS hN (D' := .horizontal) (by decide) (by decide) d,
      truncLogRadius_normalizedTubeChart_of_neighbor_eq hS hN (j := 2) (D' := .horizontalNegDeck) rfl d (X := g.neighborOffset .horizontalNeg 2 p.2) (by simp [neighborLogRadius])
        (fun h => by linarith),
      truncLogRadius_normalizedTubeChart_of_not_neighbor hS hN (D' := .horizontal) (by decide) (by decide) d',
      truncLogRadius_normalizedTubeChart_of_neighbor_eq hS hN (j := 2) (D' := .horizontalNegDeck) rfl d' (X := g.neighborOffset .horizontalNeg 2 (horizontalNegFoldingMap p).2) (by simp [neighborLogRadius])
        (fun h => by linarith),
      show (horizontalNegFoldingMap p).2 = (conj p.2)⁻¹ from rfl, neighborOffset_horizontalNeg_inv_conj hp.2.1]
  · obtain ⟨p, hp, p', hp', hpa, hpb, hW⟩ :=
      exists_mem_tubeStrip_of_tubeGluing hM (fun p hp p' h => (h23.1 p p' hp.1 h).2) h
    have d := (mem_domain_and_middleDomain_of_mem_tubeStrip hM hp).1
    have d' := (mem_domain_and_middleDomain_of_mem_tubeStrip hM hp').1
    rw [← hpa, ← hpb,
      truncLogRadius_normalizedTubeChart_of_neighbor_eq hS hN (j := 2) (D' := .horizontal) rfl d (X := g.neighborOffset .horizontalDeck 2 p.2) (by simp [neighborLogRadius])
        (fun h => by linarith),
      truncLogRadius_normalizedTubeChart_of_not_neighbor hS hN (D' := .horizontalNegDeck) (by decide) (by decide) d,
      truncLogRadius_normalizedTubeChart_of_neighbor_eq hS hN (j := 2) (D' := .horizontal) rfl d' (X := g.neighborOffset .horizontalDeck 2 p'.2) (by simp [neighborLogRadius])
        (fun h => by linarith),
      truncLogRadius_normalizedTubeChart_of_not_neighbor hS hN (D' := .horizontalNegDeck) (by decide) (by decide) d']
    congr 1
    by_cases c1 : ‖p.2 - 1‖ < 1 / 4
    · rw [h23.2 p hp p' hp' hW c1, show (horizontalNegFoldingMap p).2 = (conj p.2)⁻¹ from rfl, neighborOffset_horizontalDeck_inv_conj hp.2.1]
    by_cases c2 : ‖p'.2 - 1‖ < 1 / 4
    · have hW' := (h23.1 p p' hp.1 hW).1
      rw [h23.2 p' hp' p hp hW' c2, show (horizontalNegFoldingMap p').2 = (conj p'.2)⁻¹ from rfl, neighborOffset_horizontalDeck_inv_conj hp'.2.1]
    rw [min_eq_right (one_le_neighborOffset_horizontalDeck hP c1), min_eq_right (one_le_neighborOffset_horizontalDeck hP c2)]

end GluingClassification
end MonopoleEquations.BubbleGluing
