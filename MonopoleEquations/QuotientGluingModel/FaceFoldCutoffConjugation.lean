import MonopoleEquations.QuotientGluingModel.FaceFoldCutoffOnTubeStrip
open scoped Manifold ContDiff Topology ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace FaceFold
variable {g : GluingData}

lemma localCoordAtOne_conj (w : ℂ) : localCoordAtOne (conj w) = conj (localCoordAtOne w) := by
  simp [localCoordAtOne, map_div₀, map_ofNat]

lemma neighborOffset_horizontalNegDeck_zero_conj (w : ℂ) : g.neighborOffset .horizontalNegDeck 0 (conj w) = g.neighborOffset .horizontal 0 w := by
  simp [GluingData.neighborOffset, GluingData.scaledLogNorm, logNorm]

lemma neighborOffset_horizontalNegDeck_two_conj (w : ℂ) : g.neighborOffset .horizontalNegDeck 2 (conj w) = g.neighborOffset .horizontal 2 w := by
  simp [GluingData.neighborOffset, GluingData.scaledLogNorm, logNorm, localCoordAtOne_conj]

lemma transitionAtInfinity_one_sub_inv {f : ℂ} (hf : f ≠ 0) : transitionAtInfinity (1 - f⁻¹) = -transitionAtZero f := by
  unfold transitionAtInfinity transitionAtZero
  by_cases h2 : f = 2
  · subst h2; norm_num
  · have h2' : (2 : ℂ) - f ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
    have e : 2 * (1 - f⁻¹) - 1 = (f - 2) / f := by field_simp; ring
    rw [e, div_div_eq_mul_div]
    have h3 : f - 2 ≠ 0 := sub_ne_zero.mpr h2
    field_simp
    ring

lemma neighborOffset_vertical_one_one_sub_inv {f : ℂ} (hf : f ≠ 0) : g.neighborOffset .vertical 1 (1 - f⁻¹) = g.neighborOffset .verticalInvDeck 0 f := by
  simp only [GluingData.neighborOffset]
  simp [transitionAtInfinity_one_sub_inv hf, GluingData.scaledLogNorm, logNorm]

lemma foldCutoff_eq_of_horizontalGluing (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) (hW : g.IsStripGluingMap .horizontal .horizontalNegDeck horizontalGluingMap)
    {a b : LabeledPiece × ComplexTwoSpace} (h : g.TubeGluing .horizontal .horizontalNegDeck true (fun p p' => p' = horizontalGluingMap p) a b) : g.foldCutoff a = g.foldCutoff b := by
  obtain ⟨ha1, hb1, -, haM, hbM, p, hp, p', hp', e1, e2, hl, rfl⟩ := h
  have hs := mem_tubeStrip_one_of_mem_middleDomain hM hp (by rw [e1]; exact haM) hl
  have hq := hW.1.mapsTo hs
  have hlg := (hW.2 p hs).1
  have hd' := (mem_middleDomain_of_mem_tubeStrip hM hq).1
  have l1 := scaledLogNorm_lt_one_of_mem_tubeStrip hs
  have l0 := neg_one_lt_scaledLogNorm_of_mem_tubeStrip hs
  obtain ⟨k1, k2⟩ := neg_one_lt_neighborLogRadius_and_logCellCoords_gt hs 1 (X := 3 * g.neighborOffset .horizontal 1 p.2 / 4 + g.scaledLogNorm p.1 / 4)
    (a := -g.neighborOffset .horizontal 1 p.2) (b := g.scaledLogNorm p.1 - g.neighborOffset .horizontal 1 p.2) (by simp [neighborLogRadius]) (by simp [logCellCoords])
  have e : 5 / 3 ≤ g.neighborOffset .horizontal 1 p.2 := by
    by_contra hc; rw [not_le] at hc
    rcases k2 with k | k | k | k <;> linarith
  rw [foldCutoff_of_middle ha1, foldCutoff_of_middle hb1, ← e1, ← e2]
  rw [truncLogRadius_of_neighbor_eq hS hN (j := 0) (D' := .verticalDeck) rfl hp (X := g.neighborOffset .horizontal 0 p.2) (by simp [neighborLogRadius])
      (fun h => by linarith),
    truncLogRadius_of_neighbor_eq hS hN (j := 1) (D' := .verticalInv) rfl hp (X := 3 * g.neighborOffset .horizontal 1 p.2 / 4 + g.scaledLogNorm p.1 / 4)
      (by simp [neighborLogRadius]) (fun h => by linarith),
    truncLogRadius_eq_one_of_ne_neighbor hS hN (D' := .horizontalNeg) (by decide) (by decide) hp,
    truncLogRadius_of_neighbor_eq hS hN (j := 2) (D' := .horizontalDeck) rfl hp (X := g.neighborOffset .horizontal 2 p.2 + g.scaledLogNorm p.1)
      (by simp [neighborLogRadius]) (fun h => by linarith),
    truncLogRadius_eq_one_of_ne_neighbor hS hN (D' := .verticalDeck) (by decide) (by decide) hd',
    truncLogRadius_of_neighbor_eq hS hN (j := 0) (D' := .verticalInv) rfl hd' (X := g.neighborOffset .horizontalNegDeck 0 (horizontalGluingMap p).2) (by simp [neighborLogRadius])
      (fun h => by linarith),
    truncLogRadius_of_neighbor_eq hS hN (j := 2) (D' := .horizontalNeg) rfl hd' (X := g.neighborOffset .horizontalNegDeck 2 (horizontalGluingMap p).2 - g.scaledLogNorm (horizontalGluingMap p).1)
      (by simp [neighborLogRadius]) (fun h => by linarith [scaledLogNorm_lt_one_of_mem_tubeStrip hq]),
    truncLogRadius_eq_one_of_ne_neighbor hS hN (D' := .horizontalDeck) (by decide) (by decide) hd']
  rw [show (horizontalGluingMap p).2 = conj p.2 from rfl, neighborOffset_horizontalNegDeck_zero_conj, neighborOffset_horizontalNegDeck_two_conj, hlg, sub_neg_eq_add]
  rw [min_eq_right (show (1:ℝ) ≤ 3 * g.neighborOffset .horizontal 1 p.2 / 4 + g.scaledLogNorm p.1 / 4 by linarith)]
  ac_rfl

lemma foldCutoff_eq_of_verticalGluing (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) (hW : g.IsStripGluingMap .verticalInvDeck .vertical verticalGluingMap)
    {a b : LabeledPiece × ComplexTwoSpace} (h : g.TubeGluing .verticalInvDeck .vertical false (fun p p' => p' = verticalGluingMap p) a b) : g.foldCutoff a = g.foldCutoff b := by
  obtain ⟨ha1, hb1, -, haM, hbM, p, hp, p', hp', e1, e2, hl, rfl⟩ := h
  have hs := mem_tubeStrip_one_of_mem_middleDomain hM hp (by rw [e1]; exact haM) hl
  have hq := hW.1.mapsTo hs
  have hd' := (mem_middleDomain_of_mem_tubeStrip hM hq).1
  have l1 := scaledLogNorm_lt_one_of_mem_tubeStrip hs
  have l0 := neg_one_lt_scaledLogNorm_of_mem_tubeStrip hs
  have m1 := scaledLogNorm_lt_one_of_mem_tubeStrip hq
  have m0 := neg_one_lt_scaledLogNorm_of_mem_tubeStrip hq
  obtain ⟨k1, k2⟩ := neg_one_lt_neighborLogRadius_and_logCellCoords_gt hs 2 (X := g.scaledLogNorm p.1 / 2 + 3 * g.neighborOffset .verticalInvDeck 2 p.2 / 8)
    (a := g.scaledLogNorm p.1 + g.neighborOffset .verticalInvDeck 2 p.2 / 4) (b := 2 * g.scaledLogNorm p.1 - g.neighborOffset .verticalInvDeck 2 p.2 / 2)
    (by simp [neighborLogRadius]) (by simp [logCellCoords])
  have e2' : 4 ≤ g.neighborOffset .verticalInvDeck 2 p.2 := by
    by_contra hc; rw [not_le] at hc
    rcases k2 with k | k | k | k <;> linarith
  obtain ⟨k3, k4⟩ := neg_one_lt_neighborLogRadius_and_logCellCoords_gt hs 1 (X := 3 * g.neighborOffset .verticalInvDeck 1 p.2 / 4 + g.scaledLogNorm p.1)
    (a := g.neighborOffset .verticalInvDeck 1 p.2 / 4 - g.scaledLogNorm p.1) (b := g.neighborOffset .verticalInvDeck 1 p.2)
    (by simp [neighborLogRadius]) (by simp [logCellCoords])
  have e1' : 8 / 3 ≤ g.neighborOffset .verticalInvDeck 1 p.2 := by
    by_contra hc; rw [not_le] at hc
    rcases k4 with k | k | k | k <;> linarith
  obtain ⟨k5, k6⟩ := neg_one_lt_neighborLogRadius_and_logCellCoords_gt hq 2 (X := g.scaledLogNorm (verticalGluingMap p).1 / 2 + 3 * g.neighborOffset .vertical 2 (verticalGluingMap p).2 / 8)
    (a := g.scaledLogNorm (verticalGluingMap p).1 + g.neighborOffset .vertical 2 (verticalGluingMap p).2 / 4) (b := g.neighborOffset .vertical 2 (verticalGluingMap p).2)
    (by simp [neighborLogRadius]) (by simp [logCellCoords])
  have e3 : 4 ≤ g.neighborOffset .vertical 2 (verticalGluingMap p).2 := by
    by_contra hc; rw [not_le] at hc
    rcases k6 with k | k | k | k <;> linarith
  rw [foldCutoff_of_middle ha1, foldCutoff_of_middle hb1, ← e1, ← e2]
  rw [truncLogRadius_eq_one_of_ne_neighbor hS hN (D' := .verticalDeck) (by decide) (by decide) hp,
    truncLogRadius_of_neighbor_eq hS hN (j := 2) (D' := .verticalInv) rfl hp (X := g.scaledLogNorm p.1 / 2 + 3 * g.neighborOffset .verticalInvDeck 2 p.2 / 8)
      (by simp [neighborLogRadius]) (fun h => by linarith),
    truncLogRadius_of_neighbor_eq hS hN (j := 1) (D' := .horizontalNeg) rfl hp (X := 3 * g.neighborOffset .verticalInvDeck 1 p.2 / 4 + g.scaledLogNorm p.1)
      (by simp [neighborLogRadius]) (fun h => by linarith),
    truncLogRadius_of_neighbor_eq hS hN (j := 0) (D' := .horizontalDeck) rfl hp (X := g.neighborOffset .verticalInvDeck 0 p.2) (by simp [neighborLogRadius])
      (fun h => by linarith),
    truncLogRadius_of_neighbor_eq hS hN (j := 2) (D' := .verticalDeck) rfl hd'
      (X := g.scaledLogNorm (verticalGluingMap p).1 / 2 + 3 * g.neighborOffset .vertical 2 (verticalGluingMap p).2 / 8) (by simp [neighborLogRadius])
      (fun h => by linarith),
    truncLogRadius_eq_one_of_ne_neighbor hS hN (D' := .verticalInv) (by decide) (by decide) hd',
    truncLogRadius_eq_one_of_ne_neighbor hS hN (D' := .horizontalNeg) (by decide) (by decide) hd',
    truncLogRadius_of_neighbor_eq hS hN (j := 1) (D' := .horizontalDeck) rfl hd' (X := g.neighborOffset .vertical 1 (verticalGluingMap p).2) (by simp [neighborLogRadius])
      (fun h => by linarith)]
  rw [min_eq_right (show (1:ℝ) ≤ g.scaledLogNorm p.1 / 2 + 3 * g.neighborOffset .verticalInvDeck 2 p.2 / 8 by linarith),
    min_eq_right (show (1:ℝ) ≤ 3 * g.neighborOffset .verticalInvDeck 1 p.2 / 4 + g.scaledLogNorm p.1 by linarith),
    min_eq_right (show (1:ℝ) ≤ g.scaledLogNorm (verticalGluingMap p).1 / 2 + 3 * g.neighborOffset .vertical 2 (verticalGluingMap p).2 / 8 by linarith)]
  rw [show (verticalGluingMap p).2 = 1 - p.2⁻¹ from rfl, neighborOffset_vertical_one_one_sub_inv hs.2.1]

end FaceFold
end MonopoleEquations.BubbleGluing
