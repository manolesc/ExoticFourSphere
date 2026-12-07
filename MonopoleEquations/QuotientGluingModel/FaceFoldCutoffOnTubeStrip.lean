import MonopoleEquations.QuotientGluingModel.FaceFoldTubeStrips
open scoped Manifold ContDiff Topology ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace FaceFold
variable {g : GluingData}

lemma truncLogRadius_of_neighbor_eq (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) {D D' : TubeFace} {j : Fin 3} (hj : neighbor D j = D')
    {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) {X : ℝ} (hX : neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2) = X)
    (hbig : 100 ≤ g.neighborOffset D j p.2 → 1 ≤ X) : g.truncLogRadius D' 1 (g.normalizedTubeChart D p) = min X 1 := by
  subst hj; rw [← hX]; exact truncLogRadius_neighbor_normalizedTubeChart hS hN j hp (by rw [hX]; exact hbig)

lemma neg_one_lt_neighborLogRadius_and_logCellCoords_gt {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) (j : Fin 3) {X a b : ℝ}
    (hX : neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2) = X)
    (hk : logCellCoords D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2) = (a, b)) :
    -1 < X ∧ (30 < a ∨ 30 < -a ∨ 30 < b ∨ 30 < -b) := by
  have h := hp.2.2.2.2.2 j
  rw [hX, hk] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rw [Prod.norm_def, lt_max_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h2
  rcases h2 with h2 | h2 <;> rcases lt_abs.1 h2 with h3 | h3 <;> simp [h3]

lemma foldCutoff_eq_scaledLogNorm_of_mem_tubeStrip (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) {D : TubeFace} (hD : IsSecondFoldFace D)
    {a : LabeledPiece × ComplexTwoSpace} (hM1 : a.1.1 = .middle) {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) (ha : g.normalizedTubeChart D p = a.2) :
    g.foldCutoff a = g.scaledLogNorm p.1 := by
  rw [foldCutoff_of_middle hM1, ← ha]
  have hd := (mem_middleDomain_of_mem_tubeStrip hM hp).1
  have l1 := scaledLogNorm_lt_one_of_mem_tubeStrip hp
  have l0 := neg_one_lt_scaledLogNorm_of_mem_tubeStrip hp
  rcases hD with rfl | rfl | rfl | rfl
  · obtain ⟨k1, k2⟩ := neg_one_lt_neighborLogRadius_and_logCellCoords_gt hp 0 (X := 3 * g.neighborOffset .verticalDeck 0 p.2 / 4 + g.scaledLogNorm p.1)
      (a := g.neighborOffset .verticalDeck 0 p.2 / 4 - g.scaledLogNorm p.1) (b := -g.neighborOffset .verticalDeck 0 p.2 / 2 - 2 * g.scaledLogNorm p.1)
      (by simp [neighborLogRadius]) (by simp [logCellCoords])
    have e : 0 ≤ g.neighborOffset .verticalDeck 0 p.2 := by
      by_contra hc; rw [not_le] at hc
      rcases k2 with k | k | k | k <;> linarith
    rw [truncLogRadius_self_normalizedTubeChart hS hd, truncLogRadius_eq_one_of_ne_neighbor hS hN (D' := .verticalInv) (by decide) (by decide) hd,
      truncLogRadius_of_neighbor_eq hS hN (j := 0) (D' := .horizontalNeg) rfl hd (X := 3 * g.neighborOffset .verticalDeck 0 p.2 / 4 + g.scaledLogNorm p.1)
        (by simp [neighborLogRadius]) (fun h => by linarith),
      truncLogRadius_eq_one_of_ne_neighbor hS hN (D' := .horizontalDeck) (by decide) (by decide) hd]
    simp only [min_def]; split_ifs <;> linarith
  · rw [truncLogRadius_self_normalizedTubeChart hS hd, truncLogRadius_eq_one_of_ne_neighbor hS hN (D' := .verticalDeck) (by decide) (by decide) hd,
      truncLogRadius_eq_one_of_ne_neighbor hS hN (D' := .horizontalNeg) (by decide) (by decide) hd,
      truncLogRadius_eq_one_of_ne_neighbor hS hN (D' := .horizontalDeck) (by decide) (by decide) hd]
    simp only [min_def]; split_ifs <;> linarith
  · obtain ⟨k1, k2⟩ := neg_one_lt_neighborLogRadius_and_logCellCoords_gt hp 1 (X := 3 * g.neighborOffset .horizontalNeg 1 p.2 / 4 + g.scaledLogNorm p.1 / 4)
      (a := -g.neighborOffset .horizontalNeg 1 p.2) (b := -g.neighborOffset .horizontalNeg 1 p.2 - g.scaledLogNorm p.1)
      (by simp [neighborLogRadius]) (by simp [logCellCoords])
    have e : 1 ≤ g.neighborOffset .horizontalNeg 1 p.2 := by
      by_contra hc; rw [not_le] at hc
      rcases k2 with k | k | k | k <;> linarith
    rw [truncLogRadius_self_normalizedTubeChart hS hd, truncLogRadius_of_neighbor_eq hS hN (j := 1) (D' := .verticalDeck) rfl hd (X := 3 * g.neighborOffset .horizontalNeg 1 p.2 / 4 + g.scaledLogNorm p.1 / 4)
        (by simp [neighborLogRadius]) (fun h => by linarith),
      truncLogRadius_eq_one_of_ne_neighbor hS hN (D' := .verticalInv) (by decide) (by decide) hd,
      truncLogRadius_eq_one_of_ne_neighbor hS hN (D' := .horizontalDeck) (by decide) (by decide) hd]
    simp only [min_def]; split_ifs <;> linarith
  · rw [truncLogRadius_self_normalizedTubeChart hS hd, truncLogRadius_eq_one_of_ne_neighbor hS hN (D' := .verticalDeck) (by decide) (by decide) hd,
      truncLogRadius_eq_one_of_ne_neighbor hS hN (D' := .verticalInv) (by decide) (by decide) hd,
      truncLogRadius_eq_one_of_ne_neighbor hS hN (D' := .horizontalNeg) (by decide) (by decide) hd]
    simp only [min_def]; split_ifs <;> linarith

end FaceFold
end MonopoleEquations.BubbleGluing
