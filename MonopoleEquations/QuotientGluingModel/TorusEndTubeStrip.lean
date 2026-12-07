import MonopoleEquations.QuotientGluingModel.NormalizedGluingMaps
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TorusEndBoxes
open MonopoleEquations.BubbleGluing

lemma continuousAt_of_isSmoothLocalDiffeomorphAt {φ : ComplexTwoSpace → ComplexTwoSpace} {u : ComplexTwoSpace} (h : IsSmoothLocalDiffeomorphAt φ u) : ContinuousAt φ u :=
  IsLocalDiffeomorphAt.contMDiffAt h |>.continuousAt

variable {g : GluingData}

lemma mem_tubeStrip_of_scaledLogNorm_lt_one (hM : g.MiddleDomainProperties) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) (hu : g.normalizedTubeChart D p ∈ g.middleDomain)
    (hl : g.scaledLogNorm p.1 < 1) : p ∈ g.tubeStrip D 1 := by
  have h := (hM.mem_middleDomain_iff_mem_tubeStrip D p (by linarith)).1 ⟨hp, hu⟩
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hl, h.2.2.2.2.2⟩

lemma mem_normalizedTubeDomain_and_mem_middleDomain_of_mem_tubeStrip (hM : g.MiddleDomainProperties) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) :
    p ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D p ∈ g.middleDomain :=
  (hM.mem_middleDomain_iff_mem_tubeStrip D p (by linarith [hp.2.2.2.2.1])).2
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, by linarith [hp.2.2.2.2.1], hp.2.2.2.2.2⟩

lemma scaledLogNorm_lt_one_of_mem_tubeStrip {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) : g.scaledLogNorm p.1 < 1 := hp.2.2.2.2.1
lemma neg_one_lt_scaledLogNorm_of_mem_tubeStrip {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) : -1 < g.scaledLogNorm p.1 := hp.2.2.2.1

lemma notMem_tube_of_not_exists_normalizedTubeChart_eq (hS : g.NormalizedTubeChartProperties) {D : TubeFace} {u : ComplexTwoSpace} (h : ¬ ∃ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u) :
    u ∉ tube g.params D := fun h' => h (by rw [← hS.image_normalizedTubeChart D] at h'; exact h')

lemma mem_pieceDomain_of_middle {a : LabeledPiece × ComplexTwoSpace} (h1 : a.1.1 = .middle) (h2 : a.2 ∈ g.middleDomain) : a.2 ∈ g.pieceDomain a.1 := by
  obtain ⟨⟨c, l⟩, u⟩ := a
  simp only at h1; subst h1; exact h2

lemma exists_mem_tubeStrip_of_truncLogRadius_lt_one (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) {u : ComplexTwoSpace} (hu : u ∈ g.middleDomain) {D : TubeFace}
    (h : g.truncLogRadius D 1 u < 1) : ∃ p ∈ g.tubeStrip D 1, g.normalizedTubeChart D p = u := by
  by_cases hin : ∃ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u
  · obtain ⟨p, hp, rfl⟩ := hin
    rw [hS.truncLogRadius_normalizedTubeChart D 1 p hp, min_lt_iff] at h
    rcases h with h | h
    · exact ⟨p, mem_tubeStrip_of_scaledLogNorm_lt_one hM hp hu h, rfl⟩
    · exact absurd h (lt_irrefl _)
  · rw [hS.truncLogRadius_of_not_mem_tube _ _ _ (notMem_tube_of_not_exists_normalizedTubeChart_eq hS hin)] at h; exact absurd h (lt_irrefl _)

lemma middleDomain_subset_setOfLogRadiusGe : g.middleDomain ⊆ g.setOfLogRadiusGe (-50) := fun u hu =>
  ⟨hu.1, fun D p hp he => by linarith [hu.2.1 D p hp he]⟩

lemma neighbor_ne (D : TubeFace) (j : Fin 3) : neighbor D j ≠ D := by
  cases D <;> fin_cases j <;> decide

lemma neighbor_injective (D : TubeFace) (i j : Fin 3) (h : neighbor D i = neighbor D j) : i = j := by
  revert h; cases D <;> fin_cases i <;> fin_cases j <;> decide

lemma truncLogRadius_neighbor_normalizedTubeChart (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) {D : TubeFace} (j : Fin 3) {p : ComplexTwoSpace}
    (hp : p ∈ g.normalizedTubeDomain D)
    (hbig : 100 ≤ g.neighborOffset D j p.2 → 1 ≤ neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)) :
    g.truncLogRadius (neighbor D j) 1 (g.normalizedTubeChart D p) = min (neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)) 1 := by
  by_cases hin : ∃ p' ∈ g.normalizedTubeDomain (neighbor D j), g.normalizedTubeChart (neighbor D j) p' = g.normalizedTubeChart D p
  · obtain ⟨p', hp', he⟩ := hin
    obtain ⟨j', hj', hl, -⟩ := hN.neighbor_of_normalizedTubeChart_eq D (neighbor D j) (neighbor_ne D j).symm p hp p' hp' he.symm
    have := neighbor_injective D j j' hj'
    subst this
    rw [← he, hS.truncLogRadius_normalizedTubeChart _ _ p' hp', hl]
  · rw [hS.truncLogRadius_of_not_mem_tube _ _ _ (notMem_tube_of_not_exists_normalizedTubeChart_eq hS hin)]
    by_cases hl : g.neighborOffset D j p.2 < 100
    · obtain ⟨p', hp', he⟩ := hN.exists_normalizedTubeChart_neighbor_eq D j p hp hl
      exact absurd ⟨p', hp', he⟩ hin
    · rw [min_eq_right (hbig (not_lt.mp hl))]

lemma false_of_normalizedTubeChart_eq_of_not_neighbor (hN : g.TubeNeighborProperties) {D D' : TubeFace} (hne : D ≠ D') (hn : ∀ j, neighbor D j ≠ D') {p p' : ComplexTwoSpace}
    (hp : p ∈ g.normalizedTubeDomain D) (hp' : p' ∈ g.normalizedTubeDomain D') (he : g.normalizedTubeChart D p = g.normalizedTubeChart D' p') : False := by
  obtain ⟨j, hj, -⟩ := hN.neighbor_of_normalizedTubeChart_eq D D' hne p hp p' hp' he
  exact hn j hj.symm

lemma truncLogRadius_eq_one_of_not_neighbor (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) {D D' : TubeFace} (hne : D ≠ D')
    (hn : ∀ j, neighbor D j ≠ D') {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) : g.truncLogRadius D' 1 (g.normalizedTubeChart D p) = 1 := by
  by_cases hin : ∃ p' ∈ g.normalizedTubeDomain D', g.normalizedTubeChart D' p' = g.normalizedTubeChart D p
  · obtain ⟨p', hp', he⟩ := hin
    exact (false_of_normalizedTubeChart_eq_of_not_neighbor hN hne hn hp hp' he.symm).elim
  · exact hS.truncLogRadius_of_not_mem_tube _ _ _ (notMem_tube_of_not_exists_normalizedTubeChart_eq hS hin)

lemma truncLogRadius_self_normalizedTubeChart (hS : g.NormalizedTubeChartProperties) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) :
    g.truncLogRadius D 1 (g.normalizedTubeChart D p) = min (g.scaledLogNorm p.1) 1 := hS.truncLogRadius_normalizedTubeChart _ _ p hp

lemma foldCutoff_of_middle {a : LabeledPiece × ComplexTwoSpace} (h : a.1.1 = .middle) : g.foldCutoff a = min (min (g.truncLogRadius .verticalDeck 1 a.2)
    (g.truncLogRadius .verticalInv 1 a.2)) (min (g.truncLogRadius .horizontalNeg 1 a.2) (g.truncLogRadius .horizontalDeck 1 a.2)) := by
  unfold GluingData.foldCutoff; rw [if_pos h]

def IsFoldGluingFace (D : TubeFace) : Prop := D = .verticalDeck ∨ D = .verticalInv ∨ D = .horizontalNeg ∨ D = .horizontalDeck

lemma truncLogRadius_normalizedTubeChart_of_neighbor_eq (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) {D D' : TubeFace} {j : Fin 3} (hj : neighbor D j = D')
    {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) {X : ℝ} (hX : neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2) = X)
    (hbig : 100 ≤ g.neighborOffset D j p.2 → 1 ≤ X) : g.truncLogRadius D' 1 (g.normalizedTubeChart D p) = min X 1 := by
  subst hj; rw [← hX]; exact truncLogRadius_neighbor_normalizedTubeChart hS hN j hp (by rw [hX]; exact hbig)

lemma neighborLogRadius_bounds_of_mem_tubeStrip {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) (j : Fin 3) {X a b : ℝ}
    (hX : neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2) = X)
    (hk : logCellCoords D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2) = (a, b)) :
    -1 < X ∧ (30 < a ∨ 30 < -a ∨ 30 < b ∨ 30 < -b) := by
  have h := hp.2.2.2.2.2 j
  rw [hX, hk] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rw [Prod.norm_def, lt_max_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h2
  rcases h2 with h2 | h2 <;> rcases lt_abs.1 h2 with h3 | h3 <;> simp [h3]

lemma foldCutoff_eq_scaledLogNorm_of_mem_tubeStrip (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) {D : TubeFace} (hD : IsFoldGluingFace D)
    {a : LabeledPiece × ComplexTwoSpace} (hM1 : a.1.1 = .middle) {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) (ha : g.normalizedTubeChart D p = a.2) :
    g.foldCutoff a = g.scaledLogNorm p.1 := by
  rw [foldCutoff_of_middle hM1, ← ha]
  have hd := (mem_normalizedTubeDomain_and_mem_middleDomain_of_mem_tubeStrip hM hp).1
  have l1 := scaledLogNorm_lt_one_of_mem_tubeStrip hp
  have l0 := neg_one_lt_scaledLogNorm_of_mem_tubeStrip hp
  rcases hD with rfl | rfl | rfl | rfl
  · obtain ⟨k1, k2⟩ := neighborLogRadius_bounds_of_mem_tubeStrip hp 0 (X := 3 * g.neighborOffset .verticalDeck 0 p.2 / 4 + g.scaledLogNorm p.1)
      (a := g.neighborOffset .verticalDeck 0 p.2 / 4 - g.scaledLogNorm p.1) (b := -g.neighborOffset .verticalDeck 0 p.2 / 2 - 2 * g.scaledLogNorm p.1)
      (by simp [neighborLogRadius]) (by simp [logCellCoords])
    have e : 0 ≤ g.neighborOffset .verticalDeck 0 p.2 := by
      by_contra hc; rw [not_le] at hc
      rcases k2 with k | k | k | k <;> linarith
    rw [truncLogRadius_self_normalizedTubeChart hS hd, truncLogRadius_eq_one_of_not_neighbor hS hN (D' := .verticalInv) (by decide) (by decide) hd,
      truncLogRadius_normalizedTubeChart_of_neighbor_eq hS hN (j := 0) (D' := .horizontalNeg) rfl hd (X := 3 * g.neighborOffset .verticalDeck 0 p.2 / 4 + g.scaledLogNorm p.1)
        (by simp [neighborLogRadius]) (fun h => by linarith),
      truncLogRadius_eq_one_of_not_neighbor hS hN (D' := .horizontalDeck) (by decide) (by decide) hd]
    simp only [min_def]; split_ifs <;> linarith
  · rw [truncLogRadius_self_normalizedTubeChart hS hd, truncLogRadius_eq_one_of_not_neighbor hS hN (D' := .verticalDeck) (by decide) (by decide) hd,
      truncLogRadius_eq_one_of_not_neighbor hS hN (D' := .horizontalNeg) (by decide) (by decide) hd,
      truncLogRadius_eq_one_of_not_neighbor hS hN (D' := .horizontalDeck) (by decide) (by decide) hd]
    simp only [min_def]; split_ifs <;> linarith
  · obtain ⟨k1, k2⟩ := neighborLogRadius_bounds_of_mem_tubeStrip hp 1 (X := 3 * g.neighborOffset .horizontalNeg 1 p.2 / 4 + g.scaledLogNorm p.1 / 4)
      (a := -g.neighborOffset .horizontalNeg 1 p.2) (b := -g.neighborOffset .horizontalNeg 1 p.2 - g.scaledLogNorm p.1)
      (by simp [neighborLogRadius]) (by simp [logCellCoords])
    have e : 1 ≤ g.neighborOffset .horizontalNeg 1 p.2 := by
      by_contra hc; rw [not_le] at hc
      rcases k2 with k | k | k | k <;> linarith
    rw [truncLogRadius_self_normalizedTubeChart hS hd, truncLogRadius_normalizedTubeChart_of_neighbor_eq hS hN (j := 1) (D' := .verticalDeck) rfl hd (X := 3 * g.neighborOffset .horizontalNeg 1 p.2 / 4 + g.scaledLogNorm p.1 / 4)
        (by simp [neighborLogRadius]) (fun h => by linarith),
      truncLogRadius_eq_one_of_not_neighbor hS hN (D' := .verticalInv) (by decide) (by decide) hd,
      truncLogRadius_eq_one_of_not_neighbor hS hN (D' := .horizontalDeck) (by decide) (by decide) hd]
    simp only [min_def]; split_ifs <;> linarith
  · rw [truncLogRadius_self_normalizedTubeChart hS hd, truncLogRadius_eq_one_of_not_neighbor hS hN (D' := .verticalDeck) (by decide) (by decide) hd,
      truncLogRadius_eq_one_of_not_neighbor hS hN (D' := .verticalInv) (by decide) (by decide) hd,
      truncLogRadius_eq_one_of_not_neighbor hS hN (D' := .horizontalNeg) (by decide) (by decide) hd]
    simp only [min_def]; split_ifs <;> linarith

end MonopoleEquations.TorusEndBoxes
