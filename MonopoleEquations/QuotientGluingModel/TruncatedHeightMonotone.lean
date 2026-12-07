import MonopoleEquations.QuotientGluingModel.TubeNeighborEstimates
open Set FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FibrePushMonotone
open MonopoleEquations.BubbleGluing

variable {g : GluingData}

theorem normalizedTubeChart_mem_tube (hS : g.NormalizedTubeChartProperties) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) :
    g.normalizedTubeChart D p ∈ tube g.params D := by
  rw [← hS.image_normalizedTubeChart D]; exact mem_image_of_mem _ hp

theorem neighborOffset_ge_of_normalizedTubeChart_eq (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) {D D' : TubeFace} (hDD : D ≠ D') {p q : ComplexTwoSpace}
    (hp : p ∈ g.normalizedTubeDomain D) (hq : q ∈ g.normalizedTubeDomain D') (he : g.normalizedTubeChart D p = g.normalizedTubeChart D' q) {i : Fin 3}
    (hi : D = neighbor D' i) (i' : Fin 3) (hi' : i' ≠ i) : -500 ≤ g.neighborOffset D' i' q.2 := by
  by_contra h
  push Not at h
  obtain ⟨r, hr, hre⟩ := hN.exists_normalizedTubeChart_neighbor_eq D' i' q hq (by linarith)
  rcases hN.eq_or_eq_or_eq_of_mem_tube D D' (neighbor D' i') (g.normalizedTubeChart D p) (normalizedTubeChart_mem_tube hS hp) (he ▸ normalizedTubeChart_mem_tube hS hq)
      (by rw [he, ← hre]; exact normalizedTubeChart_mem_tube hS hr) with h | h | h
  · exact hDD h
  · exact hi' (neighbor_injective D' i' i (h.symm.trans hi))
  · exact neighbor_ne_self D' i' h.symm

theorem truncatedHeight_eq_of_normalizedTubeChart_eq (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) {D D' : TubeFace} (hDD : D ≠ D') {p q : ComplexTwoSpace}
    (hp : p ∈ g.normalizedTubeDomain D) (hq : q ∈ g.normalizedTubeDomain D') (he : g.normalizedTubeChart D p = g.normalizedTubeChart D' q) {i : Fin 3}
    (hi : D = neighbor D' i) :
    g.truncatedHeight D' q = g.scaledLogNorm q.1 + endSlope D' i * max 0 (-500 - g.neighborOffset D' i q.2) := by
  have hz : ∀ i', i' ≠ i → max 0 (-500 - g.neighborOffset D' i' q.2) = 0 := fun i' h =>
    max_eq_left (by linarith [neighborOffset_ge_of_normalizedTubeChart_eq hS hN hDD hp hq he hi i' h])
  unfold GluingData.truncatedHeight
  rw [Fin.sum_univ_three]
  fin_cases i
  · rw [hz 1 (by decide), hz 2 (by decide)]; simp
  · rw [hz 0 (by decide), hz 2 (by decide)]; simp
  · rw [hz 0 (by decide), hz 1 (by decide)]; simp

theorem truncatedHeight_mono_of_normalizedTubeChart_eq (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) {D D' : TubeFace} (hDD : D ≠ D') {P1 P₂ q1 q2 : ComplexTwoSpace}
    (hP1 : P1 ∈ g.normalizedTubeDomain D) (hP₂ : P₂ ∈ g.normalizedTubeDomain D) (hq1 : q1 ∈ g.normalizedTubeDomain D') (hq2 : q2 ∈ g.normalizedTubeDomain D')
    (he1 : g.normalizedTubeChart D P1 = g.normalizedTubeChart D' q1) (he2 : g.normalizedTubeChart D P₂ = g.normalizedTubeChart D' q2) (h2 : P₂.2 = P1.2)
    (hρ : g.scaledLogNorm P1.1 ≤ g.scaledLogNorm P₂.1) :
    g.truncatedHeight D' q1 - (if D = .horizontalNegDeck ∧ D' = .horizontalNeg then g.scaledLogNorm P₂.1 - g.scaledLogNorm P1.1 else 0) ≤ g.truncatedHeight D' q2 := by
  obtain ⟨j, hj, hr1, -⟩ := hN.neighbor_of_normalizedTubeChart_eq D D' hDD P1 hP1 q1 hq1 he1
  obtain ⟨j2, hj2, hr2, -⟩ := hN.neighbor_of_normalizedTubeChart_eq D D' hDD P₂ hP₂ q2 hq2 he2
  obtain ⟨i, hi, hs1, -⟩ := hN.neighbor_of_normalizedTubeChart_eq D' D (Ne.symm hDD) q1 hq1 P1 hP1 he1.symm
  obtain ⟨i2, hi2, hs2, -⟩ := hN.neighbor_of_normalizedTubeChart_eq D' D (Ne.symm hDD) q2 hq2 P₂ hP₂ he2.symm
  have hjj : j2 = j := neighbor_injective D _ _ (hj2.symm.trans hj)
  have hii : i2 = i := neighbor_injective D' _ _ (hi2.symm.trans hi)
  subst hjj hii
  rw [truncatedHeight_eq_of_normalizedTubeChart_eq hS hN hDD hP1 hq1 he1 hi, truncatedHeight_eq_of_normalizedTubeChart_eq hS hN hDD hP₂ hq2 he2 hi]
  rw [h2] at hr2
  subst hj
  rw [hr1] at hs1 ⊢
  rw [hr2] at hs2 ⊢
  exact neighborLogRadius_add_endSlope_le_of_le D _ _ hi.symm _ _ _ _ _ hρ hs1 hs2

theorem exists_truncatedHeight_lt_of_scaledLogNorm_lt (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D)
    (hlt : g.scaledLogNorm p.1 < g.truncatedHeight D p) (hρ : g.scaledLogNorm p.1 ≤ 1) :
    ∃ D', ∃ q ∈ g.normalizedTubeDomain D', g.normalizedTubeChart D' q = g.normalizedTubeChart D p ∧ g.truncatedHeight D' q < -100 := by
  have : ∃ j, 0 < endSlope D j * max 0 (-500 - g.neighborOffset D j p.2) := by
    by_contra h
    push Not at h
    unfold GluingData.truncatedHeight at hlt
    rw [Fin.sum_univ_three] at hlt
    linarith [h 0, h 1, h 2]
  obtain ⟨j, hj⟩ := this
  have hsl : 0 < endSlope D j := by
    rcases (endSlope_nonneg D j).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at hj; exact absurd hj (lt_irrefl 0)
    · exact h0
  have hm : 0 < max 0 (-500 - g.neighborOffset D j p.2) := pos_of_mul_pos_right hj hsl.le
  have he : g.neighborOffset D j p.2 < -500 := by
    rcases lt_max_iff.mp hm with h | h
    · exact absurd h (lt_irrefl 0)
    · linarith
  obtain ⟨q, hq, hqe⟩ := hN.exists_normalizedTubeChart_neighbor_eq D j p hp (by linarith)
  have hDD : D ≠ neighbor D j := (neighbor_ne_self D j).symm
  obtain ⟨j', hj', hr, -⟩ := hN.neighbor_of_normalizedTubeChart_eq D (neighbor D j) hDD p hp q hq hqe.symm
  have hjj : j' = j := (neighbor_injective D _ _ hj').symm
  subst hjj
  obtain ⟨i, hi, hs, -⟩ := hN.neighbor_of_normalizedTubeChart_eq (neighbor D j') D (Ne.symm hDD) q hq p hp hqe
  refine ⟨neighbor D j', q, hq, hqe, ?_⟩
  rw [truncatedHeight_eq_of_normalizedTubeChart_eq hS hN hDD hp hq hqe.symm hi, hr]
  rw [hr] at hs
  exact neighborLogRadius_add_endSlope_lt_neg_hundred D j' i hi.symm _ _ _ hsl he hρ hs

end MonopoleEquations.FibrePushMonotone
