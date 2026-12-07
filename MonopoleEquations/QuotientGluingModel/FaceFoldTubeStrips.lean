import MonopoleEquations.QuotientGluingModel.NormalizedGluingMaps
open scoped Manifold ContDiff Topology ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace FaceFold

lemma continuousAt_of_isSmoothLocalDiffeomorphAt {φ : ComplexTwoSpace → ComplexTwoSpace} {u : ComplexTwoSpace} (h : IsSmoothLocalDiffeomorphAt φ u) : ContinuousAt φ u :=
  IsLocalDiffeomorphAt.contMDiffAt h |>.continuousAt

lemma isSmoothLocalDiffeomorphAt_comp {f g : ComplexTwoSpace → ComplexTwoSpace} {u : ComplexTwoSpace} (hf : IsSmoothLocalDiffeomorphAt f u) (hg : IsSmoothLocalDiffeomorphAt g (f u)) :
    IsSmoothLocalDiffeomorphAt (g ∘ f) u :=
  (hf : IsLocalDiffeomorphAt modelComplexTwoSpace modelComplexTwoSpace ∞ f u).comp (hg := hg)

lemma exists_local_inverse {f : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (hf : IsSmoothLocalDiffeomorphAt f p) : ∃ ψ : ComplexTwoSpace → ComplexTwoSpace, IsSmoothLocalDiffeomorphAt ψ (f p) ∧
    ψ (f p) = p ∧ ContinuousAt ψ (f p) ∧ ∀ᶠ v in 𝓝 (f p), f (ψ v) = v := by
  have hf' : IsLocalDiffeomorphAt modelComplexTwoSpace modelComplexTwoSpace ∞ f p := hf
  refine ⟨hf'.localInverse, hf'.localInverse_isLocalDiffeomorphAt,
    hf'.localInverse_left_inv hf'.localInverse_mem_target,
    hf'.localInverse_contMDiffAt.continuousAt, ?_⟩
  filter_upwards [hf'.localInverse_eventuallyEq_right] with v hv using hv

variable {g : GluingData}

lemma mem_tubeStrip_one_of_mem_middleDomain (hM : g.MiddleDomainProperties) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) (hu : g.normalizedTubeChart D p ∈ g.middleDomain)
    (hl : g.scaledLogNorm p.1 < 1) : p ∈ g.tubeStrip D 1 := by
  have h := (hM.mem_middleDomain_iff_mem_tubeStrip D p (by linarith)).1 ⟨hp, hu⟩
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hl, h.2.2.2.2.2⟩

lemma mem_middleDomain_of_mem_tubeStrip (hM : g.MiddleDomainProperties) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) :
    p ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D p ∈ g.middleDomain :=
  (hM.mem_middleDomain_iff_mem_tubeStrip D p (by linarith [hp.2.2.2.2.1])).2
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, by linarith [hp.2.2.2.2.1], hp.2.2.2.2.2⟩

lemma scaledLogNorm_lt_one_of_mem_tubeStrip {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) : g.scaledLogNorm p.1 < 1 := hp.2.2.2.2.1
lemma neg_one_lt_scaledLogNorm_of_mem_tubeStrip {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) : -1 < g.scaledLogNorm p.1 := hp.2.2.2.1

lemma not_mem_tube_of_not_mem_image (hS : g.NormalizedTubeChartProperties) {D : TubeFace} {u : ComplexTwoSpace} (h : ¬ ∃ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u) :
    u ∉ tube g.params D := fun h' => h (by rw [← hS.image_normalizedTubeChart D] at h'; exact h')

lemma mem_pieceDomain_of_mem_middleDomain {a : LabeledPiece × ComplexTwoSpace} (h1 : a.1.1 = .middle) (h2 : a.2 ∈ g.middleDomain) : a.2 ∈ g.pieceDomain a.1 := by
  obtain ⟨⟨c, l⟩, u⟩ := a
  simp only at h1; subst h1; exact h2

lemma mem_middleDomain_of_mem_pieceDomain {a : LabeledPiece × ComplexTwoSpace} (h1 : a.1.1 = .middle) (h2 : a.2 ∈ g.pieceDomain a.1) : a.2 ∈ g.middleDomain := by
  obtain ⟨⟨c, l⟩, u⟩ := a
  simp only at h1; subst h1; exact h2

lemma neg_one_lt_truncLogRadius (hS : g.NormalizedTubeChartProperties) {u : ComplexTwoSpace} (hu : u ∈ g.middleDomain) (D : TubeFace) : -1 < g.truncLogRadius D 1 u := by
  by_cases hin : ∃ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u
  · obtain ⟨p, hp, rfl⟩ := hin
    rw [hS.truncLogRadius_normalizedTubeChart D 1 p hp]
    exact lt_min (hu.2.1 D p hp rfl) (by norm_num)
  · rw [hS.truncLogRadius_of_not_mem_tube _ _ _ (not_mem_tube_of_not_mem_image hS hin)]; norm_num

lemma exists_mem_tubeStrip_of_truncLogRadius_lt_one (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) {u : ComplexTwoSpace} (hu : u ∈ g.middleDomain) {D : TubeFace}
    (h : g.truncLogRadius D 1 u < 1) : ∃ p ∈ g.tubeStrip D 1, g.normalizedTubeChart D p = u := by
  by_cases hin : ∃ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u
  · obtain ⟨p, hp, rfl⟩ := hin
    rw [hS.truncLogRadius_normalizedTubeChart D 1 p hp, min_lt_iff] at h
    rcases h with h | h
    · exact ⟨p, mem_tubeStrip_one_of_mem_middleDomain hM hp hu h, rfl⟩
    · exact absurd h (lt_irrefl _)
  · rw [hS.truncLogRadius_of_not_mem_tube _ _ _ (not_mem_tube_of_not_mem_image hS hin)] at h; exact absurd h (lt_irrefl _)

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
  · rw [hS.truncLogRadius_of_not_mem_tube _ _ _ (not_mem_tube_of_not_mem_image hS hin)]
    by_cases hl : g.neighborOffset D j p.2 < 100
    · obtain ⟨p', hp', he⟩ := hN.exists_normalizedTubeChart_neighbor_eq D j p hp hl
      exact absurd ⟨p', hp', he⟩ hin
    · rw [min_eq_right (hbig (not_lt.mp hl))]

lemma normalizedTubeChart_ne_of_ne_neighbor (hN : g.TubeNeighborProperties) {D D' : TubeFace} (hne : D ≠ D') (hn : ∀ j, neighbor D j ≠ D') {p p' : ComplexTwoSpace}
    (hp : p ∈ g.normalizedTubeDomain D) (hp' : p' ∈ g.normalizedTubeDomain D') (he : g.normalizedTubeChart D p = g.normalizedTubeChart D' p') : False := by
  obtain ⟨j, hj, -⟩ := hN.neighbor_of_normalizedTubeChart_eq D D' hne p hp p' hp' he
  exact hn j hj.symm

lemma truncLogRadius_eq_one_of_ne_neighbor (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) {D D' : TubeFace} (hne : D ≠ D')
    (hn : ∀ j, neighbor D j ≠ D') {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) : g.truncLogRadius D' 1 (g.normalizedTubeChart D p) = 1 := by
  by_cases hin : ∃ p' ∈ g.normalizedTubeDomain D', g.normalizedTubeChart D' p' = g.normalizedTubeChart D p
  · obtain ⟨p', hp', he⟩ := hin
    exact (normalizedTubeChart_ne_of_ne_neighbor hN hne hn hp hp' he.symm).elim
  · exact hS.truncLogRadius_of_not_mem_tube _ _ _ (not_mem_tube_of_not_mem_image hS hin)

lemma truncLogRadius_self_normalizedTubeChart (hS : g.NormalizedTubeChartProperties) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) :
    g.truncLogRadius D 1 (g.normalizedTubeChart D p) = min (g.scaledLogNorm p.1) 1 := hS.truncLogRadius_normalizedTubeChart _ _ p hp

lemma foldCutoff_of_middle {a : LabeledPiece × ComplexTwoSpace} (h : a.1.1 = .middle) : g.foldCutoff a = min (min (g.truncLogRadius .verticalDeck 1 a.2)
    (g.truncLogRadius .verticalInv 1 a.2)) (min (g.truncLogRadius .horizontalNeg 1 a.2) (g.truncLogRadius .horizontalDeck 1 a.2)) := by
  unfold GluingData.foldCutoff; rw [if_pos h]

lemma foldCutoff_of_ne_middle {a : LabeledPiece × ComplexTwoSpace} (h : a.1.1 ≠ .middle) : g.foldCutoff a = 1 := by
  unfold GluingData.foldCutoff; rw [if_neg h]

def IsSecondFoldFace (D : TubeFace) : Prop := D = .verticalDeck ∨ D = .verticalInv ∨ D = .horizontalNeg ∨ D = .horizontalDeck

end FaceFold
end MonopoleEquations.BubbleGluing
