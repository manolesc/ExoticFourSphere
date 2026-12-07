import MonopoleEquations.QuotientGluingModel.FibrePushAndNeckRegions
open scoped Manifold ContDiff Topology ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace GluingClassification

def IsFirstFoldFace (D : TubeFace) : Prop := D = .horizontal ∨ D = .horizontalNegDeck ∨ D = .verticalInvDeck ∨ D = .vertical

def InMiddleDomainStrip (g : GluingData) (D : TubeFace) (u : ComplexTwoSpace) : Prop :=
  u ∈ g.middleDomain ∧ ∃ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u ∧ g.scaledLogNorm p.1 < 1

variable {g : GluingData}

lemma mem_tubeStrip_of_mem_middleDomain (hM : g.MiddleDomainProperties) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) (hu : g.normalizedTubeChart D p ∈ g.middleDomain)
    (hl : g.scaledLogNorm p.1 < 1) : p ∈ g.tubeStrip D 1 := by
  have h := (hM.mem_middleDomain_iff_mem_tubeStrip D p (by linarith)).1 ⟨hp, hu⟩
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hl, h.2.2.2.2.2⟩

lemma mem_domain_and_middleDomain_of_mem_tubeStrip (hM : g.MiddleDomainProperties) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) :
    p ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D p ∈ g.middleDomain :=
  (hM.mem_middleDomain_iff_mem_tubeStrip D p (by linarith [hp.2.2.2.2.1])).2
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, by linarith [hp.2.2.2.2.1], hp.2.2.2.2.2⟩

lemma scaledLogNorm_lt_one_of_mem_tubeStrip {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) : g.scaledLogNorm p.1 < 1 := hp.2.2.2.2.1
lemma neg_one_lt_scaledLogNorm_of_mem_tubeStrip {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) : -1 < g.scaledLogNorm p.1 := hp.2.2.2.1

lemma not_mem_tube_of_not_exists_chart (hS : g.NormalizedTubeChartProperties) {D : TubeFace} {u : ComplexTwoSpace} (h : ¬ ∃ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u) :
    u ∉ tube g.params D := fun h' => h (by rw [← hS.image_normalizedTubeChart D] at h'; exact h')

lemma exists_normalizedTubeChart_eq_of_mem_tube (hS : g.NormalizedTubeChartProperties) {D : TubeFace} {u : ComplexTwoSpace} (h : u ∈ tube g.params D) :
    ∃ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u := by rw [← hS.image_normalizedTubeChart D] at h; exact h

lemma mem_pieceDomain_of_middle {a : LabeledPiece × ComplexTwoSpace} (h1 : a.1.1 = .middle) (h2 : a.2 ∈ g.middleDomain) : a.2 ∈ g.pieceDomain a.1 := by
  obtain ⟨⟨c, l⟩, u⟩ := a
  simp only at h1; subst h1; exact h2

lemma false_of_inMiddleDomainStrip_of_ne (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) {D D' : TubeFace} (hD : IsFirstFoldFace D) (hD' : IsFirstFoldFace D')
    (hne : D ≠ D') {u : ComplexTwoSpace} (h : InMiddleDomainStrip g D u) (h' : InMiddleDomainStrip g D' u) : False := by
  obtain ⟨hu, p, hp, he, hl⟩ := h
  obtain ⟨-, p', hp', he', hl'⟩ := h'
  have g1 := hu.2.1 D p hp he
  have g2 := hu.2.1 D' p' hp' he'
  have hst := mem_tubeStrip_of_mem_middleDomain hM hp (by rw [he]; exact hu) hl
  obtain ⟨j, hj, hr, -⟩ := hN.neighbor_of_normalizedTubeChart_eq D D' hne p hp p' hp' (he.trans he'.symm)
  have hk := (hst.2.2.2.2.2 j).2
  unfold IsFirstFoldFace at hD hD'
  rcases hD with rfl|rfl|rfl|rfl <;> rcases hD' with rfl|rfl|rfl|rfl <;> (try exact hne rfl) <;>
    fin_cases j <;> simp [neighbor] at hj <;> simp [neighborLogRadius, logCellCoords] at hr hk
  all_goals (rcases hk with hk|hk <;> rcases lt_abs.1 hk with hk|hk <;> linarith)

lemma truncLogRadius_eq_one_of_inMiddleDomainStrip (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) {D D' : TubeFace} (hD : IsFirstFoldFace D)
    (hD' : IsFirstFoldFace D') (hne : D ≠ D') {u : ComplexTwoSpace} (h : InMiddleDomainStrip g D u) : g.truncLogRadius D' 1 u = 1 := by
  by_cases hin : ∃ p' ∈ g.normalizedTubeDomain D', g.normalizedTubeChart D' p' = u
  · obtain ⟨p', hp', he⟩ := hin
    rw [← he, hS.truncLogRadius_normalizedTubeChart D' 1 p' hp']
    refine min_eq_right ?_
    by_contra hlt
    rw [not_le] at hlt
    exact false_of_inMiddleDomainStrip_of_ne hM hN hD hD' hne h ⟨h.1, p', hp', he, hlt⟩
  · exact hS.truncLogRadius_of_not_mem_tube _ _ _ (not_mem_tube_of_not_exists_chart hS hin)

lemma truncLogRadius_le_one (D : TubeFace) (u : ComplexTwoSpace) : g.truncLogRadius D 1 u ≤ 1 := by
  unfold GluingData.truncLogRadius; split_ifs <;> simp

lemma inMiddleDomainStrip_of_truncLogRadius_lt_one (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) {u : ComplexTwoSpace} (hu : u ∈ g.middleDomain) {D : TubeFace}
    (h : g.truncLogRadius D 1 u < 1) : InMiddleDomainStrip g D u := by
  by_cases hin : ∃ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u
  · obtain ⟨p, hp, rfl⟩ := hin
    rw [hS.truncLogRadius_normalizedTubeChart D 1 p hp, min_lt_iff] at h
    rcases h with h | h
    · exact ⟨hu, p, hp, rfl, h⟩
    · exact absurd h (lt_irrefl _)
  · rw [hS.truncLogRadius_of_not_mem_tube _ _ _ (not_mem_tube_of_not_exists_chart hS hin)] at h; exact absurd h (lt_irrefl _)

lemma neighbor_ne_self (D : TubeFace) (j : Fin 3) : neighbor D j ≠ D := by
  cases D <;> fin_cases j <;> decide

lemma neighbor_inj (D : TubeFace) (i j : Fin 3) (h : neighbor D i = neighbor D j) : i = j := by
  revert h; cases D <;> fin_cases i <;> fin_cases j <;> decide

lemma truncLogRadius_neighbor_normalizedTubeChart (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) {D : TubeFace} (j : Fin 3) {p : ComplexTwoSpace}
    (hp : p ∈ g.normalizedTubeDomain D)
    (hbig : 100 ≤ g.neighborOffset D j p.2 → 1 ≤ neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)) :
    g.truncLogRadius (neighbor D j) 1 (g.normalizedTubeChart D p) = min (neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)) 1 := by
  by_cases hin : ∃ p' ∈ g.normalizedTubeDomain (neighbor D j), g.normalizedTubeChart (neighbor D j) p' = g.normalizedTubeChart D p
  · obtain ⟨p', hp', he⟩ := hin
    obtain ⟨j', hj', hl, -⟩ := hN.neighbor_of_normalizedTubeChart_eq D (neighbor D j) (neighbor_ne_self D j).symm p hp p' hp' he.symm
    have := neighbor_inj D j j' hj'
    subst this
    rw [← he, hS.truncLogRadius_normalizedTubeChart _ _ p' hp', hl]
  · rw [hS.truncLogRadius_of_not_mem_tube _ _ _ (not_mem_tube_of_not_exists_chart hS hin)]
    by_cases hl : g.neighborOffset D j p.2 < 100
    · obtain ⟨p', hp', he⟩ := hN.exists_normalizedTubeChart_neighbor_eq D j p hp hl
      exact absurd ⟨p', hp', he⟩ hin
    · rw [min_eq_right (hbig (not_lt.mp hl))]

lemma truncLogRadius_normalizedTubeChart_of_neighbor_eq (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) {D D' : TubeFace} {j : Fin 3} (hj : neighbor D j = D')
    {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) {X : ℝ} (hX : neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2) = X)
    (hbig : 100 ≤ g.neighborOffset D j p.2 → 1 ≤ X) : g.truncLogRadius D' 1 (g.normalizedTubeChart D p) = min X 1 := by
  subst hj; rw [← hX]; exact truncLogRadius_neighbor_normalizedTubeChart hS hN j hp (by rw [hX]; exact hbig)

lemma truncLogRadius_normalizedTubeChart_of_not_neighbor (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) {D D' : TubeFace} (hne : D ≠ D')
    (hn : ∀ j, neighbor D j ≠ D') {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) : g.truncLogRadius D' 1 (g.normalizedTubeChart D p) = 1 := by
  by_cases hin : ∃ p' ∈ g.normalizedTubeDomain D', g.normalizedTubeChart D' p' = g.normalizedTubeChart D p
  · obtain ⟨p', hp', he⟩ := hin
    obtain ⟨j, hj, -⟩ := hN.neighbor_of_normalizedTubeChart_eq D D' hne p hp p' hp' he.symm
    exact (hn j hj.symm).elim
  · exact hS.truncLogRadius_of_not_mem_tube _ _ _ (not_mem_tube_of_not_exists_chart hS hin)

lemma neg_one_lt_neighborLogRadius_and_logCellCoords_far {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) (j : Fin 3) {X a b : ℝ}
    (hX : neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2) = X)
    (hk : logCellCoords D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2) = (a, b)) :
    -1 < X ∧ (30 < a ∨ 30 < -a ∨ 30 < b ∨ 30 < -b) := by
  have h := hp.2.2.2.2.2 j
  rw [hX, hk] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  rw [Prod.norm_def, lt_max_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h2
  rcases h2 with h2 | h2 <;> rcases lt_abs.1 h2 with h3 | h3 <;> simp [h3]

end GluingClassification
end MonopoleEquations.BubbleGluing
