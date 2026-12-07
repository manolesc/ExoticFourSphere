import MonopoleEquations.QuotientGluingModel.TorusEndBoxFaces
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TorusEndBoxes
open MonopoleEquations.BubbleGluing
variable {g : GluingData}

def removedCircles (g : GluingData) (i : Bool) : Set ComplexTwoSpace :=
  {p ∈ g.torusEndNeighborhood (boxFace i) (boxIndex i) | g.scaledLogNorm p.1 = 0 ∧ g.neighborOffset (boxFace i) (boxIndex i) p.2 = 0}

lemma mem_removedCircles (i : Bool) {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain (boxFace i)) (h1 : g.scaledLogNorm p.1 = 0)
    (h2 : g.neighborOffset (boxFace i) (boxIndex i) p.2 = 0) : p ∈ removedCircles g i :=
  ⟨⟨hp, by rw [h1]; norm_num, by rw [neighborLogRadius_boxFace_boxIndex, h2]; norm_num⟩, h1, h2⟩

lemma horizontalMinLogRadius_eq_zero_of_mem_removedCircles (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties) (i : Bool) {p : ComplexTwoSpace} (hp : p ∈ removedCircles g i) :
    g.horizontalMinLogRadius (g.normalizedTubeChart (boxFace i) p) = 0 := by
  unfold GluingData.horizontalMinLogRadius
  rw [truncLogRadius_normalizedTubeChart_of_neighbor_eq hS hN (neighbor_boxFace_boxIndex i) hp.1.1 (X := g.neighborOffset (boxFace i) (boxIndex i) p.2) (neighborLogRadius_boxFace_boxIndex i _ _)
    (fun h => by rw [hp.2.2] at h; norm_num at h), hp.2.2]
  have : g.truncLogRadius .horizontalNegDeck 1 (g.normalizedTubeChart (boxFace i) p) = 1 := by
    cases i
    · exact truncLogRadius_eq_one_of_not_neighbor hS hN (D := .verticalDeck) (by decide) (by decide) hp.1.1
    · exact truncLogRadius_eq_one_of_not_neighbor hS hN (D := .horizontalDeck) (by decide) (by decide) hp.1.1
  rw [this]; norm_num

lemma foldCutoff_eq_zero_of_mem_removedCircles (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) (i : Bool)
    (hsub : g.torusEndNeighborhood (boxFace i) (boxIndex i) ⊆ g.tubeStrip (boxFace i) 1) {p : ComplexTwoSpace} (hp : p ∈ removedCircles g i) (b : Bool) :
    g.foldCutoff ((.middle, b), g.normalizedTubeChart (boxFace i) p) = 0 := by
  rw [foldCutoff_eq_scaledLogNorm_of_mem_tubeStrip hS hM hN (isFoldGluingFace_boxFace i) (a := ((.middle, b), g.normalizedTubeChart (boxFace i) p)) rfl (hsub hp.1) rfl, hp.2.1]

lemma lt_norm_prod_of_lt_abs_snd {a b : ℝ} (h : 35 < |b|) : 35 < ‖((a, b) : ℝ × ℝ)‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact lt_of_lt_of_le h (le_max_right _ _)

lemma sectorCutoff_pos_of_mem_torusEndNeighborhood (hS : g.NormalizedTubeChartProperties) (hC : g.RelClassDescription) (i : Bool)
    (hsub : g.torusEndNeighborhood (boxFace i) (boxIndex i) ⊆ g.tubeStrip (boxFace i) 1) {p : ComplexTwoSpace} (hp : p ∈ g.torusEndNeighborhood (boxFace i) (boxIndex i))
    (b : Bool) : 0 < g.sectorCutoff ((.middle, b), g.normalizedTubeChart (boxFace i) p) := by
  refine (hC.sectorCutoff_tubeChart_pos_iff b (boxFace i) p (hsub hp)).mpr fun j hj => ?_
  have hρ := abs_lt.mp hp.2.1
  cases i
  · fin_cases j
    · have hoffset : 100 ≤ g.neighborOffset .verticalDeck 0 p.2 := neighborOffset_ge_of_ne_boxIndex hS (i := false) (j' := 0) hsub hp (by decide)
      show 35 < ‖((g.neighborOffset .verticalDeck 0 p.2 / 4 - g.scaledLogNorm p.1, -g.neighborOffset .verticalDeck 0 p.2 / 2 - 2 * g.scaledLogNorm p.1) : ℝ × ℝ)‖
      refine lt_norm_prod_of_lt_abs_snd ?_
      rw [lt_abs]; right; linarith
    · exact absurd hj (by decide)
    · have hoffset : 100 ≤ g.neighborOffset .verticalDeck 2 p.2 := neighborOffset_ge_of_ne_boxIndex hS (i := false) (j' := 2) hsub hp (by decide)
      show 35 < ‖((g.scaledLogNorm p.1 + g.neighborOffset .verticalDeck 2 p.2 / 4, 2 * g.scaledLogNorm p.1 - g.neighborOffset .verticalDeck 2 p.2 / 2) : ℝ × ℝ)‖
      refine lt_norm_prod_of_lt_abs_snd ?_
      rw [lt_abs]; right; linarith
  · fin_cases j <;> exact absurd hj (by decide)

lemma relAfterFolds_refl (hC : g.RelClassDescription) {a : LabeledPiece × ComplexTwoSpace} (ha : a.1.1 = .middle) (hu : a.2 ∈ g.middleDomain) : g.RelAfterFolds a a :=
  Or.inl ((hC.relAfterWalls_iff a a).mpr (Or.inl ⟨mem_pieceDomain_of_middle ha hu, rfl⟩))

lemma exists_horizontal_relAfterFolds_of_minLogRadius_eq_zero (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) (hC : g.RelClassDescription)
    (hW : g.IsStripGluingMap .horizontal .horizontalNegDeck horizontalGluingMap) {a : LabeledPiece × ComplexTwoSpace} (ha : a.1.1 = .middle) (hu : a.2 ∈ g.middleDomain)
    (hw : g.horizontalMinLogRadius a.2 = 0) :
    ∃ a₁ : LabeledPiece × ComplexTwoSpace, ∃ q ∈ g.tubeStrip .horizontal 1, a₁.1.1 = .middle ∧ a₁.2 = g.normalizedTubeChart .horizontal q ∧ g.scaledLogNorm q.1 = 0 ∧
      g.foldCutoff a₁ = g.foldCutoff a ∧ g.RelAfterFolds a₁ a := by
  unfold GluingData.horizontalMinLogRadius at hw
  rcases min_choice (g.truncLogRadius .horizontal 1 a.2) (g.truncLogRadius .horizontalNegDeck 1 a.2) with h | h <;> rw [h] at hw
  · obtain ⟨q, hq, hqe⟩ := exists_mem_tubeStrip_of_truncLogRadius_lt_one hS hM hu (D := .horizontal) (by rw [hw]; norm_num)
    rw [← hqe, hS.truncLogRadius_normalizedTubeChart _ _ q (mem_normalizedTubeDomain_and_mem_middleDomain_of_mem_tubeStrip hM hq).1, min_eq_left (scaledLogNorm_lt_one_of_mem_tubeStrip hq).le] at hw
    exact ⟨a, q, hq, ha, hqe.symm, hw, rfl, relAfterFolds_refl hC ha hu⟩
  · obtain ⟨q', hq', hqe'⟩ := exists_mem_tubeStrip_of_truncLogRadius_lt_one hS hM hu (D := .horizontalNegDeck) (by rw [hw]; norm_num)
    rw [← hqe', hS.truncLogRadius_normalizedTubeChart _ _ q' (mem_normalizedTubeDomain_and_mem_middleDomain_of_mem_tubeStrip hM hq').1, min_eq_left (scaledLogNorm_lt_one_of_mem_tubeStrip hq').le] at hw
    obtain ⟨q, hq, hWq⟩ := hW.1.surjOn hq'
    have hl : g.scaledLogNorm q.1 = 0 := by
      have := (hW.2 q hq).1; rw [hWq, hw] at this; linarith
    have gl : g.TubeGluing .horizontal .horizontalNegDeck true (fun p p' => p' = horizontalGluingMap p) ((.middle, !a.1.2), g.normalizedTubeChart .horizontal q) a :=
      ⟨rfl, ha, by simp, (mem_normalizedTubeDomain_and_mem_middleDomain_of_mem_tubeStrip hM hq).2, hu, q, (mem_normalizedTubeDomain_and_mem_middleDomain_of_mem_tubeStrip hM hq).1, q', (mem_normalizedTubeDomain_and_mem_middleDomain_of_mem_tubeStrip hM hq').1,
        rfl, hqe', scaledLogNorm_lt_one_of_mem_tubeStrip hq, hWq.symm⟩
    refine ⟨((.middle, !a.1.2), g.normalizedTubeChart .horizontal q), q, hq, rfl, rfl, hl, foldCutoff_eq_of_tubeGluing_horizontalGluingMap hS hM hN hW gl, ?_⟩
    exact Or.inl ((hC.relAfterWalls_iff _ _).mpr (Or.inr (Or.inl (Or.inl gl))))

lemma eq_zero_or_eq_zero_of_min_eq_zero {x y : ℝ} (h : min x y = 0) : x = 0 ∨ y = 0 := by
  rcases min_choice x y with c | c <;> rw [c] at h <;> simp [h]

lemma exists_mem_removedCircles_of_foldCutoff_eq_zero (hS : g.NormalizedTubeChartProperties) (hM : g.MiddleDomainProperties) (hN : g.TubeNeighborProperties) {q : ComplexTwoSpace}
    (hq : q ∈ g.tubeStrip .horizontal 1) (hl : g.scaledLogNorm q.1 = 0)
    {a₁ : LabeledPiece × ComplexTwoSpace} (hM1 : a₁.1.1 = .middle) (he : a₁.2 = g.normalizedTubeChart .horizontal q) (h2 : g.foldCutoff a₁ = 0) :
    ∃ i, ∃ p ∈ removedCircles g i, g.normalizedTubeChart (boxFace i) p = g.normalizedTubeChart .horizontal q := by
  rw [foldCutoff_of_middle hM1, he] at h2
  have hd := (mem_normalizedTubeDomain_and_mem_middleDomain_of_mem_tubeStrip hM hq).1
  have l0 := neg_one_lt_scaledLogNorm_of_mem_tubeStrip hq
  obtain ⟨k1, k2⟩ := neighborLogRadius_bounds_of_mem_tubeStrip hq 1 (X := 3 * g.neighborOffset .horizontal 1 q.2 / 4 + g.scaledLogNorm q.1 / 4)
    (a := -g.neighborOffset .horizontal 1 q.2) (b := g.scaledLogNorm q.1 - g.neighborOffset .horizontal 1 q.2) (by simp [neighborLogRadius]) (by simp [logCellCoords])
  have e1 : 5 / 3 ≤ g.neighborOffset .horizontal 1 q.2 := by
    by_contra hc; rw [not_le] at hc
    rcases k2 with k | k | k | k <;> linarith [scaledLogNorm_lt_one_of_mem_tubeStrip hq]
  rw [truncLogRadius_normalizedTubeChart_of_neighbor_eq hS hN (j := 0) (D' := .verticalDeck) rfl hd (X := g.neighborOffset .horizontal 0 q.2) (by simp [neighborLogRadius])
      (fun h => by linarith),
    truncLogRadius_normalizedTubeChart_of_neighbor_eq hS hN (j := 1) (D' := .verticalInv) rfl hd (X := 3 * g.neighborOffset .horizontal 1 q.2 / 4 + g.scaledLogNorm q.1 / 4)
      (by simp [neighborLogRadius]) (fun h => by linarith),
    truncLogRadius_eq_one_of_not_neighbor hS hN (D' := .horizontalNeg) (by decide) (by decide) hd,
    truncLogRadius_normalizedTubeChart_of_neighbor_eq hS hN (j := 2) (D' := .horizontalDeck) rfl hd (X := g.neighborOffset .horizontal 2 q.2 + g.scaledLogNorm q.1)
      (by simp [neighborLogRadius]) (fun h => by linarith)] at h2
  rw [hl] at h2
  have key : g.neighborOffset .horizontal 0 q.2 = 0 ∨ g.neighborOffset .horizontal 2 q.2 = 0 := by
    rcases eq_zero_or_eq_zero_of_min_eq_zero h2 with h | h
    · rcases eq_zero_or_eq_zero_of_min_eq_zero h with h | h
      · rcases eq_zero_or_eq_zero_of_min_eq_zero h with h | h
        · exact Or.inl h
        · norm_num at h
      · rcases eq_zero_or_eq_zero_of_min_eq_zero h with h | h
        · linarith
        · norm_num at h
    · rcases eq_zero_or_eq_zero_of_min_eq_zero h with h | h
      · norm_num at h
      · rcases eq_zero_or_eq_zero_of_min_eq_zero h with h | h
        · right; linarith
        · norm_num at h
  rcases key with h0 | h0
  · obtain ⟨p, hp, hpe⟩ := hN.exists_normalizedTubeChart_neighbor_eq .horizontal 0 q hd (by rw [h0]; norm_num)
    change p ∈ g.normalizedTubeDomain .verticalDeck at hp
    change g.normalizedTubeChart .verticalDeck p = g.normalizedTubeChart .horizontal q at hpe
    obtain ⟨j, hj, hlj, -⟩ := hN.neighbor_of_normalizedTubeChart_eq .horizontal .verticalDeck (by decide) q hd p hp hpe.symm
    have : j = 0 := neighbor_injective .horizontal j 0 (hj.symm.trans rfl)
    subst this
    obtain ⟨j', hj', hlj', -⟩ := hN.neighbor_of_normalizedTubeChart_eq .verticalDeck .horizontal (by decide) p hp q hd hpe
    have : j' = 1 := neighbor_injective .verticalDeck j' 1 (hj'.symm.trans rfl)
    subst this
    have hlp : g.scaledLogNorm p.1 = 0 := by rw [hlj]; simp [neighborLogRadius, h0]
    have hep : g.neighborOffset .verticalDeck 1 p.2 = 0 := by
      rw [hl] at hlj'; simp [neighborLogRadius] at hlj'; linarith
    exact ⟨false, p, mem_removedCircles false hp hlp hep, hpe⟩
  · obtain ⟨p, hp, hpe⟩ := hN.exists_normalizedTubeChart_neighbor_eq .horizontal 2 q hd (by rw [h0]; norm_num)
    change p ∈ g.normalizedTubeDomain .horizontalDeck at hp
    change g.normalizedTubeChart .horizontalDeck p = g.normalizedTubeChart .horizontal q at hpe
    obtain ⟨j, hj, hlj, -⟩ := hN.neighbor_of_normalizedTubeChart_eq .horizontal .horizontalDeck (by decide) q hd p hp hpe.symm
    have : j = 2 := neighbor_injective .horizontal j 2 (hj.symm.trans rfl)
    subst this
    obtain ⟨j', hj', hlj', -⟩ := hN.neighbor_of_normalizedTubeChart_eq .horizontalDeck .horizontal (by decide) p hp q hd hpe
    have : j' = 2 := neighbor_injective .horizontalDeck j' 2 (hj'.symm.trans rfl)
    subst this
    have hlp : g.scaledLogNorm p.1 = 0 := by rw [hlj]; simp [neighborLogRadius, h0, hl]
    have hep : g.neighborOffset .horizontalDeck 2 p.2 = 0 := by
      rw [hl] at hlj'; simp [neighborLogRadius] at hlj'; linarith
    exact ⟨true, p, mem_removedCircles true hp hlp hep, hpe⟩

end MonopoleEquations.TorusEndBoxes
