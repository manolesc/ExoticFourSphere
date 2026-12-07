import MonopoleEquations.QuotientGluingModel.FoldRegions
open scoped Manifold ContDiff Topology
open Set Metric FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace FoldTransfer
open FaceFold

variable {g : GluingData}

lemma eq_horizontalDeck_of_neighbor_eq_vertical : ∀ (D : TubeFace) (j : Fin 3), (D = .verticalDeck ∨ D = .verticalInv ∨ D = .horizontalNeg ∨ D = .horizontalDeck) →
    isTorusEnd D j = true → neighbor D j = .vertical → D = .horizontalDeck ∧ j = 0 := by decide
lemma eq_horizontalDeck_of_neighbor_eq_verticalInvDeck : ∀ (D : TubeFace) (j : Fin 3), (D = .verticalDeck ∨ D = .verticalInv ∨ D = .horizontalNeg ∨ D = .horizontalDeck) →
    isTorusEnd D j = true → neighbor D j = .verticalInvDeck → D = .horizontalDeck ∧ j = 1 := by decide

lemma hundred_le_neighborOffset_of_lt_one (H : FoldTransferHypotheses g) {p : ComplexTwoSpace} (hd : p ∈ g.normalizedTubeDomain .horizontalDeck) {i : Fin 3} (hi : g.neighborOffset .horizontalDeck i p.2 < 1)
    (j : Fin 3) (hj : i ≠ j) : 100 ≤ g.neighborOffset .horizontalDeck j p.2 := by
  by_contra h; rw [not_le] at h
  exact hj (H.normalizedTubeChartProperties.eq_of_neighborOffset_lt .horizontalDeck i j p.2 hd.1 hd.2.1 (by linarith) h)

section
variable {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

lemma exists_horizontalDeck_strip_of_foldCutoff_eq_zero (H : FoldTransferHypotheses g) {c : LabeledPiece × ComplexTwoSpace} (hc : g.IsMiddlePoint c) (h2 : g.foldCutoff c = 0) {F : TubeFace} {i : Fin 3}
    (hF : ∀ (D : TubeFace) (j : Fin 3), (D = .verticalDeck ∨ D = .verticalInv ∨ D = .horizontalNeg ∨ D = .horizontalDeck) →
      isTorusEnd D j = true → neighbor D j = F → D = .horizontalDeck ∧ j = i)
    (hFn : F = .vertical ∨ F = .verticalInvDeck) {q : ComplexTwoSpace} (hq : q ∈ g.normalizedTubeDomain F) (hqc : g.normalizedTubeChart F q = c.2)
    (hlq : |g.scaledLogNorm q.1| < 1) :
    ∃ p' ∈ g.tubeStrip .horizontalDeck 1, g.normalizedTubeChart .horizontalDeck p' = c.2 ∧ g.scaledLogNorm p'.1 = 0 ∧ g.scaledLogNorm q.1 = g.neighborOffset .horizontalDeck i p'.2 := by
  obtain ⟨D, hD, p', hp', hpe, hl⟩ := exists_tubeStrip_of_foldCutoff_eq_zero H hc h2
  have hne : D ≠ F := by
    intro h; subst h
    rcases hD with rfl | rfl | rfl | rfl <;> rcases hFn with h | h <;> exact absurd h (by decide)
  obtain ⟨j, hj, hJ, hlj⟩ := exists_torusEnd_of_normalizedTubeChart_eq H hne hp' (mem_middleDomain_of_mem_tubeStrip H.middleDomainProperties hp').1 hq (hpe.trans hqc.symm)
    (by rw [hl]; norm_num) hlq
  obtain ⟨rfl, rfl⟩ := hF D j hD hJ hj
  exact ⟨p', hp', hpe, hl, by rw [hlj, neighborLogRadius_horizontalDeck]⟩

lemma foldZeroLoci_three_eq : foldZeroLoci g 3 = g.torusEndNeighborhood .horizontalDeck 0 ∩ {p | g.scaledLogNorm p.1 = 0 ∧ g.neighborOffset .horizontalDeck 0 p.2 = 0} := rfl

lemma faceChart_horizontalDeck_mem_image_zeroLoci (H : FoldTransferHypotheses g) (M : QuotientModel g C X) {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip .horizontalDeck 1)
    (hl : g.scaledLogNorm p.1 = 0) (hW : 0 < g.horizontalMinLogRadius (g.normalizedTubeChart .horizontalDeck p)) :
    trueLabelFaceChart M .horizontalDeck p ∈ trueLabelFaceChart M .horizontalDeck '' foldZeroLoci g 3 ∪ trueLabelFaceChart M .horizontalDeck '' horizontalDeckNeckZeroLocus g := by
  have hd := (mem_middleDomain_of_mem_tubeStrip H.middleDomainProperties hp).1
  have hu : g.normalizedTubeChart .horizontalDeck p ∈ g.middleDomain := (mem_middleDomain_of_mem_tubeStrip H.middleDomainProperties hp).2
  have hh2 : g.foldCutoff ((.middle, true), g.normalizedTubeChart .horizontalDeck p) = 0 := by
    rw [foldCutoff_eq_scaledLogNorm_of_mem_tubeStrip H.normalizedTubeChartProperties H.middleDomainProperties H.tubeNeighborProperties (by simp [IsSecondFoldFace]) rfl hp rfl, hl]
  have e2 : 0 < g.neighborOffset .horizontalDeck 2 p.2 := by
    unfold GluingData.horizontalMinLogRadius at hW
    have := (lt_min_iff.mp hW).1
    have h0 : |g.scaledLogNorm p.1| < 1 := by rw [hl]; norm_num
    rw [truncLogRadius_of_neighbor_eq H.normalizedTubeChartProperties H.tubeNeighborProperties (j := 2) (D' := .horizontal) rfl hd (neighborLogRadius_horizontalDeck 2 _ _)
      (fun hb => by linarith)] at this
    exact (lt_min_iff.mp this).1
  have g0 : -1 < g.neighborOffset .horizontalDeck 0 p.2 := by have := (hp.2.2.2.2.2 0).1; rwa [neighborLogRadius_horizontalDeck] at this
  have g1 : -1 < g.neighborOffset .horizontalDeck 1 p.2 := by have := (hp.2.2.2.2.2 1).1; rwa [neighborLogRadius_horizontalDeck] at this
  have jb : ∀ p' ∈ g.tubeStrip .horizontalDeck 1, g.scaledLogNorm p'.1 = 0 → g.neighborOffset .horizontalDeck 0 p'.2 = 0 →
      trueLabelFaceChart M .horizontalDeck p' ∈ trueLabelFaceChart M .horizontalDeck '' foldZeroLoci g 3 ∪ trueLabelFaceChart M .horizontalDeck '' horizontalDeckNeckZeroLocus g := fun p' hp' hl' h0 => by
    rw [foldZeroLoci_three_eq]
    refine Or.inl ⟨p', ⟨⟨(mem_middleDomain_of_mem_tubeStrip H.middleDomainProperties hp').1, by rw [hl']; norm_num, ?_⟩, hl', h0⟩, rfl⟩
    rw [neighborLogRadius_horizontalDeck, h0]; norm_num
  have nk : ∀ p' ∈ g.tubeStrip .horizontalDeck 1, g.scaledLogNorm p'.1 = 0 → (∀ j, 0 < g.neighborOffset .horizontalDeck j p'.2) →
      trueLabelFaceChart M .horizontalDeck p' ∈ trueLabelFaceChart M .horizontalDeck '' foldZeroLoci g 3 ∪ trueLabelFaceChart M .horizontalDeck '' horizontalDeckNeckZeroLocus g := fun p' hp' hl' h =>
    Or.inr ⟨p', ⟨mem_neckRegion_horizontalDeck_of_neighborOffset_pos H hp' hl' h, hl'⟩, rfl⟩
  by_cases c1 : g.neighborOffset .horizontalDeck 1 p.2 ≤ 0
  · obtain ⟨p1, hp1, he1⟩ := H.tubeNeighborProperties.exists_normalizedTubeChart_neighbor_eq .horizontalDeck 1 p hd (by linarith)
    have hp1' : p1 ∈ g.normalizedTubeDomain .verticalInvDeck := hp1
    have he1' : g.normalizedTubeChart .verticalInvDeck p1 = g.normalizedTubeChart .horizontalDeck p := he1
    have hl1 : g.scaledLogNorm p1.1 = g.neighborOffset .horizontalDeck 1 p.2 := scaledLogNorm_eq_neighborOffset_of_tubeChart_eq H (j := 1) rfl hd hp1' he1'
    have hs1 : p1 ∈ g.tubeStrip .verticalInvDeck 1 :=
      mem_tubeStrip_one_of_mem_middleDomain H.middleDomainProperties hp1' (by rw [he1']; exact hu) (by rw [hl1]; linarith)
    have hg := PairGluingFold.tubeGluing_of_mem_tubeStrip_left H.middleDomainProperties H.verticalGluingMap_isStripGluingMap true hs1 (f := false)
    have hP : g.PairGluingSymm ((.middle, true), g.normalizedTubeChart .verticalInvDeck p1) ((.middle, true), g.normalizedTubeChart .vertical (verticalGluingMap p1)) :=
      Or.inl (Or.inr hg)
    have hW2s := H.verticalGluingMap_isStripGluingMap.1.mapsTo hs1
    have hlW := (H.verticalGluingMap_isStripGluingMap.2 p1 hs1).1
    have hW2d := (mem_middleDomain_of_mem_tubeStrip H.middleDomainProperties hW2s).1
    have hcM : g.normalizedTubeChart .vertical (verticalGluingMap p1) ∈ g.middleDomain := (mem_middleDomain_of_mem_tubeStrip H.middleDomainProperties hW2s).2
    have hR1 := relAfterWalls_of_pairGluingSymm H hP
    have h2c : g.foldCutoff ((.middle, true), g.normalizedTubeChart .vertical (verticalGluingMap p1)) = 0 := by
      rw [← H.foldGluing_isFoldingInvolution.height_eq_of_rel _ _ hR1, he1', hh2]
    obtain ⟨p', hp', hpe', hl', hlq⟩ := exists_horizontalDeck_strip_of_foldCutoff_eq_zero H (c := ((.middle, true), g.normalizedTubeChart .vertical (verticalGluingMap p1)))
      ⟨rfl, hcM⟩ h2c eq_horizontalDeck_of_neighbor_eq_vertical (Or.inl rfl) hW2d rfl (abs_lt.mpr ⟨neg_one_lt_scaledLogNorm_of_mem_tubeStrip hW2s, scaledLogNorm_lt_one_of_mem_tubeStrip hW2s⟩)
    have heq : trueLabelFaceChart M .horizontalDeck p = trueLabelFaceChart M .horizontalDeck p' := by
      unfold trueLabelFaceChart; rw [← he1', hpe']
      exact (pieceMap_eq_iff_relAfterFolds H M (a := ((.middle, true), g.normalizedTubeChart .verticalInvDeck p1)) (b := ((.middle, true), g.normalizedTubeChart .vertical (verticalGluingMap p1)))
        ⟨rfl, by rw [he1']; exact hu⟩ ⟨rfl, hcM⟩).2 (relAfterFolds_of_relAfterWalls hR1)
    rw [heq]
    have r0 : g.neighborOffset .horizontalDeck 0 p'.2 = -g.neighborOffset .horizontalDeck 1 p.2 := by rw [← hlq, hlW, hl1]
    have hd' := (mem_middleDomain_of_mem_tubeStrip H.middleDomainProperties hp').1
    rcases (show 0 ≤ g.neighborOffset .horizontalDeck 0 p'.2 by rw [r0]; linarith).lt_or_eq with h | h
    · have hs : g.neighborOffset .horizontalDeck 0 p'.2 < 1 := by rw [r0]; linarith
      refine nk p' hp' hl' (fun j => ?_)
      fin_cases j
      · exact h
      · have := hundred_le_neighborOffset_of_lt_one H hd' hs 1 (by decide); simp; linarith
      · have := hundred_le_neighborOffset_of_lt_one H hd' hs 2 (by decide); simp; linarith
    · exact jb p' hp' hl' h.symm
  push Not at c1
  by_cases c0 : g.neighborOffset .horizontalDeck 0 p.2 < 0
  · obtain ⟨p1, hp1, he1⟩ := H.tubeNeighborProperties.exists_normalizedTubeChart_neighbor_eq .horizontalDeck 0 p hd (by linarith)
    have hp1' : p1 ∈ g.normalizedTubeDomain .vertical := hp1
    have he1' : g.normalizedTubeChart .vertical p1 = g.normalizedTubeChart .horizontalDeck p := he1
    have hl1 : g.scaledLogNorm p1.1 = g.neighborOffset .horizontalDeck 0 p.2 := scaledLogNorm_eq_neighborOffset_of_tubeChart_eq H (j := 0) rfl hd hp1' he1'
    have hs1 : p1 ∈ g.tubeStrip .vertical 1 :=
      mem_tubeStrip_one_of_mem_middleDomain H.middleDomainProperties hp1' (by rw [he1']; exact hu) (by rw [hl1]; linarith)
    obtain ⟨q, hg⟩ := PairGluingFold.exists_tubeGluing_of_mem_tubeStrip_right H.middleDomainProperties H.verticalGluingMap_isStripGluingMap true hs1 (f := false)
    obtain ⟨q', hq', e1, e2, hq'', hlq, -⟩ := PairGluingFold.exists_mem_tubeStrip_of_tubeGluing H.middleDomainProperties H.verticalGluingMap_isStripGluingMap hg
    have hW2q : verticalGluingMap q' = p1 := eq_of_normalizedTubeChart_eq H (mem_middleDomain_of_mem_tubeStrip H.middleDomainProperties hq'').1 hp1' e2
    have hP : g.PairGluingSymm ((.middle, true), g.normalizedTubeChart .verticalInvDeck q') ((.middle, true), g.normalizedTubeChart .vertical p1) := by
      refine Or.inl (Or.inr ?_)
      rw [e1]; exact hg
    have hcM : g.normalizedTubeChart .verticalInvDeck q' ∈ g.middleDomain := (mem_middleDomain_of_mem_tubeStrip H.middleDomainProperties hq').2
    have hR1 := relAfterWalls_of_pairGluingSymm H hP
    have h2c : g.foldCutoff ((.middle, true), g.normalizedTubeChart .verticalInvDeck q') = 0 := by
      rw [H.foldGluing_isFoldingInvolution.height_eq_of_rel _ _ hR1, he1', hh2]
    obtain ⟨p', hp', hpe', hl', hlq'⟩ := exists_horizontalDeck_strip_of_foldCutoff_eq_zero H (c := ((.middle, true), g.normalizedTubeChart .verticalInvDeck q'))
      ⟨rfl, hcM⟩ h2c eq_horizontalDeck_of_neighbor_eq_verticalInvDeck (Or.inr rfl) (mem_middleDomain_of_mem_tubeStrip H.middleDomainProperties hq').1 rfl
      (abs_lt.mpr ⟨neg_one_lt_scaledLogNorm_of_mem_tubeStrip hq', scaledLogNorm_lt_one_of_mem_tubeStrip hq'⟩)
    have heq : trueLabelFaceChart M .horizontalDeck p = trueLabelFaceChart M .horizontalDeck p' := by
      unfold trueLabelFaceChart; rw [← he1', hpe']
      exact ((pieceMap_eq_iff_relAfterFolds H M (a := ((.middle, true), g.normalizedTubeChart .verticalInvDeck q')) (b := ((.middle, true), g.normalizedTubeChart .vertical p1))
        ⟨rfl, hcM⟩ ⟨rfl, by rw [he1']; exact hu⟩).2 (relAfterFolds_of_relAfterWalls hR1)).symm
    rw [heq]
    have r1 : g.neighborOffset .horizontalDeck 1 p'.2 = -g.neighborOffset .horizontalDeck 0 p.2 := by
      rw [← hlq', ← hl1, ← hW2q, hlq]; ring
    have hd' := (mem_middleDomain_of_mem_tubeStrip H.middleDomainProperties hp').1
    have hs : g.neighborOffset .horizontalDeck 1 p'.2 < 1 := by rw [r1]; linarith
    refine nk p' hp' hl' (fun j => ?_)
    fin_cases j
    · have := hundred_le_neighborOffset_of_lt_one H hd' hs 0 (by decide); simp; linarith
    · simp; rw [r1]; linarith
    · have := hundred_le_neighborOffset_of_lt_one H hd' hs 2 (by decide); simp; linarith
  push Not at c0
  rcases c0.lt_or_eq with h | h
  · refine nk p hp hl (fun j => ?_)
    fin_cases j
    · exact h
    · exact c1
    · exact e2
  · exact jb p hp hl h.symm

end

end FoldTransfer
end MonopoleEquations.BubbleGluing
