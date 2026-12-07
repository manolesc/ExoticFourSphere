import MonopoleEquations.QuotientGluingModel.HorizontalDeckZeroLocus
open scoped Manifold ContDiff Topology
open Set Metric FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace FoldTransfer
open FaceFold

variable {g : GluingData}

section
variable {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

lemma foldZeroLoci_zero_eq : foldZeroLoci g 0 = g.neckRegion .verticalDeck ∩ {p | g.scaledLogNorm p.1 = 0} := rfl
lemma foldZeroLoci_one_eq : foldZeroLoci g 1 = g.neckRegion .verticalInv ∩ {p | g.scaledLogNorm p.1 = 0} := rfl
lemma foldZeroLoci_two_eq : foldZeroLoci g 2 = g.neckRegion .horizontalNeg ∩ {p | g.scaledLogNorm p.1 = 0} := rfl

lemma mem_image_foldZeroLoci_of_mem_middleImage (H : FoldTransferHypotheses g) (M : QuotientModel g C X) {x : X} (hx : x ∈ M.middleImageOffFoldAxis) (hnx : x ∉ M.foldCutoffPosImage) :
    x ∈ (⋃ i, trueLabelFaceChart M (foldFaces i) '' foldZeroLoci g i) ∪ trueLabelFaceChart M .horizontalDeck '' horizontalDeckNeckZeroLocus g := by
  obtain ⟨a, ha, h3a, hC, rfl⟩ := hx
  have h2a : g.foldCutoff a = 0 := by
    by_contra hne
    obtain ⟨b, hR, -, hb2⟩ := H.relClassDescription.exists_relAfterFolds_cutoff_nonneg a ha
    have hbM := H.relClassDescription.isMiddlePoint_of_relAfterFolds a b ha hR
    obtain ⟨-, i2, i3⟩ := H.relClassDescription.cutoffs_eq_of_relAfterFolds a b ha hR
    apply hnx
    refine ⟨b, hbM, by rw [← i3]; exact h3a, ?_, ((pieceMap_eq_iff_relAfterFolds H M ha hbM).2 hR).symm⟩
    rcases hb2.lt_or_eq with h | h
    · exact h
    · rw [← h, abs_zero, abs_eq_zero] at i2; exact absurd i2 hne
  have hW0 : g.horizontalMinLogRadius a.2 ≠ 0 := fun h => hC ⟨h, h2a⟩
  obtain ⟨b, hR, hb1, -⟩ := H.relClassDescription.exists_relAfterFolds_cutoff_nonneg a ha
  have hbM := H.relClassDescription.isMiddlePoint_of_relAfterFolds a b ha hR
  obtain ⟨i1, i2, i3⟩ := H.relClassDescription.cutoffs_eq_of_relAfterFolds a b ha hR
  have hb2 : g.foldCutoff b = 0 := by
    rw [h2a, abs_zero] at i2; exact abs_eq_zero.mp i2.symm
  have hWb : 0 < g.horizontalMinLogRadius b.2 := by
    have : g.pairGluingCutoff b ≤ g.horizontalMinLogRadius b.2 := by
      unfold GluingData.pairGluingCutoff GluingData.horizontalMinLogRadius; rw [if_pos hbM.1]; exact min_le_left _ _
    rcases (hb1.trans this).lt_or_eq with h | h
    · exact h
    · rw [← h, abs_zero, abs_eq_zero] at i1; exact absurd i1 hW0
  have hex : M.pieceMap a.1 a.2 = M.pieceMap b.1 b.2 := (pieceMap_eq_iff_relAfterFolds H M ha hbM).2 hR
  obtain ⟨D, hD, p, hp, hpe, hl⟩ := exists_tubeStrip_of_foldCutoff_eq_zero H hbM hb2
  obtain ⟨p', hp', hl', he', hW', h3'⟩ := exists_trueLabelFaceChart_eq_pieceMap H M hD hbM hp hpe hl
  rw [hex, he']
  rw [← hW'] at hWb
  have h3p : 0 < g.sectorCutoff ((.middle, true), g.normalizedTubeChart D p') := by rw [h3', ← i3]; exact h3a
  rcases hD with rfl | rfl | rfl | rfl
  · refine Or.inl (mem_iUnion.2 ⟨0, p', ?_, rfl⟩)
    rw [foldZeroLoci_zero_eq]; exact ⟨mem_neckRegion_of_isFoldFace H (Or.inl rfl) hp' hl' hWb h3p, hl'⟩
  · refine Or.inl (mem_iUnion.2 ⟨1, p', ?_, rfl⟩)
    rw [foldZeroLoci_one_eq]; exact ⟨mem_neckRegion_of_isFoldFace H (Or.inr (Or.inl rfl)) hp' hl' hWb h3p, hl'⟩
  · refine Or.inl (mem_iUnion.2 ⟨2, p', ?_, rfl⟩)
    rw [foldZeroLoci_two_eq]; exact ⟨mem_neckRegion_of_isFoldFace H (Or.inr (Or.inr rfl)) hp' hl' hWb h3p, hl'⟩
  · rcases faceChart_horizontalDeck_mem_image_zeroLoci H M hp' hl' hWb with h | h
    · exact Or.inl (mem_iUnion.2 ⟨3, h⟩)
    · exact Or.inr h

lemma foldZeroLoci_subset_foldRegions (i : Fin 4) : foldZeroLoci g i ⊆ foldRegions g i := by
  fin_cases i <;> exact inter_subset_left

lemma mem_tubeStrip_and_pos_of_mem_foldRegions (H : FoldTransferHypotheses g) (i : Fin 4) {p : ComplexTwoSpace} (hp : p ∈ foldRegions g i) :
    p ∈ g.tubeStrip (foldFaces i) 1 ∧ 0 < g.horizontalMinLogRadius (g.normalizedTubeChart (foldFaces i) p) ∧ 0 < g.sectorCutoff ((.middle, true), g.normalizedTubeChart (foldFaces i) p) := by
  have h3n : ∀ {D : TubeFace}, IsFoldFace D → p ∈ g.neckRegion D →
      p ∈ g.tubeStrip D 1 ∧ 0 < g.horizontalMinLogRadius (g.normalizedTubeChart D p) ∧ 0 < g.sectorCutoff ((.middle, true), g.normalizedTubeChart D p) := by
    intro D hD hp
    obtain ⟨hd, -, -, her⟩ := bounds_of_mem_neckRegion hp
    have hs := (mem_tubeStrip_and_middleDomain_of_mem_neckRegion H hp).1
    refine ⟨hs, (pairGluingCutoff_pos_and_minLogRadius_pos H hD.isSecondFoldFace hd (abs_scaledLogNorm_lt_one_of_mem_neckRegion hp) her true).2,
      (H.relClassDescription.sectorCutoff_tubeChart_pos_iff true D p hs).2 fun j hj => ?_⟩
    exact ((hp.2.2 j).2.2) hj
  fin_cases i
  · exact h3n (Or.inl rfl) hp
  · exact h3n (Or.inr (Or.inl rfl)) hp
  · exact h3n (Or.inr (Or.inr rfl)) hp
  · have hs := (bounds_of_mem_torusEndNeighborhood H hp).1
    refine ⟨hs, horizontalMinLogRadius_pos_of_mem_torusEnd H hp, (H.relClassDescription.sectorCutoff_tubeChart_pos_iff true .horizontalDeck p hs).2 fun j hj => ?_⟩
    exact absurd hj (by fin_cases j <;> decide)

lemma mem_tubeStrip_and_pos_of_mem_neckRegion (H : FoldTransferHypotheses g) {p : ComplexTwoSpace} (hp : p ∈ g.neckRegion .horizontalDeck) :
    p ∈ g.tubeStrip .horizontalDeck 1 ∧ 0 < g.horizontalMinLogRadius (g.normalizedTubeChart .horizontalDeck p) ∧ 0 < g.sectorCutoff ((.middle, true), g.normalizedTubeChart .horizontalDeck p) := by
  obtain ⟨hd, -, -, her⟩ := bounds_of_mem_neckRegion hp
  have hs := (mem_tubeStrip_and_middleDomain_of_mem_neckRegion H hp).1
  refine ⟨hs, (pairGluingCutoff_pos_and_minLogRadius_pos H (by simp [IsSecondFoldFace]) hd (abs_scaledLogNorm_lt_one_of_mem_neckRegion hp) her true).2,
    (H.relClassDescription.sectorCutoff_tubeChart_pos_iff true .horizontalDeck p hs).2 fun j hj => ?_⟩
  exact absurd hj (by fin_cases j <;> decide)

lemma trueLabelFaceChart_mem_middleImageOffFoldAxis_of_pos (H : FoldTransferHypotheses g) (M : QuotientModel g C X) {D : TubeFace} {p : ComplexTwoSpace} (hs : p ∈ g.tubeStrip D 1)
    (hW : 0 < g.horizontalMinLogRadius (g.normalizedTubeChart D p)) (h3 : 0 < g.sectorCutoff ((.middle, true), g.normalizedTubeChart D p)) :
    trueLabelFaceChart M D p ∈ M.middleImageOffFoldAxis :=
  ⟨((.middle, true), g.normalizedTubeChart D p), ⟨rfl, (mem_middleDomain_of_mem_tubeStrip H.middleDomainProperties hs).2⟩, h3, fun h => hW.ne' h.1, rfl⟩

lemma image_foldRegions_subset_middleImageOffFoldAxis (H : FoldTransferHypotheses g) (M : QuotientModel g C X) (i : Fin 4) : trueLabelFaceChart M (foldFaces i) '' foldRegions g i ⊆ M.middleImageOffFoldAxis := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨a, b, c⟩ := mem_tubeStrip_and_pos_of_mem_foldRegions H i hp
  exact trueLabelFaceChart_mem_middleImageOffFoldAxis_of_pos H M a b c

lemma image_neckRegion_subset_middleImageOffFoldAxis (H : FoldTransferHypotheses g) (M : QuotientModel g C X) : trueLabelFaceChart M .horizontalDeck '' g.neckRegion .horizontalDeck ⊆ M.middleImageOffFoldAxis := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨a, b, c⟩ := mem_tubeStrip_and_pos_of_mem_neckRegion H hp
  exact trueLabelFaceChart_mem_middleImageOffFoldAxis_of_pos H M a b c

lemma foldCutoffPosImage_subset_middleImageOffFoldAxis (M : QuotientModel g C X) : M.foldCutoffPosImage ⊆ M.middleImageOffFoldAxis := by
  rintro _ ⟨a, ha, h3, h2, rfl⟩
  exact ⟨a, ha, h3, fun h => h2.ne' h.2, rfl⟩

lemma trueLabelFaceChart_notMem_foldCutoffPosImage_of_scaledLogNorm_eq_zero (H : FoldTransferHypotheses g) (M : QuotientModel g C X) {D : TubeFace} (hD : IsSecondFoldFace D) {p : ComplexTwoSpace}
    (hs : p ∈ g.tubeStrip D 1) (hl : g.scaledLogNorm p.1 = 0) : trueLabelFaceChart M D p ∉ M.foldCutoffPosImage := by
  rintro ⟨b, hb, -, hb2, he⟩
  have hu := (mem_middleDomain_of_mem_tubeStrip H.middleDomainProperties hs).2
  have hR := (pieceMap_eq_iff_relAfterFolds H M hb (b := ((.middle, true), g.normalizedTubeChart D p)) ⟨rfl, hu⟩).1 he
  have i2 := (H.relClassDescription.cutoffs_eq_of_relAfterFolds _ _ hb hR).2.1
  rw [foldCutoff_eq_scaledLogNorm_of_mem_tubeStrip H.normalizedTubeChartProperties H.middleDomainProperties H.tubeNeighborProperties hD (a := ((.middle, true), g.normalizedTubeChart D p)) rfl hs rfl, hl,
    abs_zero, abs_eq_zero] at i2
  linarith

lemma trueLabelFaceChart_notMem_foldCutoffPosImage_of_mem_foldZeroLoci (H : FoldTransferHypotheses g) (M : QuotientModel g C X) (i : Fin 4) {p : ComplexTwoSpace} (hp : p ∈ foldZeroLoci g i) :
    trueLabelFaceChart M (foldFaces i) p ∉ M.foldCutoffPosImage := by
  have hs := (mem_tubeStrip_and_pos_of_mem_foldRegions H i (foldZeroLoci_subset_foldRegions i hp)).1
  fin_cases i
  · exact trueLabelFaceChart_notMem_foldCutoffPosImage_of_scaledLogNorm_eq_zero H M (by simp [IsSecondFoldFace, foldFaces]) hs hp.2
  · exact trueLabelFaceChart_notMem_foldCutoffPosImage_of_scaledLogNorm_eq_zero H M (by simp [IsSecondFoldFace, foldFaces]) hs hp.2
  · exact trueLabelFaceChart_notMem_foldCutoffPosImage_of_scaledLogNorm_eq_zero H M (by simp [IsSecondFoldFace, foldFaces]) hs hp.2
  · exact trueLabelFaceChart_notMem_foldCutoffPosImage_of_scaledLogNorm_eq_zero H M (by simp [IsSecondFoldFace, foldFaces]) hs hp.2.1

lemma trueLabelFaceChart_notMem_foldCutoffPosImage_of_mem_neckZeroLocus (H : FoldTransferHypotheses g) (M : QuotientModel g C X) {p : ComplexTwoSpace} (hp : p ∈ horizontalDeckNeckZeroLocus g) :
    trueLabelFaceChart M .horizontalDeck p ∉ M.foldCutoffPosImage :=
  trueLabelFaceChart_notMem_foldCutoffPosImage_of_scaledLogNorm_eq_zero H M (by simp [IsSecondFoldFace]) (mem_tubeStrip_and_pos_of_mem_neckRegion H hp.1).1 hp.2

lemma trueLabelFaceChart_ne_of_mem_neckRegion_of_mem_foldZeroLoci (H : FoldTransferHypotheses g) (M : QuotientModel g C X) (i : Fin 4) {p p' : ComplexTwoSpace} (hp : p ∈ g.neckRegion .horizontalDeck)
    (hp' : p' ∈ foldZeroLoci g i) (he : trueLabelFaceChart M .horizontalDeck p = trueLabelFaceChart M (foldFaces i) p') : False := by
  fin_cases i
  · exact faceChart_neck_ne_neck_of_ne H M (Or.inl rfl) (by simp [IsSecondFoldFace]) (by decide) hp'.1 hp he.symm
  · exact faceChart_neck_ne_neck_of_ne H M (Or.inr (Or.inl rfl)) (by simp [IsSecondFoldFace]) (by decide) hp'.1 hp he.symm
  · exact faceChart_neck_ne_neck_of_ne H M (Or.inr (Or.inr rfl)) (by simp [IsSecondFoldFace]) (by decide) hp'.1 hp he.symm
  · exact faceChart_neck_ne_torusEnd_of_neighborOffset_eq_zero H M hp hp'.1 hp'.2.2 he

lemma foldCutoffPosImage_union_image_neckRegion_eq_diff (H : FoldTransferHypotheses g) (M : QuotientModel g C X) :
    M.foldCutoffPosImage ∪ trueLabelFaceChart M .horizontalDeck '' g.neckRegion .horizontalDeck = M.middleImageOffFoldAxis \ ⋃ i, trueLabelFaceChart M (foldFaces i) '' foldZeroLoci g i := by
  ext x
  constructor
  · rintro (hx | ⟨p, hp, rfl⟩)
    · refine ⟨foldCutoffPosImage_subset_middleImageOffFoldAxis M hx, fun h => ?_⟩
      obtain ⟨i, p', hp', rfl⟩ := mem_iUnion.1 h
      exact trueLabelFaceChart_notMem_foldCutoffPosImage_of_mem_foldZeroLoci H M i hp' hx
    · refine ⟨image_neckRegion_subset_middleImageOffFoldAxis H M ⟨p, hp, rfl⟩, fun h => ?_⟩
      obtain ⟨i, p', hp', he⟩ := mem_iUnion.1 h
      exact trueLabelFaceChart_ne_of_mem_neckRegion_of_mem_foldZeroLoci H M i hp hp' he.symm
  · rintro ⟨hx, hn⟩
    by_cases hf : x ∈ M.foldCutoffPosImage
    · exact Or.inl hf
    rcases mem_image_foldZeroLoci_of_mem_middleImage H M hx hf with h | ⟨p, hp, rfl⟩
    · exact absurd h hn
    · exact Or.inr ⟨p, hp.1, rfl⟩

lemma foldCutoffPosImage_eq_diff_image_horizontalDeckNeckZeroLocus (H : FoldTransferHypotheses g) (M : QuotientModel g C X) :
    M.foldCutoffPosImage = (M.foldCutoffPosImage ∪ trueLabelFaceChart M .horizontalDeck '' g.neckRegion .horizontalDeck) \ ⋃ _i : Unit, trueLabelFaceChart M .horizontalDeck '' horizontalDeckNeckZeroLocus g := by
  ext x
  constructor
  · intro hx
    refine ⟨Or.inl hx, fun h => ?_⟩
    obtain ⟨-, p, hp, rfl⟩ := mem_iUnion.1 h
    exact trueLabelFaceChart_notMem_foldCutoffPosImage_of_mem_neckZeroLocus H M hp hx
  · rintro ⟨hx | ⟨p, hp, rfl⟩, hn⟩
    · exact hx
    by_contra hf
    rcases mem_image_foldZeroLoci_of_mem_middleImage H M (image_neckRegion_subset_middleImageOffFoldAxis H M ⟨p, hp, rfl⟩) hf with h | h
    · obtain ⟨i, p', hp', he⟩ := mem_iUnion.1 h
      exact trueLabelFaceChart_ne_of_mem_neckRegion_of_mem_foldZeroLoci H M i hp hp' he.symm
    · exact hn (mem_iUnion.2 ⟨(), h⟩)

end

end FoldTransfer
end MonopoleEquations.BubbleGluing
