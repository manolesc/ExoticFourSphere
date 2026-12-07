import MonopoleEquations.QuotientGluingModel.NeckPieceMapInjective
open scoped Manifold ContDiff Topology
open Set Metric FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace FoldTransfer
open FaceFold

variable {g : GluingData}

def foldFaces : Fin 4 → TubeFace := ![.verticalDeck, .verticalInv, .horizontalNeg, .horizontalDeck]
def foldRegions (g : GluingData) : Fin 4 → Set ComplexTwoSpace := ![g.neckRegion .verticalDeck, g.neckRegion .verticalInv, g.neckRegion .horizontalNeg, g.torusEndNeighborhood .horizontalDeck 0]
def foldZeroLoci (g : GluingData) : Fin 4 → Set ComplexTwoSpace := ![g.neckRegion .verticalDeck ∩ {p | g.scaledLogNorm p.1 = 0}, g.neckRegion .verticalInv ∩ {p | g.scaledLogNorm p.1 = 0},
  g.neckRegion .horizontalNeg ∩ {p | g.scaledLogNorm p.1 = 0}, g.torusEndNeighborhood .horizontalDeck 0 ∩ {p | g.scaledLogNorm p.1 = 0 ∧ g.neighborOffset .horizontalDeck 0 p.2 = 0}]
def horizontalDeckNeckZeroLocus (g : GluingData) : Set ComplexTwoSpace := g.neckRegion .horizontalDeck ∩ {p | g.scaledLogNorm p.1 = 0}

section
variable {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

def trueLabelFaceChart (M : QuotientModel g C X) (D : TubeFace) (p : ComplexTwoSpace) : X := M.pieceMap (.middle, true) (g.normalizedTubeChart D p)

lemma faceChart_neck_ne_neck_of_ne (H : FoldTransferHypotheses g) (M : QuotientModel g C X) {D D' : TubeFace} (hD : IsFoldFace D) (hD' : IsSecondFoldFace D')
    (hne : D ≠ D') {p p' : ComplexTwoSpace} (hp : p ∈ g.neckRegion D) (hp' : p' ∈ g.neckRegion D')
    (he : trueLabelFaceChart M D p = trueLabelFaceChart M D' p') : False := by
  obtain ⟨hd, -, -, her⟩ := bounds_of_mem_neckRegion hp
  obtain ⟨hd', -, -, her'⟩ := bounds_of_mem_neckRegion hp'
  have a := pairGluingCutoff_pos_and_minLogRadius_pos H hD.isSecondFoldFace hd (abs_scaledLogNorm_lt_one_of_mem_neckRegion hp) her true
  have b := pairGluingCutoff_pos_and_minLogRadius_pos H hD' hd' (abs_scaledLogNorm_lt_one_of_mem_neckRegion hp') her' true
  rcases eq_or_pairGluingSymm_of_pieceMap_eq H M (mem_tubeStrip_and_middleDomain_of_mem_neckRegion H hp).2 (mem_tubeStrip_and_middleDomain_of_mem_neckRegion H hp').2 a.2 b.2 he with h | h
  · have n : D' ≠ .horizontal ∧ D' ≠ .horizontalNegDeck := by
      rcases hD' with rfl | rfl | rfl | rfl <;> decide
    exact normalizedTubeChart_neck_ne_of_ne H hD n hne hp hd' (abs_scaledLogNorm_lt_one_of_mem_neckRegion hp') h
  · exact not_pairGluingSymm_of_pairGluingCutoff_pos H h a.1 b.1

lemma faceChart_neck_ne_torusEnd_of_isFoldFace (H : FoldTransferHypotheses g) (M : QuotientModel g C X) {D : TubeFace} (hD : IsFoldFace D) {p p' : ComplexTwoSpace}
    (hp : p ∈ g.neckRegion D) (hp' : p' ∈ g.torusEndNeighborhood .horizontalDeck 0) (he : trueLabelFaceChart M D p = trueLabelFaceChart M .horizontalDeck p') : False := by
  obtain ⟨hd, -, -, her⟩ := bounds_of_mem_neckRegion hp
  have a := pairGluingCutoff_pos_and_minLogRadius_pos H hD.isSecondFoldFace hd (abs_scaledLogNorm_lt_one_of_mem_neckRegion hp) her true
  have hne : D ≠ .horizontalDeck := by rcases hD with rfl | rfl | rfl <;> decide
  rcases eq_or_pairGluingSymm_of_pieceMap_eq H M (mem_tubeStrip_and_middleDomain_of_mem_neckRegion H hp).2 (mem_tubeStrip_and_middleDomain_of_mem_torusEnd H hp').2 a.2 (horizontalMinLogRadius_pos_of_mem_torusEnd H hp') he with h | h
  · exact normalizedTubeChart_neck_ne_of_ne H hD (by decide) hne hp hp'.1 hp'.2.1 h
  · obtain ⟨q, hq, -, -, (⟨e1, -⟩ | ⟨e1, -⟩)⟩ := exists_verticalGluingMap_of_pairGluingSymm H h rfl
    · have hne' : D ≠ .verticalInvDeck := by rcases hD with rfl | rfl | rfl <;> decide
      exact normalizedTubeChart_neck_ne_of_ne H hD (by decide) hne' hp (mem_middleDomain_of_mem_tubeStrip H.middleDomainProperties hq).1
        (abs_lt.mpr ⟨neg_one_lt_scaledLogNorm_of_mem_tubeStrip hq, scaledLogNorm_lt_one_of_mem_tubeStrip hq⟩) e1.symm
    · exact tubeChart_verticalInvDeck_ne_of_mem_torusEnd H hp' hq e1

lemma disjoint_image_faceChart_of_forall_ne (M : QuotientModel g C X) {A B : Set ComplexTwoSpace} {D D' : TubeFace}
    (h : ∀ p ∈ A, ∀ p' ∈ B, trueLabelFaceChart M D p = trueLabelFaceChart M D' p' → False) :
    Disjoint (trueLabelFaceChart M D '' A) (trueLabelFaceChart M D' '' B) := by
  rw [Set.disjoint_left]
  rintro x ⟨p, hp, rfl⟩ ⟨p', hp', he⟩
  exact h p hp p' hp' he.symm

lemma disjoint_image_foldRegions (H : FoldTransferHypotheses g) (M : QuotientModel g C X) (i j : Fin 4) (hij : i ≠ j) :
    Disjoint (trueLabelFaceChart M (foldFaces i) '' foldRegions g i) (trueLabelFaceChart M (foldFaces j) '' foldRegions g j) := by
  fin_cases i <;> fin_cases j <;> simp only [foldFaces, foldRegions] at hij ⊢ <;>
    first
    | exact absurd rfl hij
    | exact disjoint_image_faceChart_of_forall_ne M (fun p hp p' hp' he => faceChart_neck_ne_neck_of_ne H M (by simp [IsFoldFace]) (by simp [IsSecondFoldFace]) (by decide)
        hp hp' he)
    | exact disjoint_image_faceChart_of_forall_ne M (fun p hp p' hp' he => faceChart_neck_ne_torusEnd_of_isFoldFace H M (by simp [IsFoldFace]) hp hp' he)
    | exact disjoint_image_faceChart_of_forall_ne M (fun p hp p' hp' he => faceChart_neck_ne_torusEnd_of_isFoldFace H M (by simp [IsFoldFace]) hp' hp he.symm)

lemma faceChart_neck_ne_torusEnd_of_neighborOffset_eq_zero (H : FoldTransferHypotheses g) (M : QuotientModel g C X) {p p' : ComplexTwoSpace} (hp : p ∈ g.neckRegion .horizontalDeck)
    (hp' : p' ∈ g.torusEndNeighborhood .horizontalDeck 0) (h0 : g.neighborOffset .horizontalDeck 0 p'.2 = 0) (he : trueLabelFaceChart M .horizontalDeck p = trueLabelFaceChart M .horizontalDeck p') :
    False := by
  obtain ⟨hd, -, -, her⟩ := bounds_of_mem_neckRegion hp
  have a := pairGluingCutoff_pos_and_minLogRadius_pos H (by simp [IsSecondFoldFace]) hd (abs_scaledLogNorm_lt_one_of_mem_neckRegion hp) her true
  have e0 := her 0
  have e1 := her 1
  rw [neighborLogRadius_horizontalDeck] at e0 e1
  rcases eq_or_pairGluingSymm_of_pieceMap_eq H M (mem_tubeStrip_and_middleDomain_of_mem_neckRegion H hp).2 (mem_tubeStrip_and_middleDomain_of_mem_torusEnd H hp').2 a.2 (horizontalMinLogRadius_pos_of_mem_torusEnd H hp') he with h | h
  · have := eq_of_normalizedTubeChart_eq H hd hp'.1 h
    subst this; linarith
  · obtain ⟨q, hq, hq', hlq, (⟨e1', e2⟩ | ⟨e1', -⟩)⟩ := exists_verticalGluingMap_of_pairGluingSymm H h rfl
    · have l1 := scaledLogNorm_eq_neighborOffset_of_tubeChart_eq H (j := 1) rfl hd (mem_middleDomain_of_mem_tubeStrip H.middleDomainProperties hq).1 e1'
      have l0 := scaledLogNorm_eq_neighborOffset_of_tubeChart_eq H (j := 0) rfl hp'.1 (mem_middleDomain_of_mem_tubeStrip H.middleDomainProperties hq').1 e2
      rw [h0, hlq] at l0
      linarith
    · exact tubeChart_verticalInvDeck_ne_of_mem_torusEnd H hp' hq e1'

end

lemma exists_tubeStrip_of_foldCutoff_eq_zero (H : FoldTransferHypotheses g) {c : LabeledPiece × ComplexTwoSpace} (hc : g.IsMiddlePoint c) (h : g.foldCutoff c = 0) :
    ∃ D, IsSecondFoldFace D ∧ ∃ p ∈ g.tubeStrip D 1, g.normalizedTubeChart D p = c.2 ∧ g.scaledLogNorm p.1 = 0 := by
  have key : ∀ D, IsSecondFoldFace D → g.truncLogRadius D 1 c.2 = 0 →
      ∃ D, IsSecondFoldFace D ∧ ∃ p ∈ g.tubeStrip D 1, g.normalizedTubeChart D p = c.2 ∧ g.scaledLogNorm p.1 = 0 := by
    intro D hD h0
    obtain ⟨p, hp, hpe⟩ := exists_mem_tubeStrip_of_truncLogRadius_lt_one H.normalizedTubeChartProperties H.middleDomainProperties hc.2 (by rw [h0]; norm_num)
    refine ⟨D, hD, p, hp, hpe, ?_⟩
    rw [← hpe, truncLogRadius_self_normalizedTubeChart H.normalizedTubeChartProperties (mem_middleDomain_of_mem_tubeStrip H.middleDomainProperties hp).1] at h0
    rcases min_choice (g.scaledLogNorm p.1) 1 with h' | h'
    · rwa [h'] at h0
    · rw [h'] at h0; norm_num at h0
  rw [foldCutoff_of_middle hc.1] at h
  rcases min_choice (min (g.truncLogRadius .verticalDeck 1 c.2) (g.truncLogRadius .verticalInv 1 c.2))
    (min (g.truncLogRadius .horizontalNeg 1 c.2) (g.truncLogRadius .horizontalDeck 1 c.2)) with h1 | h1 <;> rw [h1] at h
  · rcases min_choice (g.truncLogRadius .verticalDeck 1 c.2) (g.truncLogRadius .verticalInv 1 c.2) with h2 | h2 <;> rw [h2] at h
    · exact key _ (by simp [IsSecondFoldFace]) h
    · exact key _ (by simp [IsSecondFoldFace]) h
  · rcases min_choice (g.truncLogRadius .horizontalNeg 1 c.2) (g.truncLogRadius .horizontalDeck 1 c.2) with h2 | h2 <;> rw [h2] at h
    · exact key _ (by simp [IsSecondFoldFace]) h
    · exact key _ (by simp [IsSecondFoldFace]) h

lemma relAfterWalls_refl (H : FoldTransferHypotheses g) {b : LabeledPiece × ComplexTwoSpace} (hb : g.IsMiddlePoint b) : g.RelAfterWalls b b :=
  (H.relClassDescription.relAfterWalls_iff b b).2 (Or.inl ⟨mem_pieceDomain_of_mem_middleDomain hb.1 hb.2, rfl⟩)

section
variable {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

lemma exists_trueLabelFaceChart_eq_pieceMap (H : FoldTransferHypotheses g) (M : QuotientModel g C X) {D : TubeFace} (hD : IsSecondFoldFace D) {b : LabeledPiece × ComplexTwoSpace}
    (hb : g.IsMiddlePoint b) {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1) (hpe : g.normalizedTubeChart D p = b.2) (hl : g.scaledLogNorm p.1 = 0) :
    ∃ p' ∈ g.tubeStrip D 1, g.scaledLogNorm p'.1 = 0 ∧ M.pieceMap b.1 b.2 = trueLabelFaceChart M D p' ∧
      g.horizontalMinLogRadius (g.normalizedTubeChart D p') = g.horizontalMinLogRadius b.2 ∧ g.sectorCutoff ((.middle, true), g.normalizedTubeChart D p') = g.sectorCutoff b := by
  obtain ⟨⟨c, l⟩, u⟩ := b
  obtain ⟨hc, hu⟩ := hb
  simp only at hc hu hpe
  subst hc hpe
  cases l
  · obtain ⟨W, hF, hG⟩ := H.exists_good_foldChart_of_face D hD
    obtain ⟨p', hp', hW⟩ := hG.exists_rel_of_mem_strip p hp
    have hgl := tubeGluing_of_mem_tubeStrip H.middleDomainProperties (a := ((.middle, false), g.normalizedTubeChart D p)) rfl hu hp rfl hp' hW
    have hP : g.FoldGluing ((.middle, false), g.normalizedTubeChart D p) ((.middle, true), g.normalizedTubeChart D p') :=
      foldGluing_iff.2 ⟨D, W, hF, hgl⟩
    obtain ⟨-, -, -, hM', -⟩ := middle_and_label_flip_of_foldGluing hP
    have hR : g.RelAfterFolds ((.middle, false), g.normalizedTubeChart D p) ((.middle, true), g.normalizedTubeChart D p') :=
      Or.inr ⟨_, _, relAfterWalls_refl H ⟨rfl, hu⟩, hP, relAfterWalls_refl H ⟨rfl, hM'⟩⟩
    refine ⟨p', hp', by rw [hG.scaledLogNorm_fst_eq_neg_of_rel p hp p' hW, hl]; simp, ?_, (H.relClassDescription.horizontalMinLogRadius_eq_of_foldGluing _ _ hP).symm,
      (H.relClassDescription.cutoffs_eq_of_relAfterFolds _ _ ⟨rfl, hu⟩ hR).2.2.symm⟩
    exact (pieceMap_eq_iff_relAfterFolds H M (a := ((.middle, false), g.normalizedTubeChart D p)) (b := ((.middle, true), g.normalizedTubeChart D p'))
      ⟨rfl, hu⟩ ⟨rfl, hM'⟩).2 hR
  · exact ⟨p, hp, hl, rfl, rfl, rfl⟩

end

lemma mem_neckRegion_of_isFoldFace (H : FoldTransferHypotheses g) {D : TubeFace} (hD : IsFoldFace D) {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1)
    (hl : g.scaledLogNorm p.1 = 0) (hW : 0 < g.horizontalMinLogRadius (g.normalizedTubeChart D p)) (h3 : 0 < g.sectorCutoff ((.middle, true), g.normalizedTubeChart D p)) :
    p ∈ g.neckRegion D := by
  have hd := (mem_middleDomain_of_mem_tubeStrip H.middleDomainProperties hp).1
  have hT := (H.relClassDescription.sectorCutoff_tubeChart_pos_iff true D p hp).1 h3
  have h0 : |g.scaledLogNorm p.1| < 1 := by rw [hl]; norm_num
  refine ⟨hd, ⟨by rw [hl]; norm_num, by rw [hl]; norm_num⟩, fun j => ?_⟩
  have hgt := (hp.2.2.2.2.2 j).1
  have hgt_neg_hundred := neg_hundred_lt_of_neg_one_lt_neighborLogRadius D j h0 hgt
  by_cases hJ : isTorusEnd D j = true
  · have hn : neighbor D j = .horizontal ∨ neighbor D j = .horizontalNegDeck := by
      rcases hD with rfl | rfl | rfl <;> fin_cases j <;> simp_all [isTorusEnd, neighbor]
    have hpos : 0 < g.truncLogRadius (neighbor D j) 1 (g.normalizedTubeChart D p) := by
      unfold GluingData.horizontalMinLogRadius at hW
      rcases hn with h | h <;> rw [h]
      · exact (lt_min_iff.mp hW).1
      · exact (lt_min_iff.mp hW).2
    rw [truncLogRadius_neighbor_normalizedTubeChart H.normalizedTubeChartProperties H.tubeNeighborProperties j hd (fun hb => one_le_neighborLogRadius D j h0 hb)] at hpos
    exact ⟨(lt_min_iff.mp hpos).1, hgt_neg_hundred, fun h => absurd h (by simp [hJ])⟩
  · rw [Bool.not_eq_true] at hJ
    have h35 := hT j hJ
    refine ⟨?_, hgt_neg_hundred, fun _ => h35⟩
    by_contra hle; rw [not_lt] at hle
    have := norm_logCellCoords_le_of_not_isTorusEnd D j hJ h0 (abs_lt.mpr ⟨hgt, by linarith⟩)
    linarith

lemma mem_neckRegion_horizontalDeck_of_neighborOffset_pos (H : FoldTransferHypotheses g) {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip .horizontalDeck 1) (hl : g.scaledLogNorm p.1 = 0)
    (her : ∀ j, 0 < g.neighborOffset .horizontalDeck j p.2) : p ∈ g.neckRegion .horizontalDeck :=
  ⟨(mem_middleDomain_of_mem_tubeStrip H.middleDomainProperties hp).1, ⟨by rw [hl]; norm_num, by rw [hl]; norm_num⟩, fun j =>
    ⟨by rw [neighborLogRadius_horizontalDeck]; exact her j, by linarith [her j], fun h => absurd h (by fin_cases j <;> decide)⟩⟩

end FoldTransfer
end MonopoleEquations.BubbleGluing
