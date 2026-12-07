import MonopoleEquations.QuotientGluingModel.FoldTransferHypotheses
open scoped Manifold ContDiff Topology
open Set Metric FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace FoldTransfer
open FaceFold

variable {g : GluingData}

lemma eq_of_normalizedTubeChart_eq (H : FoldTransferHypotheses g) {D : TubeFace} {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) (hp' : p' ∈ g.normalizedTubeDomain D)
    (he : g.normalizedTubeChart D p = g.normalizedTubeChart D p') : p = p' :=
  H.normalizedTubeChartProperties.injOn_normalizedTubeChart D hp hp' he

lemma mem_tubeStrip_and_middleDomain_of_mem_neckRegion (H : FoldTransferHypotheses g) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.neckRegion D) :
    p ∈ g.tubeStrip D 1 ∧ g.normalizedTubeChart D p ∈ g.middleDomain :=
  ⟨(H.forall_face_nonFold D).1.2.2.1 hp, (mem_middleDomain_of_mem_tubeStrip H.middleDomainProperties ((H.forall_face_nonFold D).1.2.2.1 hp)).2⟩

lemma abs_scaledLogNorm_lt_one_of_mem_neckRegion {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.neckRegion D) : |g.scaledLogNorm p.1| < 1 :=
  abs_lt.mpr ⟨(bounds_of_mem_neckRegion hp).2.1, (bounds_of_mem_neckRegion hp).2.2.1⟩

lemma mem_tubeStrip_and_middleDomain_of_mem_torusEnd (H : FoldTransferHypotheses g) {p : ComplexTwoSpace} (hp : p ∈ g.torusEndNeighborhood .horizontalDeck 0) :
    p ∈ g.tubeStrip .horizontalDeck 1 ∧ g.normalizedTubeChart .horizontalDeck p ∈ g.middleDomain :=
  ⟨(bounds_of_mem_torusEndNeighborhood H hp).1, (mem_middleDomain_of_mem_tubeStrip H.middleDomainProperties (bounds_of_mem_torusEndNeighborhood H hp).1).2⟩

lemma not_pairGluingSymm_of_pairGluingCutoff_pos (H : FoldTransferHypotheses g) {a b : LabeledPiece × ComplexTwoSpace} (h : g.PairGluingSymm a b) (ha : 0 < g.pairGluingCutoff a)
    (hb : 0 < g.pairGluingCutoff b) : False := by
  have := (H.pairGluing_isFoldingInvolution.mem_height_of_fold a b h).2.2.2; linarith

lemma eq_or_pairGluingSymm_of_pieceMap_eq {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] (H : FoldTransferHypotheses g)
    (M : QuotientModel g C X) {u v : ComplexTwoSpace} (hu : u ∈ g.middleDomain) (hv : v ∈ g.middleDomain) (hpu : 0 < g.horizontalMinLogRadius u)
    (hpv : 0 < g.horizontalMinLogRadius v) (he : M.pieceMap (.middle, true) u = M.pieceMap (.middle, true) v) :
    u = v ∨ g.PairGluingSymm ((.middle, true), u) ((.middle, true), v) := by
  have hR := (pieceMap_eq_iff_relAfterFolds H M (a := ((.middle, true), u)) (b := ((.middle, true), v)) ⟨rfl, hu⟩ ⟨rfl, hv⟩).1 he
  have h1 := relAfterWalls_of_relAfterFolds_of_pos H hR ⟨rfl, hu⟩ rfl hpu hpv
  rcases (H.relClassDescription.relAfterWalls_iff _ _).1 h1 with ⟨-, h⟩ | h
  · left; exact congrArg Prod.snd h
  · right; exact h

lemma exists_verticalGluingMap_of_pairGluingSymm (H : FoldTransferHypotheses g) {a b : LabeledPiece × ComplexTwoSpace} (h : g.PairGluingSymm a b) (hl : b.1.2 = a.1.2) :
    ∃ q ∈ g.tubeStrip .verticalInvDeck 1, verticalGluingMap q ∈ g.tubeStrip .vertical 1 ∧ g.scaledLogNorm (verticalGluingMap q).1 = -g.scaledLogNorm q.1 ∧
      ((g.normalizedTubeChart .verticalInvDeck q = a.2 ∧ g.normalizedTubeChart .vertical (verticalGluingMap q) = b.2) ∨
       (g.normalizedTubeChart .verticalInvDeck q = b.2 ∧ g.normalizedTubeChart .vertical (verticalGluingMap q) = a.2)) := by
  rcases h with (h | h) | (h | h)
  · have : b.1.2 = xor a.1.2 true := h.2.2.1
    rw [hl] at this; cases a.1.2 <;> simp at this
  · obtain ⟨q, hq, e1, e2, hq', hlq, -⟩ := PairGluingFold.exists_mem_tubeStrip_of_tubeGluing H.middleDomainProperties H.verticalGluingMap_isStripGluingMap h
    exact ⟨q, hq, hq', hlq, Or.inl ⟨e1, e2⟩⟩
  · have : a.1.2 = xor b.1.2 true := h.2.2.1
    rw [hl] at this; cases a.1.2 <;> simp at this
  · obtain ⟨q, hq, e1, e2, hq', hlq, -⟩ := PairGluingFold.exists_mem_tubeStrip_of_tubeGluing H.middleDomainProperties H.verticalGluingMap_isStripGluingMap h
    exact ⟨q, hq, hq', hlq, Or.inr ⟨e1, e2⟩⟩

lemma scaledLogNorm_eq_neighborOffset_of_tubeChart_eq (H : FoldTransferHypotheses g) {F : TubeFace} {j : Fin 3} (hj : neighbor .horizontalDeck j = F) {p q : ComplexTwoSpace}
    (hp : p ∈ g.normalizedTubeDomain .horizontalDeck) (hq : q ∈ g.normalizedTubeDomain F) (he : g.normalizedTubeChart F q = g.normalizedTubeChart .horizontalDeck p) :
    g.scaledLogNorm q.1 = g.neighborOffset .horizontalDeck j p.2 := by
  obtain ⟨j', hj', hl, -⟩ := H.tubeNeighborProperties.neighbor_of_normalizedTubeChart_eq .horizontalDeck F (by subst hj; exact (neighbor_ne _ _).symm)
    p hp q hq he.symm
  have := neighbor_injective _ _ _ (hj.trans hj')
  subst this; rw [hl, neighborLogRadius_horizontalDeck]

def IsFoldFace (D : TubeFace) : Prop := D = .verticalDeck ∨ D = .verticalInv ∨ D = .horizontalNeg

lemma IsFoldFace.isSecondFoldFace {D : TubeFace} (h : IsFoldFace D) : IsSecondFoldFace D := by
  rcases h with rfl | rfl | rfl <;> simp [IsSecondFoldFace]

lemma normalizedTubeChart_neck_ne_of_ne (H : FoldTransferHypotheses g) {D D' : TubeFace} (hD : IsFoldFace D) (hD' : D' ≠ .horizontal ∧ D' ≠ .horizontalNegDeck)
    (hne : D ≠ D') {p q : ComplexTwoSpace} (hp : p ∈ g.neckRegion D) (hq : q ∈ g.normalizedTubeDomain D') (hl : |g.scaledLogNorm q.1| < 1)
    (he : g.normalizedTubeChart D p = g.normalizedTubeChart D' q) : False := by
  obtain ⟨j, hj, hJ, -⟩ := exists_torusEnd_of_normalizedTubeChart_eq H hne (mem_tubeStrip_and_middleDomain_of_mem_neckRegion H hp).1 (bounds_of_mem_neckRegion hp).1 hq he (abs_scaledLogNorm_lt_one_of_mem_neckRegion hp) hl
  subst hj
  rcases hD with rfl | rfl | rfl <;> fin_cases j <;> simp_all [isTorusEnd, neighbor]

lemma eq_of_pieceMap_eq_of_mem_neckRegion {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] (H : FoldTransferHypotheses g)
    (M : QuotientModel g C X) {D : TubeFace} (hD : IsSecondFoldFace D) {p p' : ComplexTwoSpace} (hp : p ∈ g.neckRegion D)
    (hp' : p' ∈ g.neckRegion D) (he : M.pieceMap (.middle, true) (g.normalizedTubeChart D p) = M.pieceMap (.middle, true) (g.normalizedTubeChart D p')) :
    p = p' := by
  obtain ⟨hd, -, -, her⟩ := bounds_of_mem_neckRegion hp
  obtain ⟨hd', -, -, her'⟩ := bounds_of_mem_neckRegion hp'
  have a := pairGluingCutoff_pos_and_minLogRadius_pos H hD hd (abs_scaledLogNorm_lt_one_of_mem_neckRegion hp) her true
  have b := pairGluingCutoff_pos_and_minLogRadius_pos H hD hd' (abs_scaledLogNorm_lt_one_of_mem_neckRegion hp') her' true
  rcases eq_or_pairGluingSymm_of_pieceMap_eq H M (mem_tubeStrip_and_middleDomain_of_mem_neckRegion H hp).2 (mem_tubeStrip_and_middleDomain_of_mem_neckRegion H hp').2 a.2 b.2 he with h | h
  · exact eq_of_normalizedTubeChart_eq H hd hd' h
  · exact (not_pairGluingSymm_of_pairGluingCutoff_pos H h a.1 b.1).elim

lemma tubeChart_verticalInvDeck_ne_of_mem_torusEnd (H : FoldTransferHypotheses g) {p q : ComplexTwoSpace} (hp : p ∈ g.torusEndNeighborhood .horizontalDeck 0) (hq : q ∈ g.tubeStrip .verticalInvDeck 1)
    (he : g.normalizedTubeChart .verticalInvDeck q = g.normalizedTubeChart .horizontalDeck p) : False := by
  have := scaledLogNorm_eq_neighborOffset_of_tubeChart_eq H (j := 1) rfl hp.1 (mem_middleDomain_of_mem_tubeStrip H.middleDomainProperties hq).1 he
  have h1 := (bounds_of_mem_torusEndNeighborhood H hp).2.2.2.2.1
  have h2 := scaledLogNorm_lt_one_of_mem_tubeStrip hq
  linarith

lemma eq_of_pieceMap_eq_of_mem_torusEnd {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] (H : FoldTransferHypotheses g)
    (M : QuotientModel g C X) {p p' : ComplexTwoSpace} (hp : p ∈ g.torusEndNeighborhood .horizontalDeck 0) (hp' : p' ∈ g.torusEndNeighborhood .horizontalDeck 0)
    (he : M.pieceMap (.middle, true) (g.normalizedTubeChart .horizontalDeck p) = M.pieceMap (.middle, true) (g.normalizedTubeChart .horizontalDeck p')) : p = p' := by
  rcases eq_or_pairGluingSymm_of_pieceMap_eq H M (mem_tubeStrip_and_middleDomain_of_mem_torusEnd H hp).2 (mem_tubeStrip_and_middleDomain_of_mem_torusEnd H hp').2 (horizontalMinLogRadius_pos_of_mem_torusEnd H hp) (horizontalMinLogRadius_pos_of_mem_torusEnd H hp')
    he with h | h
  · exact eq_of_normalizedTubeChart_eq H hp.1 hp'.1 h
  · obtain ⟨q, hq, -, -, (⟨e1, -⟩ | ⟨e1, -⟩)⟩ := exists_verticalGluingMap_of_pairGluingSymm H h rfl
    · exact (tubeChart_verticalInvDeck_ne_of_mem_torusEnd H hp hq e1).elim
    · exact (tubeChart_verticalInvDeck_ne_of_mem_torusEnd H hp' hq e1).elim

end FoldTransfer
end MonopoleEquations.BubbleGluing
