import MonopoleEquations.QuotientGluingModel.FibrePushAndNeckRegions
import MonopoleEquations.QuotientGluingModel.PairGluingFolding
import MonopoleEquations.QuotientGluingModel.FaceFoldIsFolding
open scoped Manifold ContDiff Topology
open Set Metric FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace FoldTransfer
open FaceFold

structure FoldTransferHypotheses (g : GluingData) : Prop where
  isAdmissible : g.IsAdmissible
  normalizedTubeChartProperties : g.NormalizedTubeChartProperties
  middleDomainProperties : g.MiddleDomainProperties
  tubeNeighborProperties : g.TubeNeighborProperties
  topologicalProperties : g.TopologicalProperties
  relClassDescription : g.RelClassDescription
  pairGluing_isFoldingInvolution : IsFoldingInvolution g.pieceDomain (IdentityRel g.pieceDomain) g.PairGluingSymm g.pairGluingCutoff
  foldGluing_isFoldingInvolution : IsFoldingInvolution g.pieceDomain g.RelAfterWalls g.FoldGluing g.foldCutoff
  horizontalGluingMap_isStripGluingMap : g.IsStripGluingMap .horizontal .horizontalNegDeck horizontalGluingMap
  verticalGluingMap_isStripGluingMap : g.IsStripGluingMap .verticalInvDeck .vertical verticalGluingMap
  exists_good_foldChart_of_face : ∀ D, IsSecondFoldFace D → ∃ W, IsFaceFold g D W ∧ IsStripFoldRel g D W
  forall_face_nonFold : ∀ D : TubeFace,
    (IsRotationInvariant (g.neckRegion D) ∧ IsOpen (g.neckRegion D) ∧ g.neckRegion D ⊆ g.tubeStrip D 1 ∧
      HasFiniteHomology ↥(g.neckRegion D \ {p | g.scaledLogNorm p.1 = 0})) ∧
    ∀ j, isTorusEnd D j = true → IsRotationInvariant (g.torusEndNeighborhood D j) ∧ IsOpen (g.torusEndNeighborhood D j) ∧ g.torusEndNeighborhood D j ⊆ g.tubeStrip D 1 ∧
      HasFiniteHomology ↥(g.torusEndNeighborhood D j \ {p | g.scaledLogNorm p.1 = 0 ∧ g.neighborOffset D j p.2 = 0})

variable {g : GluingData}

lemma neighborLogRadius_horizontalDeck (j : Fin 3) (ρ e : ℝ) : neighborLogRadius .horizontalDeck j ρ e = e := rfl

lemma one_le_neighborLogRadius (D : TubeFace) (j : Fin 3) {ρ e : ℝ} (hρ : |ρ| < 1) (he : 100 ≤ e) :
    1 ≤ neighborLogRadius D j ρ e := by
  obtain ⟨a1, a2⟩ := abs_lt.mp hρ
  cases D <;> fin_cases j <;> simp [neighborLogRadius] <;> linarith

lemma neg_hundred_lt_of_neg_one_lt_neighborLogRadius (D : TubeFace) (j : Fin 3) {ρ e : ℝ} (hρ : |ρ| < 1) (h : -1 < neighborLogRadius D j ρ e) :
    -100 < e := by
  obtain ⟨a1, a2⟩ := abs_lt.mp hρ
  cases D <;> fin_cases j <;> simp [neighborLogRadius] at h <;> linarith

lemma norm_logCellCoords_le_of_not_isTorusEnd (D : TubeFace) (j : Fin 3) (hJ : isTorusEnd D j = false) {ρ e : ℝ} (h1 : |ρ| < 1)
    (h2 : |neighborLogRadius D j ρ e| < 1) : ‖logCellCoords D j ρ e‖ ≤ 30 := by
  obtain ⟨a1, a2⟩ := abs_lt.mp h1
  obtain ⟨b1, b2⟩ := abs_lt.mp h2
  cases D <;> fin_cases j <;> simp [isTorusEnd] at hJ <;> simp [neighborLogRadius] at b1 b2 <;> simp only [logCellCoords] <;>
    simp <;> refine ⟨?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

def labelXorNegativeSign (g : GluingData) (a : LabeledPiece × ComplexTwoSpace) : Bool := xor a.1.2 (decide (g.horizontalMinLogRadius a.2 < 0))

lemma middle_and_label_flip_of_foldGluing {a b : LabeledPiece × ComplexTwoSpace} (h : g.FoldGluing a b) :
    a.1.1 = .middle ∧ b.1.1 = .middle ∧ a.2 ∈ g.middleDomain ∧ b.2 ∈ g.middleDomain ∧ b.1.2 = !a.1.2 := by
  rw [foldGluing_iff] at h
  obtain ⟨D, W, -, ha1, hb1, hb2, haM, hbM, -⟩ := h
  exact ⟨ha1, hb1, haM, hbM, by rw [hb2]; simp⟩

lemma relAfterFolds_of_relAfterWalls {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterWalls a b) : g.RelAfterFolds a b := Or.inl h

lemma relAfterWalls_of_pairGluingSymm (H : FoldTransferHypotheses g) {a b : LabeledPiece × ComplexTwoSpace} (h : g.PairGluingSymm a b) : g.RelAfterWalls a b :=
  (H.relClassDescription.relAfterWalls_iff a b).2 (Or.inr h)

lemma neg_one_lt_horizontalMinLogRadius (H : FoldTransferHypotheses g) {u : ComplexTwoSpace} (hu : u ∈ g.middleDomain) : -1 < g.horizontalMinLogRadius u := by
  unfold GluingData.horizontalMinLogRadius
  exact lt_min (neg_one_lt_truncLogRadius H.normalizedTubeChartProperties hu _) (neg_one_lt_truncLogRadius H.normalizedTubeChartProperties hu _)

lemma horizontalMinLogRadius_eq_neg_of_horizontalGluing (H : FoldTransferHypotheses g) {a b : LabeledPiece × ComplexTwoSpace}
    (h : g.TubeGluing .horizontal .horizontalNegDeck true (fun p p' => p' = horizontalGluingMap p) a b) : g.horizontalMinLogRadius b.2 = -g.horizontalMinLogRadius a.2 := by
  obtain ⟨p, hp, e1, e2, hq, hl, -⟩ := PairGluingFold.exists_mem_tubeStrip_of_tubeGluing H.middleDomainProperties H.horizontalGluingMap_isStripGluingMap h
  have hlt := scaledLogNorm_lt_one_of_mem_tubeStrip hp
  have hgt := neg_one_lt_scaledLogNorm_of_mem_tubeStrip hp
  have hd := (mem_middleDomain_of_mem_tubeStrip H.middleDomainProperties hp).1
  have hd' := (mem_middleDomain_of_mem_tubeStrip H.middleDomainProperties hq).1
  unfold GluingData.horizontalMinLogRadius
  rw [← e1, ← e2, truncLogRadius_self_normalizedTubeChart H.normalizedTubeChartProperties hd, truncLogRadius_eq_one_of_ne_neighbor H.normalizedTubeChartProperties H.tubeNeighborProperties (D' := .horizontalNegDeck) (by decide) (by decide) hd,
    truncLogRadius_self_normalizedTubeChart H.normalizedTubeChartProperties hd', truncLogRadius_eq_one_of_ne_neighbor H.normalizedTubeChartProperties H.tubeNeighborProperties (D' := .horizontal) (by decide) (by decide) hd', hl]
  simp only [min_def]; split_ifs <;> linarith

lemma horizontalMinLogRadius_eq_one_of_verticalGluing (H : FoldTransferHypotheses g) {a b : LabeledPiece × ComplexTwoSpace}
    (h : g.TubeGluing .verticalInvDeck .vertical false (fun p p' => p' = verticalGluingMap p) a b) :
    g.horizontalMinLogRadius a.2 = 1 ∧ g.horizontalMinLogRadius b.2 = 1 := by
  obtain ⟨p, hp, e1, e2, hq, hl, ha1, hb1, -, haM, hbM⟩ := PairGluingFold.exists_mem_tubeStrip_of_tubeGluing H.middleDomainProperties H.verticalGluingMap_isStripGluingMap h
  have hd := (mem_middleDomain_of_mem_tubeStrip H.middleDomainProperties hp).1
  have ha : g.horizontalMinLogRadius a.2 = 1 := by
    unfold GluingData.horizontalMinLogRadius
    rw [← e1, truncLogRadius_eq_one_of_ne_neighbor H.normalizedTubeChartProperties H.tubeNeighborProperties (D' := .horizontal) (by decide) (by decide) hd,
      truncLogRadius_eq_one_of_ne_neighbor H.normalizedTubeChartProperties H.tubeNeighborProperties (D' := .horizontalNegDeck) (by decide) (by decide) hd, min_self]
  refine ⟨ha, ?_⟩
  have hR : g.RelAfterFolds a b := relAfterFolds_of_relAfterWalls (relAfterWalls_of_pairGluingSymm H (Or.inl (Or.inr h)))
  have hi := (H.relClassDescription.cutoffs_eq_of_relAfterFolds a b ⟨ha1, haM⟩ hR).1
  rw [ha, abs_one] at hi
  have hg := neg_one_lt_horizontalMinLogRadius H hbM
  rcases abs_eq (zero_le_one) |>.mp hi.symm with h | h
  · exact h
  · linarith

lemma xor_decide_lt_zero_eq_of_flip_neg {l l' : Bool} {x y : ℝ} (hl : l' = xor l true) (hy : y = -x) (hx : x ≠ 0) :
    xor l' (decide (y < 0)) = xor l (decide (x < 0)) := by
  subst hl hy
  rcases lt_or_gt_of_ne hx with h | h
  · have h1 : ¬ (-x < 0) := by linarith
    simp [h, h1]
  · have h1 : -x < 0 := by linarith
    have h2 : ¬ (x < 0) := by linarith
    simp [h1, h2]

lemma labelXorNegativeSign_eq_of_relAfterWalls (H : FoldTransferHypotheses g) {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterWalls a b) (h0 : g.horizontalMinLogRadius a.2 ≠ 0) :
    labelXorNegativeSign g b = labelXorNegativeSign g a := by
  rcases (H.relClassDescription.relAfterWalls_iff a b).1 h with ⟨-, rfl⟩ | h
  · rfl
  rcases h with (h | h) | (h | h)
  · have e := horizontalMinLogRadius_eq_neg_of_horizontalGluing H h
    have hl : b.1.2 = xor a.1.2 true := h.2.2.1
    exact xor_decide_lt_zero_eq_of_flip_neg hl e h0
  · obtain ⟨e1, e2⟩ := horizontalMinLogRadius_eq_one_of_verticalGluing H h
    have hl : b.1.2 = xor a.1.2 false := h.2.2.1
    unfold labelXorNegativeSign; rw [hl, e1, e2]; simp
  · have e := horizontalMinLogRadius_eq_neg_of_horizontalGluing H h
    have hl : a.1.2 = xor b.1.2 true := h.2.2.1
    have h0' : g.horizontalMinLogRadius b.2 ≠ 0 := by intro h'; rw [h'] at e; exact h0 (by linarith)
    exact (xor_decide_lt_zero_eq_of_flip_neg hl e h0').symm
  · obtain ⟨e1, e2⟩ := horizontalMinLogRadius_eq_one_of_verticalGluing H h
    have hl : a.1.2 = xor b.1.2 false := h.2.2.1
    unfold labelXorNegativeSign; rw [hl, e1, e2]; simp

lemma labelXorNegativeSign_eq_not_of_foldGluing (H : FoldTransferHypotheses g) {a b : LabeledPiece × ComplexTwoSpace} (h : g.FoldGluing a b) : labelXorNegativeSign g b = !labelXorNegativeSign g a := by
  have e := H.relClassDescription.horizontalMinLogRadius_eq_of_foldGluing a b h
  obtain ⟨-, -, -, -, hl⟩ := middle_and_label_flip_of_foldGluing h
  unfold labelXorNegativeSign; rw [hl, e]; cases a.1.2 <;> simp

lemma relAfterWalls_of_relAfterFolds_of_pos (H : FoldTransferHypotheses g) {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterFolds a b) (ha : g.IsMiddlePoint a)
    (hl : b.1.2 = a.1.2) (hpa : 0 < g.horizontalMinLogRadius a.2) (hpb : 0 < g.horizontalMinLogRadius b.2) : g.RelAfterWalls a b := by
  rcases h with h | ⟨a', b', h1, h2, h3⟩
  · exact h
  exfalso
  have i1 := (H.relClassDescription.cutoffs_eq_of_relAfterFolds a a' ha (relAfterFolds_of_relAfterWalls h1)).1
  have e2 := H.relClassDescription.horizontalMinLogRadius_eq_of_foldGluing a' b' h2
  have n1 : g.horizontalMinLogRadius a'.2 ≠ 0 := by
    intro h0; rw [h0, abs_zero, abs_eq_zero] at i1; linarith
  have p1 := labelXorNegativeSign_eq_of_relAfterWalls H h1 hpa.ne'
  have p2 := labelXorNegativeSign_eq_not_of_foldGluing H h2
  have p3 := labelXorNegativeSign_eq_of_relAfterWalls H h3 (by rw [← e2]; exact n1)
  have pa : labelXorNegativeSign g a = a.1.2 := by unfold labelXorNegativeSign; simp [not_lt.mpr hpa.le]
  have pb : labelXorNegativeSign g b = b.1.2 := by unfold labelXorNegativeSign; simp [not_lt.mpr hpb.le]
  rw [p3, p2, p1, pa, hl] at pb
  cases a.1.2 <;> simp at pb

lemma truncLogRadius_pos_of_ne (H : FoldTransferHypotheses g) {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) (hl : |g.scaledLogNorm p.1| < 1)
    (her : ∀ j, 0 < neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2))
    {D' : TubeFace} (hD' : D' ≠ D) : 0 < g.truncLogRadius D' 1 (g.normalizedTubeChart D p) := by
  by_cases h : ∃ j, neighbor D j = D'
  · obtain ⟨j, hj⟩ := h
    rw [truncLogRadius_of_neighbor_eq H.normalizedTubeChartProperties H.tubeNeighborProperties hj hp rfl (fun hb => one_le_neighborLogRadius D j hl hb)]; exact lt_min (her j) one_pos
  · push Not at h
    rw [truncLogRadius_eq_one_of_ne_neighbor H.normalizedTubeChartProperties H.tubeNeighborProperties hD'.symm h hp]; exact one_pos

lemma bounds_of_mem_neckRegion {D : TubeFace} {p : ComplexTwoSpace} (hp : p ∈ g.neckRegion D) :
    p ∈ g.normalizedTubeDomain D ∧ -1 < g.scaledLogNorm p.1 ∧ g.scaledLogNorm p.1 < 1 ∧ ∀ j, 0 < neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2) :=
  ⟨hp.1, hp.2.1.1, hp.2.1.2, fun j => (hp.2.2 j).1⟩

lemma pairGluingCutoff_pos_and_minLogRadius_pos (H : FoldTransferHypotheses g) {D : TubeFace} (hD : IsSecondFoldFace D) {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D)
    (hl : |g.scaledLogNorm p.1| < 1) (her : ∀ j, 0 < neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)) (l : Bool) :
    0 < g.pairGluingCutoff ((.middle, l), g.normalizedTubeChart D p) ∧ 0 < g.horizontalMinLogRadius (g.normalizedTubeChart D p) := by
  have n14 : TubeFace.horizontal ≠ D := by rcases hD with rfl | rfl | rfl | rfl <;> decide
  have n24 : TubeFace.horizontalNegDeck ≠ D := by rcases hD with rfl | rfl | rfl | rfl <;> decide
  have n45 : TubeFace.verticalInvDeck ≠ D := by rcases hD with rfl | rfl | rfl | rfl <;> decide
  have n15 : TubeFace.vertical ≠ D := by rcases hD with rfl | rfl | rfl | rfl <;> decide
  have a := truncLogRadius_pos_of_ne H hp hl her n14
  have b := truncLogRadius_pos_of_ne H hp hl her n24
  have c := truncLogRadius_pos_of_ne H hp hl her n45
  have d := truncLogRadius_pos_of_ne H hp hl her n15
  unfold GluingData.pairGluingCutoff GluingData.horizontalMinLogRadius
  simp only [if_true]
  exact ⟨lt_min (lt_min a b) (lt_min c d), lt_min a b⟩

lemma pieceMap_eq_iff_relAfterFolds {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] (H : FoldTransferHypotheses g)
    (M : QuotientModel g C X) {a b : LabeledPiece × ComplexTwoSpace} (ha : g.IsMiddlePoint a) (hb : g.IsMiddlePoint b) :
    M.pieceMap a.1 a.2 = M.pieceMap b.1 b.2 ↔ g.RelAfterFolds a b := by
  rw [M.isQuotientPresentation.eq_iff_rel a.1 b.1 a.2 (mem_pieceDomain_of_mem_middleDomain ha.1 ha.2) b.2 (mem_pieceDomain_of_mem_middleDomain hb.1 hb.2)]
  exact H.relClassDescription.relAfterSectors_iff_relAfterFolds a b ha hb

lemma exists_torusEnd_of_normalizedTubeChart_eq (H : FoldTransferHypotheses g) {D D' : TubeFace} (hne : D ≠ D') {p p' : ComplexTwoSpace} (hp : p ∈ g.tubeStrip D 1)
    (hpd : p ∈ g.normalizedTubeDomain D) (hp' : p' ∈ g.normalizedTubeDomain D') (he : g.normalizedTubeChart D p = g.normalizedTubeChart D' p')
    (h1 : |g.scaledLogNorm p.1| < 1) (h2 : |g.scaledLogNorm p'.1| < 1) :
    ∃ j, neighbor D j = D' ∧ isTorusEnd D j = true ∧ g.scaledLogNorm p'.1 = neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2) := by
  obtain ⟨j, hj, hl, -⟩ := H.tubeNeighborProperties.neighbor_of_normalizedTubeChart_eq D D' hne p hpd p' hp' he
  refine ⟨j, hj.symm, ?_, hl⟩
  by_contra hJ
  rw [Bool.not_eq_true] at hJ
  have := (hp.2.2.2.2.2 j).2
  have hs := norm_logCellCoords_le_of_not_isTorusEnd D j hJ h1 (by rw [← hl]; exact h2)
  linarith

lemma bounds_of_mem_torusEndNeighborhood (H : FoldTransferHypotheses g) {p : ComplexTwoSpace} (hp : p ∈ g.torusEndNeighborhood .horizontalDeck 0) :
    p ∈ g.tubeStrip .horizontalDeck 1 ∧ p ∈ g.normalizedTubeDomain .horizontalDeck ∧ |g.scaledLogNorm p.1| < 1 ∧ |g.neighborOffset .horizontalDeck 0 p.2| < 1 ∧
      100 ≤ g.neighborOffset .horizontalDeck 1 p.2 ∧ 100 ≤ g.neighborOffset .horizontalDeck 2 p.2 := by
  have hs := ((H.forall_face_nonFold .horizontalDeck).2 0 rfl).2.2.1 hp
  have hd := hp.1
  have hb : |g.neighborOffset .horizontalDeck 0 p.2| < 1 := hp.2.2
  have h0 : g.neighborOffset .horizontalDeck 0 p.2 < 100 := by have := (abs_lt.mp hb).2; linarith
  refine ⟨hs, hd, hp.2.1, hb, ?_, ?_⟩
  · by_contra h; rw [not_le] at h
    exact absurd (H.normalizedTubeChartProperties.eq_of_neighborOffset_lt .horizontalDeck 0 1 p.2 hd.1 hd.2.1 h0 h) (by decide)
  · by_contra h; rw [not_le] at h
    exact absurd (H.normalizedTubeChartProperties.eq_of_neighborOffset_lt .horizontalDeck 0 2 p.2 hd.1 hd.2.1 h0 h) (by decide)

lemma horizontalMinLogRadius_pos_of_mem_torusEnd (H : FoldTransferHypotheses g) {p : ComplexTwoSpace} (hp : p ∈ g.torusEndNeighborhood .horizontalDeck 0) : 0 < g.horizontalMinLogRadius (g.normalizedTubeChart .horizontalDeck p) := by
  obtain ⟨-, hd, -, -, -, h2⟩ := bounds_of_mem_torusEndNeighborhood H hp
  unfold GluingData.horizontalMinLogRadius
  rw [truncLogRadius_of_neighbor_eq H.normalizedTubeChartProperties H.tubeNeighborProperties (j := 2) (D' := .horizontal) rfl hd (neighborLogRadius_horizontalDeck 2 _ _) (fun _ => by linarith),
    truncLogRadius_eq_one_of_ne_neighbor H.normalizedTubeChartProperties H.tubeNeighborProperties (by decide) (by decide) hd (D' := .horizontalNegDeck)]
  exact lt_min (lt_min (by linarith) one_pos) one_pos

end FoldTransfer
end MonopoleEquations.BubbleGluing
