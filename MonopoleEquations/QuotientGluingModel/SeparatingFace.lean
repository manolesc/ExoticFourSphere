import MonopoleEquations.QuotientGluingModel.FoldedFaceNeighbors
open scoped Manifold ContDiff Topology
open Set Metric FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.FoldCutoffExcision

theorem mem_pieceDomain_of_isMiddlePoint {g : GluingData} {a : LabeledPiece × ComplexTwoSpace} (h : g.IsMiddlePoint a) : a.2 ∈ g.pieceDomain a.1 := by
  obtain ⟨⟨l, b⟩, u⟩ := a
  obtain ⟨hl, hu⟩ := h
  dsimp only at hl hu
  subst hl; exact hu

theorem isMiddlePoint_of_tubeGluing {g : GluingData} {D D' : TubeFace} {f : Bool} {W : ComplexTwoSpace → ComplexTwoSpace → Prop} {a b : LabeledPiece × ComplexTwoSpace}
    (h : g.TubeGluing D D' f W a b) : g.IsMiddlePoint a ∧ g.IsMiddlePoint b :=
  ⟨⟨h.1, h.2.2.2.1⟩, ⟨h.2.1, h.2.2.2.2.1⟩⟩

theorem isMiddlePoint_of_pairGluing {g : GluingData} {a b : LabeledPiece × ComplexTwoSpace} (h : g.PairGluing a b) : g.IsMiddlePoint a ∧ g.IsMiddlePoint b := by
  rcases h with h | h <;> exact isMiddlePoint_of_tubeGluing h

theorem isMiddlePoint_of_pairGluingSymm {g : GluingData} {a b : LabeledPiece × ComplexTwoSpace} (h : g.PairGluingSymm a b) : g.IsMiddlePoint a ∧ g.IsMiddlePoint b := by
  rcases h with h | h
  · exact isMiddlePoint_of_pairGluing h
  · exact (isMiddlePoint_of_pairGluing h).symm

theorem exists_normalizedTubeChart_eq_snd_of_pairGluing {g : GluingData} {a b : LabeledPiece × ComplexTwoSpace} (h : g.PairGluing a b) :
    (∃ q ∈ g.normalizedTubeDomain .horizontalNegDeck, g.normalizedTubeChart .horizontalNegDeck q = b.2) ∨ (∃ q ∈ g.normalizedTubeDomain .vertical, g.normalizedTubeChart .vertical q = b.2) := by
  rcases h with ⟨-, -, -, -, -, p, -, q, hq, -, hqe, -⟩ | ⟨-, -, -, -, -, p, -, q, hq, -, hqe, -⟩
  · exact Or.inl ⟨q, hq, hqe⟩
  · exact Or.inr ⟨q, hq, hqe⟩

def separatingFace : Bool → TubeFace
  | true => .horizontal
  | false => .verticalInvDeck

theorem separatingFace_isHorizontalOrVerticalInvDeckFace (c : Bool) : IsHorizontalOrVerticalInvDeckFace (separatingFace c) := by cases c <;> simp [separatingFace, IsHorizontalOrVerticalInvDeckFace]

section
variable {g : GluingData} (hS : g.NormalizedTubeChartProperties) (hNb : g.TubeNeighborProperties) (hMt : g.MiddleDomainProperties)

include hNb in
theorem not_pairGluingSymm_of_normalizedTubeChart {D D' : TubeFace} (hD : IsHorizontalOrVerticalInvDeckFace D) (hD' : IsHorizontalOrVerticalInvDeckFace D') {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D)
    (hp' : p' ∈ g.normalizedTubeDomain D') {a a' : LabeledPiece × ComplexTwoSpace} (ha : a.2 = g.normalizedTubeChart D p) (ha' : a'.2 = g.normalizedTubeChart D' p') :
    ¬ g.PairGluingSymm a a' := by
  have key : ∀ {D : TubeFace} {p : ComplexTwoSpace} {x : LabeledPiece × ComplexTwoSpace}, IsHorizontalOrVerticalInvDeckFace D → p ∈ g.normalizedTubeDomain D → x.2 = g.normalizedTubeChart D p →
      ∀ y, ¬ g.PairGluing y x := by
    intro D p x hD hp hx y h
    rcases exists_normalizedTubeChart_eq_snd_of_pairGluing h with ⟨q, hq, hqe⟩ | ⟨q, hq, hqe⟩
    · exact normalizedTubeChart_ne_of_ne hNb hD (Or.inr (Or.inl rfl)) (by rcases hD with rfl | rfl <;> decide) hp hq
        (hx.symm.trans hqe.symm)
    · exact normalizedTubeChart_ne_of_ne hNb hD (Or.inr (Or.inr (Or.inr rfl))) (by rcases hD with rfl | rfl <;> decide) hp hq
        (hx.symm.trans hqe.symm)
  rintro (h | h)
  · exact key hD' hp' ha' a h
  · exact key hD hp ha a' h

include hNb in
theorem normalizedTubeChart_separatingFace_ne {c c' : Bool} (hc : c ≠ c') {p q : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain (separatingFace c))
    (hq : q ∈ g.normalizedTubeDomain (separatingFace c')) : g.normalizedTubeChart (separatingFace c) p ≠ g.normalizedTubeChart (separatingFace c') q := by
  cases c <;> cases c'
  · exact absurd rfl hc
  · exact normalizedTubeChart_ne_of_ne hNb (separatingFace_isHorizontalOrVerticalInvDeckFace false) (Or.inl rfl) (by decide) hp hq
  · exact normalizedTubeChart_ne_of_ne hNb (separatingFace_isHorizontalOrVerticalInvDeckFace true) (Or.inr (Or.inr (Or.inl rfl))) (by decide) hp hq
  · exact absurd rfl hc

theorem mem_neckRegion_iff {D : TubeFace} {p : ComplexTwoSpace} : p ∈ g.neckRegion D ↔ p ∈ g.normalizedTubeDomain D ∧ g.scaledLogNorm p.1 ∈ Ioo (-1) 1 ∧
    ∀ j, (0 < neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2) ∧ -100 < g.neighborOffset D j p.2 ∧
      (isTorusEnd D j = false → 35 < ‖logCellCoords D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)‖)) := Iff.rfl

include hS hNb in
theorem pairGluingCutoff_normalizedTubeChart_eq_zero {D : TubeFace} (hD : IsHorizontalOrVerticalInvDeckFace D) {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D)
    (her : ∀ j, 0 < neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2))
    (hl : g.scaledLogNorm p.1 = 0) (b : Bool) : g.pairGluingCutoff ((.middle, b), g.normalizedTubeChart D p) = 0 := by
  have hself : g.truncLogRadius D 1 (g.normalizedTubeChart D p) = 0 := by rw [hS.truncLogRadius_normalizedTubeChart D 1 p hp, hl]; norm_num
  have hpos : ∀ D', 0 ≤ g.truncLogRadius D' 1 (g.normalizedTubeChart D p) := fun D' => by
    by_cases h : D' = D
    · simp [h, hself]
    · exact (truncLogRadius_pos_of_neighborLogRadius_pos hS hNb hp her h).le
  rw [pairGluingCutoff_middle_eq]
  apply le_antisymm
  · rcases hD with rfl | rfl
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans hself.le)
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans hself.le)
  · exact le_min (le_min (hpos _) (hpos _)) (le_min (hpos _) (hpos _))

variable (hC : g.RelClassDescription)

include hS hNb hMt hC in
theorem isMiddlePoint_and_cutoffs_pos_of_mem_neckRegion {D : TubeFace} (hN : g.neckRegion D ⊆ g.tubeStrip D 1) (hD : IsHorizontalOrVerticalInvDeckFace D) {p : ComplexTwoSpace} (hp : p ∈ g.neckRegion D)
    (b : Bool) : g.IsMiddlePoint ((.middle, b), g.normalizedTubeChart D p) ∧ 0 < g.sectorCutoff ((.middle, b), g.normalizedTubeChart D p) ∧
      0 < g.foldCutoff ((.middle, b), g.normalizedTubeChart D p) := by
  have hst := hN hp
  rw [mem_neckRegion_iff] at hp
  refine ⟨⟨rfl, (mem_middleDomain_of_mem_tubeStrip hMt hst).2⟩, (hC.sectorCutoff_tubeChart_pos_iff b D p hst).2 fun j hj => (hp.2.2 j).2.2 hj, ?_⟩
  rw [foldCutoff_middle_eq]
  refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_) <;>
    exact truncLogRadius_pos_of_neighborLogRadius_pos hS hNb hp.1 (fun j => (hp.2.2 j).1) (by rcases hD with rfl | rfl <;> decide)

include hS hNb hMt hC in
theorem mem_neckRegion_of_cutoffs_pos {D : TubeFace} (hD : IsHorizontalOrVerticalInvDeckFace D) {p : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D) (hu : g.normalizedTubeChart D p ∈ g.middleDomain)
    (hl : g.scaledLogNorm p.1 = 0) {b : Bool} (h2 : 0 < g.foldCutoff ((.middle, b), g.normalizedTubeChart D p))
    (h3 : 0 < g.sectorCutoff ((.middle, b), g.normalizedTubeChart D p)) : p ∈ g.neckRegion D := by
  have hst := mem_tubeStrip_of_mem_middleDomain hMt hp hu (by rw [hl]; norm_num)
  have hnr : ∀ j, 0 < neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2) := by
    intro j
    by_cases he : g.neighborOffset D j p.2 < 100
    · obtain ⟨p', hp', he'⟩ := hNb.exists_normalizedTubeChart_neighbor_eq D j p hp he
      obtain ⟨j', hj', hlr, -⟩ := hNb.neighbor_of_normalizedTubeChart_eq D (MonopoleEquations.BubbleGluing.neighbor D j) (isFoldedFace_ne hD (isFoldedFace_neighbor hD j)).symm
        p hp p' hp' he'.symm
      obtain rfl := neighbor_inj hD hj'
      have hr : g.truncLogRadius (MonopoleEquations.BubbleGluing.neighbor D j) 1 (g.normalizedTubeChart D p) =
          min (neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)) 1 := by
        rw [← he', hS.truncLogRadius_normalizedTubeChart _ 1 p' hp', hlr]
      have := lt_of_lt_of_le h2 (foldCutoff_middle_le_truncLogRadius g (isFoldedFace_neighbor hD j) b (g.normalizedTubeChart D p))
      rw [hr] at this
      exact (lt_min_iff.1 this).1
    · rw [hl]; exact (neighborLogRadius_zero_pos_iff hD j _).2 (by linarith)
  rw [mem_neckRegion_iff]
  refine ⟨hp, ⟨by rw [hl]; norm_num, by rw [hl]; norm_num⟩, fun j => ⟨hnr j, ?_,
    (hC.sectorCutoff_tubeChart_pos_iff b D p hst).1 h3 j⟩⟩
  have := hnr j
  rw [hl] at this
  have := (neighborLogRadius_zero_pos_iff hD j _).1 this
  linarith

include hC in
theorem eq_or_pairGluingSymm_of_pieceMap_eq {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] (M : QuotientModel g C X)
    {a a' : LabeledPiece × ComplexTwoSpace} (ha : g.IsMiddlePoint a) (ha' : g.IsMiddlePoint a') (he : M.pieceMap a.1 a.2 = M.pieceMap a'.1 a'.2)
    (h2 : 0 < g.foldCutoff a) (h2' : 0 < g.foldCutoff a') : a = a' ∨ g.PairGluingSymm a a' := by
  have h3 : g.RelAfterSectors a a' := (M.isQuotientPresentation.eq_iff_rel a.1 a'.1 a.2 (mem_pieceDomain_of_isMiddlePoint ha) a'.2 (mem_pieceDomain_of_isMiddlePoint ha')).1 he
  have h2r := (hC.relAfterSectors_iff_relAfterFolds a a' ha ha').1 h3
  rcases (hC.relAfterWalls_iff a a').1 (hC.relAfterWalls_of_relAfterFolds_of_foldCutoff_pos a a' h2r h2 h2') with h | h
  · exact Or.inl h.2
  · exact Or.inr h

end

end MonopoleEquations.FoldCutoffExcision
