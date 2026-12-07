import MonopoleEquations.QuotientGluingModel.QuotientModelGluedPairs
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace InvolutionFixedPoints

variable {g : GluingData}

theorem sectors_endPiece_ne_middle (i : Fin 6) : (g.sectors i).endPiece ≠ .middle := by
  fin_cases i <;> simp [GluingData.sectors]

theorem tubeGluing_fst_eq_middle {D D' : TubeFace} {fl : Bool} {W : ComplexTwoSpace → ComplexTwoSpace → Prop} {a b : LabeledPiece × ComplexTwoSpace}
    (h : g.TubeGluing D D' fl W a b) : a.1.1 = .middle ∧ b.1.1 = .middle := ⟨h.1, h.2.1⟩

theorem pairGluingSymm_fst_eq_middle {a b : LabeledPiece × ComplexTwoSpace} (h : g.PairGluingSymm a b) : a.1.1 = .middle ∧ b.1.1 = .middle := by
  rcases h with (h | h) | (h | h)
  · exact tubeGluing_fst_eq_middle h
  · exact tubeGluing_fst_eq_middle h
  · exact (tubeGluing_fst_eq_middle h).symm
  · exact (tubeGluing_fst_eq_middle h).symm

theorem foldGluing_fst_eq_middle {a b : LabeledPiece × ComplexTwoSpace} (h : g.FoldGluing a b) : a.1.1 = .middle ∧ b.1.1 = .middle := by
  rcases h with h | h | h | h <;> exact tubeGluing_fst_eq_middle h

theorem eq_or_pairGluingSymm_of_relAfterWalls {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterWalls a b) : a = b ∨ g.PairGluingSymm a b := by
  rcases h with h | ⟨a', b', h1, h2, h3⟩
  · exact Or.inl h.2
  · right; rw [h1.2, ← h3.2]; exact h2

theorem eq_or_middle_of_relAfterWalls {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterWalls a b) : a = b ∨ (a.1.1 = .middle ∧ b.1.1 = .middle) := by
  rcases eq_or_pairGluingSymm_of_relAfterWalls h with h | h
  · exact Or.inl h
  · exact Or.inr (pairGluingSymm_fst_eq_middle h)

theorem eq_or_middle_of_relAfterFolds {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterFolds a b) : a = b ∨ (a.1.1 = .middle ∧ b.1.1 = .middle) := by
  rcases h with h | ⟨a', b', h1, h2, h3⟩
  · exact eq_or_middle_of_relAfterWalls h
  · right
    have hp := foldGluing_fst_eq_middle h2
    rcases eq_or_middle_of_relAfterWalls h1 with e | e
    · rcases eq_or_middle_of_relAfterWalls h3 with e' | e'
      · rw [e, ← e']; exact hp
      · rw [e]; exact ⟨hp.1, e'.2⟩
    · rcases eq_or_middle_of_relAfterWalls h3 with e' | e'
      · rw [← e']; exact ⟨e.1, hp.2⟩
      · exact ⟨e.1, e'.2⟩

theorem sectorGluing_fst_eq_middle_snd_ne_middle {a b : LabeledPiece × ComplexTwoSpace} (h : g.SectorGluing a b) : a.1.1 = .middle ∧ b.1.1 ≠ .middle := by
  obtain ⟨i, h1, h2, -⟩ := h
  exact ⟨h1, by rw [h2]; exact sectors_endPiece_ne_middle i⟩

theorem eq_of_relAfterSectors_of_ne_middle {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterSectors a b) (ha : a.1.1 ≠ .middle) (hb : b.1.1 ≠ .middle) : a = b := by
  rcases h with h | ⟨a', b', h1, h2, h3⟩
  · rcases eq_or_middle_of_relAfterFolds h with e | e
    · exact e
    · exact absurd e.1 ha
  · rcases eq_or_middle_of_relAfterFolds h1 with e1 | e1
    · rcases eq_or_middle_of_relAfterFolds h3 with e3 | e3
      · subst e1; subst e3
        rcases h2 with g | g
        · exact absurd (sectorGluing_fst_eq_middle_snd_ne_middle g).1 ha
        · exact absurd (sectorGluing_fst_eq_middle_snd_ne_middle g).1 hb
      · exact absurd e3.2 hb
    · exact absurd e1.1 ha

theorem relAfterFolds_of_relAfterSectors_of_eq_middle {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterSectors a b) (ha : a.1.1 = .middle) (hb : b.1.1 = .middle) : g.RelAfterFolds a b := by
  rcases h with h | ⟨a', b', h1, h2, h3⟩
  · exact h
  · exfalso
    have ha' : a'.1.1 = .middle := by
      rcases eq_or_middle_of_relAfterFolds h1 with e | e
      · rw [← e]; exact ha
      · exact e.2
    have hb' : b'.1.1 = .middle := by
      rcases eq_or_middle_of_relAfterFolds h3 with e | e
      · rw [e]; exact hb
      · exact e.1
    rcases h2 with g | g
    · exact (sectorGluing_fst_eq_middle_snd_ne_middle g).2 hb'
    · exact (sectorGluing_fst_eq_middle_snd_ne_middle g).2 ha'

theorem normalizedTubeChart_ne_of_not_isCornerGluing (hg : g.IsAdmissible) {D D' : TubeFace} (hne : D ≠ D')
    (hc : ∀ p p', ¬ IsCornerGluing g.params D D' p p' ∧ ¬ IsCornerGluing g.params D' D p' p) {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain D)
    (hp' : p' ∈ g.normalizedTubeDomain D') : g.normalizedTubeChart D p ≠ g.normalizedTubeChart D' p' := by
  intro e
  rcases (hg.1.tubeOverlapsAtCorners D D' hne _ hp.2.2 _ hp'.2.2).1 e with h | h
  · exact (hc _ _).1 h
  · exact (hc _ _).2 h

theorem normalizedTubeChart_horizontal_ne_horizontalNegDeck (hg : g.IsAdmissible) {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontal) (hp' : p' ∈ g.normalizedTubeDomain .horizontalNegDeck) :
    g.normalizedTubeChart .horizontal p ≠ g.normalizedTubeChart .horizontalNegDeck p' :=
  normalizedTubeChart_ne_of_not_isCornerGluing hg (by decide) (fun _ _ => by simp [IsCornerGluing]) hp hp'
theorem normalizedTubeChart_horizontalNeg_ne_vertical (hg : g.IsAdmissible) {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .horizontalNeg) (hp' : p' ∈ g.normalizedTubeDomain .vertical) :
    g.normalizedTubeChart .horizontalNeg p ≠ g.normalizedTubeChart .vertical p' :=
  normalizedTubeChart_ne_of_not_isCornerGluing hg (by decide) (fun _ _ => by simp [IsCornerGluing]) hp hp'
theorem normalizedTubeChart_verticalDeck_ne_verticalInvDeck (hg : g.IsAdmissible) {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .verticalDeck) (hp' : p' ∈ g.normalizedTubeDomain .verticalInvDeck) :
    g.normalizedTubeChart .verticalDeck p ≠ g.normalizedTubeChart .verticalInvDeck p' :=
  normalizedTubeChart_ne_of_not_isCornerGluing hg (by decide) (fun _ _ => by simp [IsCornerGluing]) hp hp'
theorem normalizedTubeChart_verticalInv_ne_vertical (hg : g.IsAdmissible) {p p' : ComplexTwoSpace} (hp : p ∈ g.normalizedTubeDomain .verticalInv) (hp' : p' ∈ g.normalizedTubeDomain .vertical) :
    g.normalizedTubeChart .verticalInv p ≠ g.normalizedTubeChart .vertical p' :=
  normalizedTubeChart_ne_of_not_isCornerGluing hg (by decide) (fun _ _ => by simp [IsCornerGluing]) hp hp'

theorem pairGluingSymm_cases {a b : LabeledPiece × ComplexTwoSpace} (h : g.PairGluingSymm a b) :
    (b.1.2 = !a.1.2 ∧ ∃ p ∈ g.normalizedTubeDomain .horizontal, ∃ p' ∈ g.normalizedTubeDomain .horizontalNegDeck,
      (g.normalizedTubeChart .horizontal p = a.2 ∧ g.normalizedTubeChart .horizontalNegDeck p' = b.2) ∨ (g.normalizedTubeChart .horizontal p = b.2 ∧ g.normalizedTubeChart .horizontalNegDeck p' = a.2)) ∨
    (b.1.2 = a.1.2 ∧ a.2 ∈ g.middleDomain ∧ b.2 ∈ g.middleDomain ∧ ∃ r ∈ g.normalizedTubeDomain .verticalInvDeck, ∃ r' ∈ g.normalizedTubeDomain .vertical, r' = verticalGluingMap r ∧
      g.scaledLogNorm r.1 < 1 ∧ ((g.normalizedTubeChart .verticalInvDeck r = a.2 ∧ g.normalizedTubeChart .vertical r' = b.2) ∨ (g.normalizedTubeChart .verticalInvDeck r = b.2 ∧ g.normalizedTubeChart .vertical r' = a.2))) := by
  rcases h with (h | h) | (h | h)
  · obtain ⟨-, -, hl, -, -, p, hp, p', hp', e1, e2, -, -⟩ := h
    exact Or.inl ⟨by rw [hl]; simp, p, hp, p', hp', Or.inl ⟨e1, e2⟩⟩
  · obtain ⟨-, -, hl, ha, hb, p, hp, p', hp', e1, e2, hlt, hw⟩ := h
    exact Or.inr ⟨by rw [hl]; simp, ha, hb, p, hp, p', hp', hw, hlt, Or.inl ⟨e1, e2⟩⟩
  · obtain ⟨-, -, hl, -, -, p, hp, p', hp', e1, e2, -, -⟩ := h
    refine Or.inl ⟨?_, p, hp, p', hp', Or.inr ⟨e1, e2⟩⟩
    rw [hl]; simp
  · obtain ⟨-, -, hl, ha, hb, p, hp, p', hp', e1, e2, hlt, hw⟩ := h
    refine Or.inr ⟨?_, hb, ha, p, hp, p', hp', hw, hlt, Or.inr ⟨e1, e2⟩⟩
    rw [hl]; simp

theorem not_relAfterWalls_middle_bnot (hg : g.IsAdmissible) (β : Bool) (u : ComplexTwoSpace) : ¬ g.RelAfterWalls ((.middle, β), u) ((.middle, !β), u) := by
  intro h
  rcases eq_or_pairGluingSymm_of_relAfterWalls h with e | h
  · simp at e
  · rcases pairGluingSymm_cases h with ⟨-, p, hp, p', hp', (⟨e1, e2⟩ | ⟨e1, e2⟩)⟩ | ⟨hl, -⟩
    · exact normalizedTubeChart_horizontal_ne_horizontalNegDeck hg hp hp' (e1.trans e2.symm)
    · exact normalizedTubeChart_horizontal_ne_horizontalNegDeck hg hp hp' (e1.trans e2.symm)
    · simp at hl

theorem eq_or_verticalGluing_of_relAfterWalls_middle (β : Bool) {x y : ComplexTwoSpace} (h : g.RelAfterWalls ((.middle, β), x) ((.middle, β), y)) :
    x = y ∨ (x ∈ g.middleDomain ∧ y ∈ g.middleDomain ∧ ∃ r ∈ g.normalizedTubeDomain .verticalInvDeck, ∃ r' ∈ g.normalizedTubeDomain .vertical, r' = verticalGluingMap r ∧
      g.scaledLogNorm r.1 < 1 ∧ ((g.normalizedTubeChart .verticalInvDeck r = x ∧ g.normalizedTubeChart .vertical r' = y) ∨ (g.normalizedTubeChart .verticalInvDeck r = y ∧ g.normalizedTubeChart .vertical r' = x))) := by
  rcases eq_or_pairGluingSymm_of_relAfterWalls h with e | h
  · left; simpa using e
  · rcases pairGluingSymm_cases h with ⟨hl, -⟩ | ⟨-, h⟩
    · simp at hl
    · exact Or.inr h

end InvolutionFixedPoints
end MonopoleEquations.BubbleGluing
