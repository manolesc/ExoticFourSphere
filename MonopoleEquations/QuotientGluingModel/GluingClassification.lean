import MonopoleEquations.QuotientGluingModel.GluingClassificationFoldGluing
import MonopoleEquations.QuotientGluingModel.SectorCutoffTubeChart
open scoped Manifold ContDiff Topology ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace GluingClassification
variable {g : GluingData}

lemma isMiddlePoint_of_tubeGluing {D D' : TubeFace} {f : Bool} {W : ComplexTwoSpace → ComplexTwoSpace → Prop} {a b : LabeledPiece × ComplexTwoSpace} (h : g.TubeGluing D D' f W a b) :
    g.IsMiddlePoint a ∧ g.IsMiddlePoint b := ⟨⟨h.1, h.2.2.2.1⟩, ⟨h.2.1, h.2.2.2.2.1⟩⟩

lemma isMiddlePoint_of_pairGluingSymm {a b : LabeledPiece × ComplexTwoSpace} (h : g.PairGluingSymm a b) : g.IsMiddlePoint a ∧ g.IsMiddlePoint b := by
  rcases h with (h | h) | (h | h)
  · exact isMiddlePoint_of_tubeGluing h
  · exact isMiddlePoint_of_tubeGluing h
  · exact (isMiddlePoint_of_tubeGluing h).symm
  · exact (isMiddlePoint_of_tubeGluing h).symm

lemma isMiddlePoint_of_foldGluing {a b : LabeledPiece × ComplexTwoSpace} (h : g.FoldGluing a b) : g.IsMiddlePoint a ∧ g.IsMiddlePoint b := by
  rcases h with h | h | h | h <;> exact isMiddlePoint_of_tubeGluing h

lemma piece_eq_of_relAfterWalls {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterWalls a b) : a.1.1 = b.1.1 := by
  rcases h with ⟨-, rfl⟩ | ⟨a', b', ⟨-, rfl⟩, hΦ, ⟨-, rfl⟩⟩
  · rfl
  · have := isMiddlePoint_of_pairGluingSymm hΦ; rw [this.1.1, this.2.1]

lemma piece_eq_of_relAfterFolds {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterFolds a b) : a.1.1 = b.1.1 := by
  rcases h with h | ⟨a', b', h1, hΦ, h2⟩
  · exact piece_eq_of_relAfterWalls h
  · have := isMiddlePoint_of_foldGluing hΦ
    exact (piece_eq_of_relAfterWalls h1).trans (this.1.1.trans (this.2.1.symm.trans (piece_eq_of_relAfterWalls h2)))

lemma isMiddlePoint_of_relAfterWalls {a b : LabeledPiece × ComplexTwoSpace} (ha : g.IsMiddlePoint a) (h : g.RelAfterWalls a b) : g.IsMiddlePoint b := by
  rcases h with ⟨-, rfl⟩ | ⟨a', b', ⟨-, rfl⟩, hΦ, ⟨-, rfl⟩⟩
  · exact ha
  · exact (isMiddlePoint_of_pairGluingSymm hΦ).2

lemma isMiddlePoint_of_relAfterFolds {a b : LabeledPiece × ComplexTwoSpace} (ha : g.IsMiddlePoint a) (h : g.RelAfterFolds a b) : g.IsMiddlePoint b := by
  rcases h with h | ⟨a', b', -, hΦ, h2⟩
  · exact isMiddlePoint_of_relAfterWalls ha h
  · exact isMiddlePoint_of_relAfterWalls (isMiddlePoint_of_foldGluing hΦ).2 h2

lemma sectors_endPiece_ne_middle (i : Fin 6) : (g.sectors i).endPiece ≠ .middle := by
  fin_cases i <;> simp [GluingData.sectors]

lemma piece_eq_middle_and_ne_of_sectorGluing {a b : LabeledPiece × ComplexTwoSpace} (h : g.SectorGluing a b) : a.1.1 = .middle ∧ b.1.1 ≠ .middle := by
  obtain ⟨i, h1, h2, -⟩ := h
  exact ⟨h1, by rw [h2]; exact sectors_endPiece_ne_middle i⟩

lemma piece_ne_of_sectorGluingSymm {a b : LabeledPiece × ComplexTwoSpace} (h : g.SectorGluingSymm a b) : a.1.1 ≠ b.1.1 := by
  rcases h with h | h
  · have := piece_eq_middle_and_ne_of_sectorGluing h; rw [this.1]; exact fun e => this.2 e.symm
  · have := piece_eq_middle_and_ne_of_sectorGluing h; rw [this.1]; exact this.2

end GluingClassification

open GluingClassification in
theorem admissibleRelClassDescription_holds [Fact ParameterBoundsHold] [Fact TubeStripPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact NeighborPropertiesHold] [Fact GluingMapsAreStripGluingMaps] [Fact FoldingMapsAreInvolutions]
    [Fact HorizontalDeckFoldRelProperties] [Fact PairGluingIsFolding] [Fact FoldGluingIsFolding] [Fact SectorGluingSymmIsFolding] : AdmissibleRelClassDescription := by
  intro g hg
  have hP := (Fact.out : ParameterBoundsHold) g hg
  have hS := (Fact.out : TubeStripPropertiesHold) g hg
  have hM := (Fact.out : MiddleDomainPropertiesHold) g hg
  have hN := (Fact.out : NeighborPropertiesHold) g hg
  have F1 := (Fact.out : PairGluingIsFolding) g hg
  have F2 := (Fact.out : FoldGluingIsFolding) g hg
  have F3 := (Fact.out : SectorGluingSymmIsFolding) g hg
  obtain ⟨W1, W2⟩ := (Fact.out : GluingMapsAreStripGluingMaps) g hg
  obtain ⟨f1, f2, f3, -⟩ := (Fact.out : FoldingMapsAreInvolutions) g hg
  have H := (Fact.out : HorizontalDeckFoldRelProperties) g hg
  have h23 : (∀ p p', p.1 ≠ 0 → g.HorizontalDeckFoldRel p p' → g.HorizontalDeckFoldRel p' p ∧ g.scaledLogNorm p'.1 = -g.scaledLogNorm p.1) ∧
      (∀ p ∈ g.tubeStrip .horizontalDeck 1, ∀ p' ∈ g.tubeStrip .horizontalDeck 1, g.HorizontalDeckFoldRel p p' → ‖p.2 - 1‖ < 1 / 4 → p' = horizontalNegFoldingMap p) :=
    ⟨fun p p' h0 hf => ⟨(H.1 p p' h0 hf).1, (H.1 p p' h0 hf).2.1⟩, H.2.2.2.2⟩
  have iMinLog : ∀ a b, g.FoldGluing a b → g.horizontalMinLogRadius a.2 = g.horizontalMinLogRadius b.2 := fun a b h =>
    horizontalMinLogRadius_eq_of_foldGluing hS hM hN hP ⟨f1, f2, f3⟩ h23 h
  have iR1 : ∀ a b, g.RelAfterWalls a b → |g.horizontalMinLogRadius a.2| = |g.horizontalMinLogRadius b.2| := by
    rintro a b (⟨-, rfl⟩ | ⟨a', b', ⟨-, rfl⟩, hΦ, ⟨-, rfl⟩⟩)
    · rfl
    · exact abs_horizontalMinLogRadius_eq_of_pairGluingSymm hS hM hN W1 W2 hΦ
  refine
    { relAfterSectors_iff_relAfterFolds := ?_, isMiddlePoint_of_relAfterFolds := ?_, relAfterWalls_iff := ?_, cutoffs_eq_of_relAfterFolds := ?_, horizontalMinLogRadius_eq_of_foldGluing := ?_, horizontalMinLogRadius_eq_one_or_verticalMinLogRadius_eq_one := ?_, exists_relAfterFolds_cutoff_nonneg := ?_,
      relAfterWalls_of_relAfterFolds_of_foldCutoff_pos := ?_, eq_of_relAfterWalls_of_pairGluingCutoff_pos := ?_, continuousOn_sectorCutoff := ?_, sectorCutoff_tubeChart_pos_iff := ?_ }
  · intro a b ha hb
    constructor
    · rintro (h | ⟨a', b', h1, hΦ, h2⟩)
      · exact h
      · exact (piece_ne_of_sectorGluingSymm hΦ ((piece_eq_of_relAfterFolds h1).symm.trans (ha.1.trans (hb.1.symm.trans (piece_eq_of_relAfterFolds h2).symm)))).elim
    · exact Or.inl
  · intro a b ha h; exact isMiddlePoint_of_relAfterFolds ha h
  · intro a b
    constructor
    · rintro (h | ⟨a', b', ⟨-, rfl⟩, hΦ, ⟨-, rfl⟩⟩)
      · exact Or.inl h
      · exact Or.inr hΦ
    · rintro (h | h)
      · exact Or.inl h
      · have := isMiddlePoint_of_pairGluingSymm h
        exact Or.inr ⟨a, b, ⟨mem_pieceDomain_of_middle this.1.1 this.1.2, rfl⟩, h, ⟨mem_pieceDomain_of_middle this.2.1 this.2.2, rfl⟩⟩
  · intro a b _ h
    rcases h with h | ⟨a', b', h1, hΦ, h2⟩
    · exact ⟨iR1 a b h, by rw [F2.height_eq_of_rel a b h], F3.height_eq_of_rel a b (Or.inl h)⟩
    · refine ⟨?_, ?_, F3.height_eq_of_rel a b (Or.inr ⟨a', b', h1, hΦ, h2⟩)⟩
      · rw [iR1 a a' h1, iMinLog a' b' hΦ, iR1 b' b h2]
      · rw [F2.height_eq_of_rel a a' h1, ← F2.height_eq_of_rel b' b h2, (F2.mem_height_of_fold a' b' hΦ).2.2.2, abs_neg]
  · exact iMinLog
  · intro u hu; exact horizontalMinLogRadius_eq_one_or_verticalMinLogRadius_eq_one hS hM hN hu
  · intro a ha
    have haU : a.2 ∈ g.pieceDomain a.1 := mem_pieceDomain_of_middle ha.1 ha.2
    have step1 : ∀ c : LabeledPiece × ComplexTwoSpace, c.2 ∈ g.pieceDomain c.1 → 0 ≤ g.foldCutoff c → (∀ b, g.RelAfterWalls c b → g.RelAfterFolds a b) →
        ∃ b, g.RelAfterFolds a b ∧ 0 ≤ g.pairGluingCutoff b ∧ 0 ≤ g.foldCutoff b := by
      intro c hc h2c hpre
      by_cases h1c : 0 ≤ g.pairGluingCutoff c
      · exact ⟨c, hpre c (Or.inl ⟨hc, rfl⟩), h1c, h2c⟩
      · push Not at h1c
        obtain ⟨a', b, ⟨-, e⟩, hΦ⟩ := F1.exists_fold_of_height_lt_one c.1 c.2 hc (by linarith)
        simp only [Prod.mk.eta] at e
        subst e
        have hm := F1.mem_height_of_fold _ _ hΦ
        have hR : g.RelAfterWalls c b := Or.inr ⟨c, b, ⟨hc, rfl⟩, hΦ, ⟨hm.2.1, rfl⟩⟩
        refine ⟨b, hpre b hR, by linarith [hm.2.2.2], ?_⟩
        rw [← F2.height_eq_of_rel _ _ hR]; exact h2c
    by_cases h2a : 0 ≤ g.foldCutoff a
    · exact step1 a haU h2a (fun b h => Or.inl h)
    · push Not at h2a
      obtain ⟨a', c, hac, hΦ⟩ := F2.exists_fold_of_height_lt_one a.1 a.2 haU (by linarith)
      simp only [Prod.mk.eta] at hac
      have hm := F2.mem_height_of_fold _ _ hΦ
      refine step1 c hm.2.1 ?_ (fun b h => Or.inr ⟨a', c, hac, hΦ, h⟩)
      rw [hm.2.2.2, ← F2.height_eq_of_rel _ _ hac]; linarith
  · rintro a b (h | ⟨a', b', h1, hΦ, h2⟩) ha hb
    · exact h
    · exfalso
      have := (F2.mem_height_of_fold a' b' hΦ).2.2.2
      rw [F2.height_eq_of_rel a a' h1] at ha; rw [← F2.height_eq_of_rel b' b h2] at hb; linarith
  · rintro a b (⟨-, rfl⟩ | ⟨a', b', ⟨-, rfl⟩, hΦ, ⟨-, rfl⟩⟩) ha hb
    · rfl
    · exfalso; have := (F1.mem_height_of_fold _ _ hΦ).2.2.2; linarith
  · intro b; exact F3.continuousOn_height (.middle, b)
  · intro b D p hp; exact sectorCutoff_normalizedTubeChart_pos_iff hS hM hN b D hp

instance instFactAdmissibleRelClassDescription
    [Fact ParameterBoundsHold] [Fact TubeStripPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact NeighborPropertiesHold] [Fact GluingMapsAreStripGluingMaps] [Fact FoldingMapsAreInvolutions]
    [Fact HorizontalDeckFoldRelProperties] [Fact PairGluingIsFolding] [Fact FoldGluingIsFolding] [Fact SectorGluingSymmIsFolding] : Fact AdmissibleRelClassDescription := ⟨admissibleRelClassDescription_holds⟩

end MonopoleEquations.BubbleGluing
