import MonopoleEquations.QuotientGluingModel.PartnerSectorTubeGluing

open Set FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.SectorGluingInjectivity
open MonopoleEquations.BubbleGluing

lemma relAfterFolds_of_gluingRelInSector_of_ne (g : GluingData) (hN : g.FromNormalizedProperties) (hS : g.NormalizedTubeChartProperties) (hB : g.TubeNeighborProperties) (hM : g.MiddleDomainProperties)
    (hWW : g.IsStripGluingMap .horizontal .horizontalNegDeck horizontalGluingMap ∧ g.IsStripGluingMap .verticalInvDeck .vertical verticalGluingMap)
    (hFF : g.IsStripGluingMap .verticalDeck .verticalDeck verticalFoldingMap ∧ g.IsStripGluingMap .verticalInv .verticalInv verticalFoldingMap ∧ g.IsStripGluingMap .horizontalNeg .horizontalNeg horizontalNegFoldingMap)
    (hI : ∀ a a' b, (g.PairGluingSymm a a' ∨ g.FoldGluing a a') → g.SectorGluing a b → g.SectorGluing a' b)
    (i j : Fin 6) (hij : i ≠ j) (a a' b : LabeledPiece × ComplexTwoSpace) (h : GluingRelInSector g i a b) (h' : GluingRelInSector g j a' b) :
    g.RelAfterFolds a a' := by
  have hK : sectorPiece i = sectorPiece j := by
    rw [← sectors_endPiece g, ← sectors_endPiece g]; exact h.2.1.symm.trans h'.2.1
  obtain ⟨p, hp, hpu, q, hq, hqu, e1, e2⟩ := exists_normalizedTubeChart_heights_of_inSector g hN hS hB i a.2 b.2 h.2.2.2.2.2
  obtain ⟨r, hr, hru, s, hs, hsu, f1, f2⟩ := exists_normalizedTubeChart_heights_of_inSector g hN hS hB j a'.2 b.2 h'.2.2.2.2.2
  have l3 := h'.2.2.2.1.2.1 _ r hr hru
  have l4 := h'.2.2.2.1.2.1 _ s hs hsu
  generalize g.scaledLogNorm b.2.1 = m1 at e1 e2 f1 f2
  generalize g.scaledLogNorm b.2.2 = m2 at e1 e2 f1 f2
  have w2f : ∀ x y, g.TubeGluing .verticalInvDeck .vertical false (fun p p' => p' = verticalGluingMap p) x y → g.PairGluingSymm x y ∨ g.FoldGluing x y :=
    fun x y h => Or.inl (Or.inl (Or.inr h))
  have w2r : ∀ x y, g.TubeGluing .verticalInvDeck .vertical false (fun p p' => p' = verticalGluingMap p) y x → g.PairGluingSymm x y ∨ g.FoldGluing x y :=
    fun x y h => Or.inl (Or.inr (Or.inr h))
  have w1f : ∀ x y, g.TubeGluing .horizontal .horizontalNegDeck true (fun p p' => p' = horizontalGluingMap p) x y → g.PairGluingSymm x y ∨ g.FoldGluing x y :=
    fun x y h => Or.inl (Or.inl (Or.inl h))
  have w1r : ∀ x y, g.TubeGluing .horizontal .horizontalNegDeck true (fun p p' => p' = horizontalGluingMap p) y x → g.PairGluingSymm x y ∨ g.FoldGluing x y :=
    fun x y h => Or.inl (Or.inr (Or.inl h))
  have f25 : ∀ x y, g.TubeGluing .verticalDeck .verticalDeck true (fun p p' => p' = verticalFoldingMap p) x y → g.PairGluingSymm x y ∨ g.FoldGluing x y :=
    fun x y h => Or.inr (Or.inl h)
  have f35 : ∀ x y, g.TubeGluing .verticalInv .verticalInv true (fun p p' => p' = verticalFoldingMap p) x y → g.PairGluingSymm x y ∨ g.FoldGluing x y :=
    fun x y h => Or.inr (Or.inr (Or.inl h))
  have f13 : ∀ x y, g.TubeGluing .horizontalNeg .horizontalNeg true (fun p p' => p' = horizontalNegFoldingMap p) x y → g.PairGluingSymm x y ∨ g.FoldGluing x y :=
    fun x y h => Or.inr (Or.inr (Or.inr (Or.inl h)))
  fin_cases i <;> fin_cases j <;> (try simp [sectorPiece] at hK) <;> (try simp at hij) <;>
    simp [sectorFirstFaceHeight, sectorSecondFaceHeight] at e1 e2 f1 f2
  · exact relAfterFolds_of_forward_tubeGluing g hS hM hB hI 0 1 .verticalInvDeck .vertical verticalGluingMap false hWW.2 (by decide) w2f a a' b h h' q hq hqu
      (by linarith)
  · exact relAfterFolds_of_forward_tubeGluing g hS hM hB hI 0 2 .verticalInv .verticalInv verticalFoldingMap true hFF.2.1 (by decide) f35 a a' b h h' p hp hpu
      (by linarith)
  · exact relAfterFolds_of_backward_tubeGluing g hS hM hB hI 1 0 .vertical .verticalInvDeck verticalGluingMap false hWW.2 (by decide) w2r a a' b h h' p hp hpu
      (by linarith)
  · exact relAfterFolds_of_backward_tubeGluing g hS hM hB hI 1 2 .horizontalNegDeck .horizontal horizontalGluingMap true hWW.1 (by decide) w1r a a' b h h' q hq hqu
      (by linarith)
  · exact relAfterFolds_of_forward_tubeGluing g hS hM hB hI 2 0 .verticalInv .verticalInv verticalFoldingMap true hFF.2.1 (by decide) f35 a a' b h h' p hp hpu
      (by linarith)
  · exact relAfterFolds_of_forward_tubeGluing g hS hM hB hI 2 1 .horizontal .horizontalNegDeck horizontalGluingMap true hWW.1 (by decide) w1f a a' b h h' q hq hqu
      (by linarith)
  · exact relAfterFolds_of_forward_tubeGluing g hS hM hB hI 3 4 .verticalDeck .verticalDeck verticalFoldingMap true hFF.1 (by decide) f25 a a' b h h' q hq hqu
      (by linarith)
  · exact relAfterFolds_of_backward_tubeGluing g hS hM hB hI 3 5 .vertical .verticalInvDeck verticalGluingMap false hWW.2 (by decide) w2r a a' b h h' p hp hpu
      (by linarith)
  · exact relAfterFolds_of_forward_tubeGluing g hS hM hB hI 4 3 .verticalDeck .verticalDeck verticalFoldingMap true hFF.1 (by decide) f25 a a' b h h' p hp hpu
      (by linarith)
  · exact relAfterFolds_of_forward_tubeGluing g hS hM hB hI 4 5 .horizontalNeg .horizontalNeg horizontalNegFoldingMap true hFF.2.2 (by decide) f13 a a' b h h' q hq hqu
      (by linarith)
  · exact relAfterFolds_of_forward_tubeGluing g hS hM hB hI 5 3 .verticalInvDeck .vertical verticalGluingMap false hWW.2 (by decide) w2f a a' b h h' p hp hpu
      (by linarith)
  · exact relAfterFolds_of_forward_tubeGluing g hS hM hB hI 5 4 .horizontalNeg .horizontalNeg horizontalNegFoldingMap true hFF.2.2 (by decide) f13 a a' b h h' q hq hqu
      (by linarith)

end MonopoleEquations.SectorGluingInjectivity
