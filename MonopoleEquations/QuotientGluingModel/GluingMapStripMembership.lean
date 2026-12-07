import MonopoleEquations.QuotientGluingModel.StripEndConditionSwaps
open scoped ComplexConjugate
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.GluingMapSymmetries
open MonopoleEquations.BubbleGluing

variable (g : GluingData)

def negInvProdInvOneSub (p : ComplexTwoSpace) : ComplexTwoSpace := (-p.1⁻¹, (1 - p.2)⁻¹)

theorem conj_ne_one {w : ℂ} (h : w ≠ 1) : conj w ≠ 1 := fun e => h (by rw [← conj_conj w, e, map_one])

theorem scaledLogNorm_horizontalGluingMap (p : ComplexTwoSpace) : g.scaledLogNorm (horizontalGluingMap p).1 = -g.scaledLogNorm p.1 := by
  show g.scaledLogNorm (-(conj p.1)⁻¹) = -g.scaledLogNorm p.1
  rw [scaledLogNorm_neg, scaledLogNorm_inv, scaledLogNorm_conj]

theorem scaledLogNorm_verticalGluingMap (p : ComplexTwoSpace) : g.scaledLogNorm (verticalGluingMap p).1 = -g.scaledLogNorm p.1 := by
  show g.scaledLogNorm (-p.1⁻¹) = -g.scaledLogNorm p.1
  rw [scaledLogNorm_neg, scaledLogNorm_inv]

theorem scaledLogNorm_verticalFoldingMap (p : ComplexTwoSpace) : g.scaledLogNorm (verticalFoldingMap p).1 = -g.scaledLogNorm p.1 := by
  show g.scaledLogNorm (-(conj p.1)⁻¹) = -g.scaledLogNorm p.1
  rw [scaledLogNorm_neg, scaledLogNorm_inv, scaledLogNorm_conj]

theorem scaledLogNorm_horizontalNegFoldingMap (p : ComplexTwoSpace) : g.scaledLogNorm (horizontalNegFoldingMap p).1 = -g.scaledLogNorm p.1 := by
  show g.scaledLogNorm ((conj p.1)⁻¹) = -g.scaledLogNorm p.1
  rw [scaledLogNorm_inv, scaledLogNorm_conj]

theorem horizontalGluingMap_mem_tubeStrip_horizontalNegDeck {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip .horizontal 1) : horizontalGluingMap p ∈ g.tubeStrip .horizontalNegDeck 1 := by
  obtain ⟨a0, a1, a2, -⟩ := (mem_tubeStrip_iff g).mp hp
  exact mem_tubeStrip_of_scaledLogNorm_eq_neg g hp (by simpa [horizontalGluingMap] using a0) (by simpa [horizontalGluingMap] using a1) (conj_ne_one a2)
    (scaledLogNorm_horizontalGluingMap g p) fun j => ⟨j, neighborOffset_horizontalNegDeck_conj g j p.2, stripEndCondition_horizontalNegDeck_neg_of_horizontal j⟩

theorem horizontalGluingMap_mem_tubeStrip_horizontal {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip .horizontalNegDeck 1) : horizontalGluingMap p ∈ g.tubeStrip .horizontal 1 := by
  obtain ⟨a0, a1, a2, -⟩ := (mem_tubeStrip_iff g).mp hp
  exact mem_tubeStrip_of_scaledLogNorm_eq_neg g hp (by simpa [horizontalGluingMap] using a0) (by simpa [horizontalGluingMap] using a1) (conj_ne_one a2)
    (scaledLogNorm_horizontalGluingMap g p) fun j => ⟨j, neighborOffset_horizontal_conj g j p.2, stripEndCondition_horizontal_neg_of_horizontalNegDeck j⟩

theorem verticalGluingMap_mem_tubeStrip_vertical {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip .verticalInvDeck 1) : verticalGluingMap p ∈ g.tubeStrip .vertical 1 := by
  obtain ⟨a0, a1, a2, -⟩ := (mem_tubeStrip_iff g).mp hp
  have E := neighborOffset_vertical_one_sub_inv g a1
  refine mem_tubeStrip_of_scaledLogNorm_eq_neg g hp (by simpa [verticalGluingMap] using a0) ?_ ?_ (scaledLogNorm_verticalGluingMap g p) ?_
  · show 1 - p.2⁻¹ ≠ 0
    intro e; apply a2; rw [sub_eq_zero] at e; exact inv_eq_one.mp e.symm
  · show 1 - p.2⁻¹ ≠ 1
    intro e; apply a1; simpa using e
  · intro j'; fin_cases j'
    · exact ⟨2, E.2.2, stripEndCondition_vertical_neg_of_verticalInvDeck 2⟩
    · exact ⟨0, E.1, stripEndCondition_vertical_neg_of_verticalInvDeck 0⟩
    · exact ⟨1, E.2.1, stripEndCondition_vertical_neg_of_verticalInvDeck 1⟩

theorem negInvProdInvOneSub_mem_tubeStrip_verticalInvDeck {q : ComplexTwoSpace} (hq : q ∈ g.tubeStrip .vertical 1) : negInvProdInvOneSub q ∈ g.tubeStrip .verticalInvDeck 1 := by
  obtain ⟨a0, a1, a2, -⟩ := (mem_tubeStrip_iff g).mp hq
  have hw : (1 - q.2)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr (Ne.symm a2))
  have E := neighborOffset_vertical_one_sub_inv g hw
  rw [inv_inv, sub_sub_cancel] at E
  refine mem_tubeStrip_of_scaledLogNorm_eq_neg g hq (by simpa [negInvProdInvOneSub] using a0) hw ?_ (by simp [negInvProdInvOneSub, scaledLogNorm_neg, scaledLogNorm_inv]) ?_
  · show (1 - q.2)⁻¹ ≠ 1
    intro e; apply a1; rw [inv_eq_one, sub_eq_self] at e; exact e
  · intro j'; fin_cases j'
    · exact ⟨1, E.1.symm, stripEndCondition_verticalInvDeck_neg_of_vertical 1⟩
    · exact ⟨2, E.2.1.symm, stripEndCondition_verticalInvDeck_neg_of_vertical 2⟩
    · exact ⟨0, E.2.2.symm, stripEndCondition_verticalInvDeck_neg_of_vertical 0⟩

theorem verticalFoldingMap_mem_tubeStrip_verticalDeck {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip .verticalDeck 1) : verticalFoldingMap p ∈ g.tubeStrip .verticalDeck 1 := by
  obtain ⟨a0, a1, a2, -⟩ := (mem_tubeStrip_iff g).mp hp
  have E := (neighborOffset_verticalDeck_verticalInv_one_sub_conj g p.2).1
  refine mem_tubeStrip_of_scaledLogNorm_eq_neg g hp (by simpa [verticalFoldingMap] using a0) ?_ ?_ (scaledLogNorm_verticalFoldingMap g p) ?_
  · show 1 - conj p.2 ≠ 0
    rw [sub_ne_zero]; exact (conj_ne_one a2).symm
  · show 1 - conj p.2 ≠ 1
    simpa using a1
  · intro j'; fin_cases j'
    · exact ⟨2, E.1, stripEndCondition_verticalDeck_neg_swap 2⟩
    · exact ⟨1, E.2.1, stripEndCondition_verticalDeck_neg_swap 1⟩
    · exact ⟨0, E.2.2, stripEndCondition_verticalDeck_neg_swap 0⟩

theorem verticalFoldingMap_mem_tubeStrip_verticalInv {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip .verticalInv 1) : verticalFoldingMap p ∈ g.tubeStrip .verticalInv 1 := by
  obtain ⟨a0, a1, a2, -⟩ := (mem_tubeStrip_iff g).mp hp
  have E := (neighborOffset_verticalDeck_verticalInv_one_sub_conj g p.2).2
  refine mem_tubeStrip_of_scaledLogNorm_eq_neg g hp (by simpa [verticalFoldingMap] using a0) ?_ ?_ (scaledLogNorm_verticalFoldingMap g p) ?_
  · show 1 - conj p.2 ≠ 0
    rw [sub_ne_zero]; exact (conj_ne_one a2).symm
  · show 1 - conj p.2 ≠ 1
    simpa using a1
  · intro j'; fin_cases j'
    · exact ⟨2, E.1, stripEndCondition_verticalInv_neg_swap 2⟩
    · exact ⟨1, E.2.1, stripEndCondition_verticalInv_neg_swap 1⟩
    · exact ⟨0, E.2.2, stripEndCondition_verticalInv_neg_swap 0⟩

theorem horizontalNegFoldingMap_mem_tubeStrip {p : ComplexTwoSpace} (hp : p ∈ g.tubeStrip .horizontalNeg 1) : horizontalNegFoldingMap p ∈ g.tubeStrip .horizontalNeg 1 := by
  obtain ⟨a0, a1, a2, -⟩ := (mem_tubeStrip_iff g).mp hp
  have E := neighborOffset_horizontalNeg_inv_conj g a1
  refine mem_tubeStrip_of_scaledLogNorm_eq_neg g hp (by simpa [horizontalNegFoldingMap] using a0) (by simpa [horizontalNegFoldingMap] using a1) ?_ (scaledLogNorm_horizontalNegFoldingMap g p) ?_
  · show (conj p.2)⁻¹ ≠ 1
    rw [Ne, inv_eq_one]; exact conj_ne_one a2
  · intro j'; fin_cases j'
    · exact ⟨1, E.1, stripEndCondition_horizontalNeg_neg_swap 1⟩
    · exact ⟨0, E.2.1, stripEndCondition_horizontalNeg_neg_swap 0⟩
    · exact ⟨2, E.2.2, stripEndCondition_horizontalNeg_neg_swap 2⟩

end MonopoleEquations.GluingMapSymmetries
