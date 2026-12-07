import MonopoleEquations.GeometricFamilyAssembly.ChartedPoints
open scoped Topology
open Set Filter
noncomputable section
namespace MonopoleEquations
open FourManifoldQuotient
namespace GluingRelationLinking
open BubbleGluing

section
variable (g : GluingData)

theorem mem_pieceDomain_of_middle {a : LabeledPiece × ComplexTwoSpace} (h : a.1.1 = .middle) (hm : a.2 ∈ g.middleDomain) : a.2 ∈ g.pieceDomain a.1 := by
  obtain ⟨⟨i, b⟩, w⟩ := a
  simp only at h
  subst h
  exact hm

theorem mem_pieceDomain_of_ne_middle {a : LabeledPiece × ComplexTwoSpace} (h : a.1.1 ≠ .middle) (hm : a.2 ∈ g.endDomain) : a.2 ∈ g.pieceDomain a.1 := by
  obtain ⟨⟨i, b⟩, w⟩ := a
  cases i
  · exact absurd rfl h
  · exact hm
  · exact hm

theorem sections_piece_ne_middle (i : Fin 6) : (g.sectors i).endPiece ≠ .middle := by
  fin_cases i <;> simp [GluingData.sectors]

theorem mem_pieceDomain_of_glued {D D' : TubeFace} {fl : Bool} {W : ComplexTwoSpace → ComplexTwoSpace → Prop} {a b : LabeledPiece × ComplexTwoSpace} (h : g.TubeGluing D D' fl W a b) :
    a.2 ∈ g.pieceDomain a.1 ∧ b.2 ∈ g.pieceDomain b.1 :=
  ⟨mem_pieceDomain_of_middle g h.1 h.2.2.2.1, mem_pieceDomain_of_middle g h.2.1 h.2.2.2.2.1⟩

theorem mem_pieceDomain_of_sectorGluing {a b : LabeledPiece × ComplexTwoSpace} (h : g.SectorGluing a b) : a.2 ∈ g.pieceDomain a.1 ∧ b.2 ∈ g.pieceDomain b.1 := by
  obtain ⟨i, haM, hbK, -, ha, hb, -⟩ := h
  exact ⟨mem_pieceDomain_of_middle g haM ha, mem_pieceDomain_of_ne_middle g (by rw [hbK]; exact sections_piece_ne_middle g i) hb⟩

theorem mem_pieceDomain_of_pairGluing {a b : LabeledPiece × ComplexTwoSpace} (h : g.PairGluing a b) : a.2 ∈ g.pieceDomain a.1 ∧ b.2 ∈ g.pieceDomain b.1 := by
  rcases h with h | h
  exacts [mem_pieceDomain_of_glued g h, mem_pieceDomain_of_glued g h]

theorem mem_pieceDomain_of_pairGluingSymm {a b : LabeledPiece × ComplexTwoSpace} (h : g.PairGluingSymm a b) : a.2 ∈ g.pieceDomain a.1 ∧ b.2 ∈ g.pieceDomain b.1 := by
  rcases h with h | h
  · exact mem_pieceDomain_of_pairGluing g h
  · exact (mem_pieceDomain_of_pairGluing g h).symm

theorem mem_pieceDomain_of_foldGluing {a b : LabeledPiece × ComplexTwoSpace} (h : g.FoldGluing a b) : a.2 ∈ g.pieceDomain a.1 ∧ b.2 ∈ g.pieceDomain b.1 := by
  rcases h with h | h | h | h
  exacts [mem_pieceDomain_of_glued g h, mem_pieceDomain_of_glued g h, mem_pieceDomain_of_glued g h, mem_pieceDomain_of_glued g h]

theorem mem_pieceDomain_of_sectorGluingSymm {a b : LabeledPiece × ComplexTwoSpace} (h : g.SectorGluingSymm a b) : a.2 ∈ g.pieceDomain a.1 ∧ b.2 ∈ g.pieceDomain b.1 := by
  rcases h with h | h
  · exact mem_pieceDomain_of_sectorGluing g h
  · exact (mem_pieceDomain_of_sectorGluing g h).symm

theorem eq_middle_of_pairGluingSymm {a b : LabeledPiece × ComplexTwoSpace} (h : g.PairGluingSymm a b) : a.1.1 = .middle ∧ b.1.1 = .middle := by
  rcases h with (h | h) | (h | h)
  exacts [⟨h.1, h.2.1⟩, ⟨h.1, h.2.1⟩, ⟨h.2.1, h.1⟩, ⟨h.2.1, h.1⟩]

theorem relAfterWalls_refl {a : LabeledPiece × ComplexTwoSpace} (h : a.2 ∈ g.pieceDomain a.1) : g.RelAfterWalls a a := Or.inl ⟨h, rfl⟩
theorem relAfterFolds_refl {a : LabeledPiece × ComplexTwoSpace} (h : a.2 ∈ g.pieceDomain a.1) : g.RelAfterFolds a a := Or.inl (relAfterWalls_refl g h)

theorem relAfterSectors_of_relAfterFolds {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterFolds a b) : g.RelAfterSectors a b := Or.inl h

theorem relAfterSectors_of_pairGluingSymm {a b : LabeledPiece × ComplexTwoSpace} (h : g.PairGluingSymm a b) : g.RelAfterSectors a b :=
  relAfterSectors_of_relAfterFolds g (Or.inl (Or.inr ⟨a, b, ⟨(mem_pieceDomain_of_pairGluingSymm g h).1, rfl⟩, h, ⟨(mem_pieceDomain_of_pairGluingSymm g h).2, rfl⟩⟩))

theorem relAfterSectors_of_foldGluing {a b : LabeledPiece × ComplexTwoSpace} (h : g.FoldGluing a b) : g.RelAfterSectors a b :=
  relAfterSectors_of_relAfterFolds g (Or.inr ⟨a, b, relAfterWalls_refl g (mem_pieceDomain_of_foldGluing g h).1, h, relAfterWalls_refl g (mem_pieceDomain_of_foldGluing g h).2⟩)

theorem relAfterSectors_of_sectorGluingSymm {a b : LabeledPiece × ComplexTwoSpace} (h : g.SectorGluingSymm a b) : g.RelAfterSectors a b :=
  Or.inr ⟨a, b, relAfterFolds_refl g (mem_pieceDomain_of_sectorGluingSymm g h).1, h, relAfterFolds_refl g (mem_pieceDomain_of_sectorGluingSymm g h).2⟩

def GeneratingGluingRel (x y : LabeledPiece × ComplexTwoSpace) : Prop := g.PairGluingSymm x y ∨ g.FoldGluing x y ∨ g.SectorGluingSymm x y

theorem relAfterSectors_of_generatingGluingRel {a b : LabeledPiece × ComplexTwoSpace} (h : GeneratingGluingRel g a b) : g.RelAfterSectors a b := by
  rcases h with h | h | h
  exacts [relAfterSectors_of_pairGluingSymm g h, relAfterSectors_of_foldGluing g h, relAfterSectors_of_sectorGluingSymm g h]
end

section
variable {c : ConstantChoice} {C₁ C₀ C R η : ℝ} (𝔞 : AssemblyData c C₁ C₀ C R η)

theorem isShallow_of_mem_modelFrameRegion [Fact ParameterBoundsHold] {u : ComplexTwoSpace} (h : u ∈ modelFrameRegion c 𝔞.gluingData 2 (2 / 5)) : IsShallow c (3 / 2 * 𝔞.gluingData.depth) u := by
  have hL := ((Fact.out : ParameterBoundsHold) 𝔞.gluingData 𝔞.isAdmissible).depth_ge
  obtain ⟨-, ⟨h1, h2⟩, -⟩ := h
  exact ⟨by linarith, by linarith⟩

variable (hU : ModelFrameRegionProperties c 𝔞.gluingData) [Fact SameImageCriteria] [Fact ChartFrameSystemExists] [Fact LinkEquivalenceAdaptedLocalIsometryProperties] [Fact FrameCarryingLaws]
include hU

theorem linkedWithEqualValues_of_middle_gluing [Fact ParameterBoundsHold] {a b : LabeledPiece × ComplexTwoSpace} (ha : IsChartedPoint 𝔞 a) (hb : IsChartedPoint 𝔞 b) (haM : a.1.1 = .middle)
    (hbM : b.1.1 = .middle) (h : 𝔞.gluingData.PairGluingSymm a b ∨ 𝔞.gluingData.TubeGluing .verticalDeck .verticalDeck true (fun p p' => p' = verticalFoldingMap p) a b ∨
      𝔞.gluingData.TubeGluing .verticalInv .verticalInv true (fun p p' => p' = verticalFoldingMap p) a b) :
    𝔞.LinkedWithEqualValues (chartKindOfPiece a.1.1) (complexPairToRealFourSpace a.2) (chartKindOfPiece b.1.1) (complexPairToRealFourSpace b.2) := by
  obtain ⟨Φ, hΦ, hR, hCar⟩ := 𝔞.gluedFrameData.exists_carry_across_gluing_boundary a b h (isShallow_of_mem_modelFrameRegion 𝔞 (ha.2 haM)) (isShallow_of_mem_modelFrameRegion 𝔞 (hb.2 hbM))
  refine linkedWithEqualValues_of_carriesFrameFunctionAt 𝔞 hU ha Φ hΦ (hR.mono fun w hw => relAfterSectors_of_relAfterFolds 𝔞.gluingData hw) fun s => ⟨boolSign (xor a.1.2 b.1.2), ?_⟩
  rw [haM, hbM]
  exact hCar

theorem linkedWithEqualValues_of_sectorGluing {a b : LabeledPiece × ComplexTwoSpace} (ha : IsChartedPoint 𝔞 a) (h : 𝔞.gluingData.SectorGluing a b) :
    𝔞.LinkedWithEqualValues (chartKindOfPiece a.1.1) (complexPairToRealFourSpace a.2) (chartKindOfPiece b.1.1) (complexPairToRealFourSpace b.2) := by
  obtain ⟨Φ, hΦ, hR, hCar⟩ := 𝔞.gluedFrameData.cellPotential_compatible.2.2 a b h
  obtain ⟨i, haM, hbK, -⟩ := h
  have hne : b.1.1 ≠ .middle := by rw [hbK]; exact sections_piece_ne_middle 𝔞.gluingData i
  refine linkedWithEqualValues_of_carriesFrameFunctionAt 𝔞 hU ha Φ hΦ (hR.mono fun w hw => relAfterSectors_of_sectorGluingSymm 𝔞.gluingData (Or.inl hw)) fun s => ⟨boolSign (xor a.1.2 b.1.2), ?_⟩
  rw [(chartFrame_and_chartPotential_of_ne_middle 𝔞 _ hne s).1, (chartFrame_and_chartPotential_of_ne_middle 𝔞 _ hne s).2, haM]
  exact hCar

theorem linkedWithEqualValues_of_horizontalNeg_tubeGluing [Fact MiddleDomainPropertiesHold] [Fact BubbleGluing.TubeStripPropertiesHold] [Fact FoldingMapsAreInvolutions] {a b : LabeledPiece × ComplexTwoSpace} (ha : IsChartedPoint 𝔞 a)
    (h : 𝔞.gluingData.TubeGluing .horizontalNeg .horizontalNeg true (fun p p' => p' = horizontalNegFoldingMap p) a b) :
    𝔞.LinkedWithEqualValues (chartKindOfPiece a.1.1) (complexPairToRealFourSpace a.2) (chartKindOfPiece b.1.1) (complexPairToRealFourSpace b.2) := by
  obtain ⟨haM, hbM, hfl, -, -, p, hp, p', -, htp, htp', hlr, hpp⟩ := h
  have hpp' : p' = horizontalNegFoldingMap p := hpp
  subst hpp'
  have hstrip := (Fact.out : BubbleGluing.TubeStripPropertiesHold) 𝔞.gluingData 𝔞.isAdmissible
  have hmt := (Fact.out : MiddleDomainPropertiesHold) 𝔞.gluingData 𝔞.isAdmissible
  have hmap := ((Fact.out : FoldingMapsAreInvolutions) 𝔞.gluingData 𝔞.isAdmissible).2.2.1.1
  obtain ⟨hS, hs3⟩ := hU.mem_strip_and_le_abs_log_of_mem p hp hlr (htp ▸ ha.2 haM)
  obtain ⟨Φ, hΦ, hCar⟩ := 𝔞.gluedFrameData.exists_carry_fold_cusp p hS hs3
  have sdom : ∀ q ∈ 𝔞.gluingData.tubeStrip .horizontalNeg 1, q ∈ 𝔞.gluingData.normalizedTubeDomain .horizontalNeg ∧ 𝔞.gluingData.normalizedTubeChart .horizontalNeg q ∈ 𝔞.gluingData.middleDomain := fun q hq =>
    (hmt.mem_middleDomain_iff_mem_tubeStrip .horizontalNeg q (by linarith [hq.2.2.2.2.1])).2
      ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, by linarith [hq.2.2.2.2.1], hq.2.2.2.2.2⟩
  obtain ⟨t, ht, hto, hpt⟩ := eventually_nhds_iff.1 (hΦ.and ((hstrip.isOpen_tubeStrip .horizontalNeg 1).mem_nhds hS))
  have hW : IsOpen (𝔞.gluingData.normalizedTubeChart .horizontalNeg '' (t ∩ 𝔞.gluingData.normalizedTubeDomain .horizontalNeg)) :=
    hstrip.isOpen_image_normalizedTubeChart .horizontalNeg _ (hto.inter (hstrip.isOpen_normalizedTubeDomain .horizontalNeg)) inter_subset_right
  have hmem : a.2 ∈ 𝔞.gluingData.normalizedTubeChart .horizontalNeg '' (t ∩ 𝔞.gluingData.normalizedTubeDomain .horizontalNeg) := ⟨p, ⟨hpt, hp⟩, htp⟩
  refine linkedWithEqualValues_of_carriesFrameFunctionAt 𝔞 hU ha Φ ?_ ?_ ?_
  · rw [← htp, ← htp']; exact (ht p hpt).1
  · filter_upwards [hW.mem_nhds hmem] with w hw
    obtain ⟨q, ⟨hqt, -⟩, rfl⟩ := hw
    obtain ⟨hq1, hq2⟩ := ht q hqt
    have hq3 := hmap.mapsTo hq2
    have hgl : 𝔞.gluingData.TubeGluing .horizontalNeg .horizontalNeg true (fun p p' => p' = horizontalNegFoldingMap p) (a.1, 𝔞.gluingData.normalizedTubeChart .horizontalNeg q)
        (b.1, Φ (𝔞.gluingData.normalizedTubeChart .horizontalNeg q)) := by
      rw [hq1]
      exact ⟨haM, hbM, hfl, (sdom q hq2).2, (sdom _ hq3).2, q, (sdom q hq2).1, _, (sdom _ hq3).1,
        rfl, rfl, hq2.2.2.2.2.1, rfl⟩
    exact relAfterSectors_of_foldGluing 𝔞.gluingData (Or.inr (Or.inr (Or.inl hgl)))
  · intro s
    refine ⟨-1, ?_⟩
    rw [haM, hbM, ← htp]
    exact hCar

theorem linkedWithEqualValues_of_generatingGluingRel [Fact ParameterBoundsHold] [Fact MiddleDomainPropertiesHold] [Fact BubbleGluing.TubeStripPropertiesHold] [Fact FoldingMapsAreInvolutions] {a b : LabeledPiece × ComplexTwoSpace} (ha : IsChartedPoint 𝔞 a)
    (hb : IsChartedPoint 𝔞 b) (h : GeneratingGluingRel 𝔞.gluingData a b) :
    𝔞.LinkedWithEqualValues (chartKindOfPiece a.1.1) (complexPairToRealFourSpace a.2) (chartKindOfPiece b.1.1) (complexPairToRealFourSpace b.2) := by
  rcases h with h | h | h
  · exact linkedWithEqualValues_of_middle_gluing 𝔞 hU ha hb (eq_middle_of_pairGluingSymm 𝔞.gluingData h).1 (eq_middle_of_pairGluingSymm 𝔞.gluingData h).2 (Or.inl h)
  · rcases h with h | h | h | h
    · exact linkedWithEqualValues_of_middle_gluing 𝔞 hU ha hb h.1 h.2.1 (Or.inr (Or.inl h))
    · exact linkedWithEqualValues_of_middle_gluing 𝔞 hU ha hb h.1 h.2.1 (Or.inr (Or.inr h))
    · exact linkedWithEqualValues_of_horizontalNeg_tubeGluing 𝔞 hU ha h
    · exact absurd (ha.2 h.1) (hU.not_mem_of_faceSelfGluing a b h)
  · rcases h with h | h
    · exact linkedWithEqualValues_of_sectorGluing 𝔞 hU ha h
    · exact linkedWithEqualValues_symm 𝔞 hU (mem_chartDomain_of_isChartedPoint 𝔞 hb) (mem_chartDomain_of_isChartedPoint 𝔞 ha) (linkedWithEqualValues_of_sectorGluing 𝔞 hU hb h)

theorem isChartedPoint_and_linkedWithEqualValues_of_reflTransGen [Fact ParameterBoundsHold] [Fact MiddleDomainPropertiesHold] [Fact BubbleGluing.TubeStripPropertiesHold] [Fact FoldingMapsAreInvolutions] {a b : LabeledPiece × ComplexTwoSpace} (ha : IsChartedPoint 𝔞 a)
    (h : Relation.ReflTransGen (GeneratingGluingRel 𝔞.gluingData) a b) :
    IsChartedPoint 𝔞 b ∧ 𝔞.LinkedWithEqualValues (chartKindOfPiece a.1.1) (complexPairToRealFourSpace a.2) (chartKindOfPiece b.1.1) (complexPairToRealFourSpace b.2) := by
  induction h with
  | refl => exact ⟨ha, linkedWithEqualValues_refl 𝔞 hU (mem_chartDomain_of_isChartedPoint 𝔞 ha)⟩
  | tail _ hcd ih =>
    obtain ⟨hc, hl⟩ := ih
    have hd := isChartedPoint_of_relAfterSectors 𝔞 hU hc (relAfterSectors_of_generatingGluingRel 𝔞.gluingData hcd)
    exact ⟨hd, linkedWithEqualValues_trans 𝔞 hU (mem_chartDomain_of_isChartedPoint 𝔞 ha) (mem_chartDomain_of_isChartedPoint 𝔞 hc) (mem_chartDomain_of_isChartedPoint 𝔞 hd) hl
      (linkedWithEqualValues_of_generatingGluingRel 𝔞 hU hc hd hcd)⟩
end

end GluingRelationLinking

namespace BubbleGluing
open GluingRelationLinking in
theorem pieceChartsLinked [Fact SameImageCriteria] [Fact ChartFrameSystemExists] [Fact LinkEquivalenceAdaptedLocalIsometryProperties] [Fact FrameCarryingLaws] [Fact GluingClassesFiniteAndGenerated] [Fact MiddleDomainPropertiesHold]
    [Fact BubbleGluing.TubeStripPropertiesHold] [Fact FoldingMapsAreInvolutions] [Fact ParameterBoundsHold] : PieceChartsLinked := by
  intro c C₁ C₀ C R η 𝔞 hU i j hi hj
  have hch : ∀ k : ChartKind, (k = ChartKind.centralPiece ∨ k = ChartKind.firstSidePiece ∨ k = ChartKind.secondSidePiece) → ∃ k' : GluingPiece, k = chartKindOfPiece k' := by
    rintro k (rfl | rfl | rfl)
    exacts [⟨.middle, rfl⟩, ⟨.firstEnd, rfl⟩, ⟨.secondEnd, rfl⟩]
  obtain ⟨i', rfl⟩ := hch i hi
  obtain ⟨j', rfl⟩ := hch j hj
  intro u hu v hv huv
  have ha := isChartedPoint_of_mem_chartDomain 𝔞 true hu
  have hb := isChartedPoint_of_mem_chartDomain 𝔞 true hv
  have pt := (Fact.out : SameImageCriteria) c C₁ C₀ C R η 𝔞 hU
  have hτ := (pt.1 _ ha.1 ha.2).1
  have hq : 𝔞.quotientFilling.quotientMap (𝔞.quotientModel.pieceMap (i', true) (realFourSpaceToComplexPair u)) = 𝔞.piecePoint j' (realFourSpaceToComplexPair v) := by
    refine (quotientMap_pieceMap_eq_piecePoint 𝔞 hU ha).trans ?_
    rw [chartMap_chartKindOfPiece, chartMap_chartKindOfPiece] at huv
    exact huv
  obtain ⟨b, hb'⟩ := (pt.1 _ hb.1 hb.2).2.2.2.2 _ hτ hq
  have hgb := isChartedPoint_of_mem_chartDomain 𝔞 b hv
  have hR : 𝔞.gluingData.RelAfterSectors ((i', true), realFourSpaceToComplexPair u) ((j', b), realFourSpaceToComplexPair v) :=
    (𝔞.quotientModel.isQuotientPresentation.eq_iff_rel _ _ _ ha.1 _ hgb.1).1 hb'
  obtain ⟨-, hl⟩ := isChartedPoint_and_linkedWithEqualValues_of_reflTransGen 𝔞 hU ha (((Fact.out : GluingClassesFiniteAndGenerated) 𝔞.gluingData 𝔞.isAdmissible _).2.2 _ hR)
  simpa only [complexPairToRealFourSpace_realFourSpaceToComplexPair] using hl

instance instFactLinkChartBounds
    [Fact SameImageCriteria] [Fact ChartFrameSystemExists] [Fact LinkEquivalenceAdaptedLocalIsometryProperties] [Fact FrameCarryingLaws] [Fact GluingClassesFiniteAndGenerated] [Fact MiddleDomainPropertiesHold]
    [Fact BubbleGluing.TubeStripPropertiesHold] [Fact FoldingMapsAreInvolutions] [Fact ParameterBoundsHold] : Fact PieceChartsLinked := ⟨pieceChartsLinked⟩
end BubbleGluing
end MonopoleEquations
