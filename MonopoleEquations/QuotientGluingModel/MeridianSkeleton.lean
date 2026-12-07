import MonopoleEquations.QuotientGluingModel.QuotientModelGluedPairs

open scoped ComplexConjugate Real
open Set Metric Complex unitInterval FourManifoldQuotient

noncomputable section
namespace MonopoleEquations

namespace LogRadiusRetraction
open MonopoleEquations.BubbleGluing

theorem setOfLogRadiusGe_subset_zero (g : GluingData) {t : ℝ} (ht : 0 ≤ t) : g.setOfLogRadiusGe t ⊆ g.setOfLogRadiusGe 0 := by
  intro u hu
  exact ⟨hu.1, fun D p hp he => le_trans ht (hu.2 D p hp he)⟩

theorem truncLogRadius_pos_of_mem (g : GluingData) (D : TubeFace) {t : ℝ} (ht : 0 < t) {u : ComplexTwoSpace} (hu : u ∈ g.setOfLogRadiusGe t) :
    0 < g.truncLogRadius D 1 u := by
  unfold GluingData.truncLogRadius
  split_ifs with h
  · obtain ⟨hd, he⟩ := h.choose_spec
    exact lt_min (lt_of_lt_of_le ht (hu.2 D _ hd he)) one_pos
  · exact one_pos

theorem exists_continuous_retraction (g : GluingData) (hret : g.ExistsRetractionFamily) : ∃ ret : C(↥genericLocus × I, ComplexTwoSpace),
    (∀ q, ret q ∈ g.setOfLogRadiusGe (q.2 : ℝ)) ∧ ∀ p : ↥genericLocus, p.1 ∈ g.setOfLogRadiusGe 0 → ret (p, 0) = p.1 := by
  obtain ⟨r, hr, hr2⟩ := hret
  refine ⟨⟨fun q => r ((q.2 : ℝ), q.1.1), ?_⟩, ?_, ?_⟩
  · exact hr.comp_continuous (by fun_prop) (fun q => ⟨q.2.2, q.1.2⟩)
  · intro q
    exact (hr2 q.2 q.2.2).1 q.1.1 q.1.2
  · intro p hp
    exact (hr2 0 ⟨le_refl _, zero_le_one⟩).2 p.1 hp

theorem unitInterval_coe_pos_of_ne_zero {s : I} (hs : s ≠ 0) : 0 < (s : ℝ) :=
  lt_of_le_of_ne s.2.1 (fun h => hs (Subtype.ext h.symm))

end LogRadiusRetraction

namespace BubbleGluing

open LogRadiusRetraction in
theorem existsSkeletonWithMeridianExponent_holds [Fact TopologicalPropertiesHold] [Fact ClosedPieceMapCompatible] [Fact OffFixedPieceCharacterization] [Fact EndCellChartCover] [Fact HorizontalGluedPairFamily] [Fact VerticalPairFamilies]
    [Fact HorizontalNegFoldedPairFamily] [Fact HorizontalDeckFoldedPairFamily] [Fact SameQuotientEqvGenGluedPairs] [Fact MidVerticalPairs] [Fact MidHorizontalPairs] [Fact HorizontalPairJoinsFolds]
    [Fact FirstEndCellArgLoop] [Fact SecondEndCellArgLoop] [Fact FoldedPairArgRelations] [Fact ExistsHalfMeridianPath] [Fact ExistsThreeArcFixedCurveLoop] : ExistsSkeletonWithMeridianExponent := by
  intro g hg C X _ _ _ M hret
  have hM := (Fact.out : ClosedPieceMapCompatible) g hg C X M
  have hOff := (Fact.out : OffFixedPieceCharacterization) g hg C X M
  have hCell := (Fact.out : EndCellChartCover) g hg C X M
  have hV := (Fact.out : VerticalPairFamilies) g hg C X M
  have hFib := (Fact.out : SameQuotientEqvGenGluedPairs) g hg C X M
  have hMidV := (Fact.out : MidVerticalPairs) g hg C X M
  have hMidH := (Fact.out : MidHorizontalPairs) g hg C X M
  have hJ0 := (Fact.out : HorizontalPairJoinsFolds) g hg C X M
  have hK1 := (Fact.out : FirstEndCellArgLoop) g hg C X M
  have hK2 := (Fact.out : SecondEndCellArgLoop) g hg C X M
  have hZ1 := (Fact.out : FoldedPairArgRelations) g hg C X M
  have hMer := (Fact.out : ExistsHalfMeridianPath) g hg C X M
  have hDel := (Fact.out : ExistsThreeArcFixedCurveLoop) g hg C X M
  obtain ⟨fW1, hW1⟩ := (Fact.out : HorizontalGluedPairFamily) g hg C X M
  obtain ⟨⟨fW2, hW2⟩, ⟨f25, h25⟩, ⟨f35, h35⟩⟩ := hV
  obtain ⟨f13, h13⟩ := (Fact.out : HorizontalNegFoldedPairFamily) g hg C X M
  obtain ⟨f23, h23⟩ := (Fact.out : HorizontalDeckFoldedPairFamily) g hg C X M
  obtain ⟨ret, hret1, hret0⟩ := exists_continuous_retraction g hret
  have hcpt : IsCompact (g.setOfLogRadiusGe 0) := ((Fact.out : TopologicalPropertiesHold) g hg).isCompact_setOfLogRadiusGe 0 (by norm_num) (by norm_num)
  obtain ⟨z14, z24, hc14, hc24, hl14, hl24, hmidW1⟩ := hMidH
  obtain ⟨w, w', hw, hw', hw1, hw1', hJW, hJ25, hJ35⟩ := hJ0
  obtain ⟨t1, p1, p2, p2', p3, p3', p1', d1, d2, d3, b1, b2, b3, β1, β2, β3,
    k1a, k1b, k1c, k1d, k1e, k1f, k1g⟩ := hK1
  obtain ⟨t2, q1, q2, q2', q3, q3', q1', e1, e2, e3, c1, c2, c3, γ1, γ2, γ3,
    k2a, k2b, k2c, k2d, k2e, k2f, k2s, k2g⟩ := hK2
  obtain ⟨⟨zc1, zc2, ze1, ze2, zd, zd1, zd2, zd3, z1a, z1b, z1c, z1d, z1s⟩,
    ⟨zp, zp15, zp45, zpd1, zpd2, zpd3, z2a, z2b, z2c, z2s⟩⟩ := hZ1
  obtain ⟨mt, mr, mφ, mβ, mp, mp', md, mr0, mr1, mP, mA, mE⟩ := hMer
  obtain ⟨dt, dz, dφ, dβ, dc1, dc2, dk1, dk2, dp15, dp45, dd1, dd2, dd3, db0, db1, db2,
    dz0, dz1, dφ1, dφ2, dφ3, dW1, dW1', dW2, dA0, dA1, dA2, dsum, dE⟩ := hDel
  let S : FundamentalPiece M.tubularInvolution := {
    piece := g.setOfLogRadiusGe 0
    map := M.closedPieceMap
    subset_genericLocus := fun u hu => hu.1
    isCompact_piece := hcpt
    continuousOn_map := hM.2.2.1
    cornerFreePart := g.middlePieceAwayFromCorners
    cornerFreePart_subset := fun u hu => hu.1
    isCompact_cornerFreePart := hM.1
    cellChart := M.endCellChart
    isOpenEmbedding_cellChart := hCell.1
    cellChart_ne_involution_cellChart := hCell.2.1
    exists_map_eq_or_mem_cell := hCell.2.2
    retraction := ret
    retraction_mem := fun q => setOfLogRadiusGe_subset_zero g q.2.2.1 (hret1 q)
    retraction_zero := hret0
    retraction_mem_offFixed_of_ne_zero := fun p s hs => by
      have hpos := unitInterval_coe_pos_of_ne_zero hs
      have hmem := hret1 (p, s)
      exact hOff.1 _ (setOfLogRadiusGe_subset_zero g s.2.1 hmem) (truncLogRadius_pos_of_mem g _ hpos hmem) (truncLogRadius_pos_of_mem g _ hpos hmem)
    faceGluingOneFour := fW1
    faceGluingFourFive := fW2
    faceGluingTwoFive := f25
    faceGluingThreeFive := f35
    faceGluingOneThree := f13
    faceGluingTwoThree := f23
    related_of_sameQuotient := fun p hp p' hp' hq => Relation.EqvGen.mono
      (fun a b h => by simpa only [hW1, hW2, h25, h35, h13, h23] using h) p p' (hFib p hp p' hp' hq)
    margin := Real.exp (-g.depth / 2)
    margin_pos := hMidV.1
    margin_lt := hMidV.2.1
    faceGluingFourFive_has_middle := fun u hu ϑ => (hW2 _ _ _).2 (hMidV.2.2.1 u hu ϑ)
    faceGluingTwoFive_has_middle := fun u hu ϑ => (h25 _ _ _).2 (hMidV.2.2.2.1 u hu ϑ)
    faceGluingThreeFive_has_middle := fun u hu ϑ => (h35 _ _ _).2 (hMidV.2.2.2.2 u hu ϑ)
    offsetOneFour := z14
    offsetTwoFour := z24
    continuousOn_offsetOneFour := hc14
    continuousOn_offsetTwoFour := hc24
    norm_offsetOneFour_lt_and_re_pos := hl14
    norm_offsetTwoFour_lt_and_re_neg := hl24
    faceGluingOneFour_has_middle := fun x hx ϑ => (hW1 _ _ _).2 (hmidW1 x hx ϑ)
    exists_pair_on_circle := ⟨w, w', hw, hw', hw1, hw1', fun ϑ => ⟨π, (hW1 _ _ _).2 (hJW ϑ)⟩,
      fun v hv hvr ϑ => ⟨π, (h25 _ _ _).2 (hJ25 v hv hvr ϑ)⟩,
      fun v hv hvr ϑ => ⟨π, (h35 _ _ _).2 (hJ35 v hv hvr ϑ)⟩⟩
    exists_argPath_loop := ⟨t1, p1, p2, p2', p3, p3', p1', d1, d2, d3, b1, b2, b3, β1, β2, β3,
      (hW2 _ _ _).2 k1a, (hW1 _ _ _).2 k1b, (h35 _ _ _).2 k1c, k1d, k1e, k1f, k1g⟩
    windingFace := 1
    windingCell := 0
    windingPiece := 0
    exists_three_path_slice_cycle := ⟨t2, q1, q2, q2', q3, q3', q1', e1, e2, e3, c1, c2, c3, γ1, γ2, γ3,
      (h25 _ _ _).2 k2a, (h13 _ _ _).2 k2b, (hW2 _ _ _).2 k2c, k2d, k2e, k2f,
      by push_cast; linarith, k2g⟩
    exists_corner_identification_cycle := ⟨zc1, zc2, ze1, ze2, zd, zd1, zd2, zd3, (h23 _ _ _).2 z1a, (hW1 _ _ _).2 z1b,
      (hW1 _ _ _).2 z1c, (h13 _ _ _).2 z1d, by push_cast; linarith⟩
    exists_vertex_identification_cycle := ⟨zp, zp15, zp45, zpd1, zpd2, zpd3, (h23 _ _ _).2 z2a, (h23 _ _ _).2 z2b,
      (hW2 _ _ _).2 z2c, by push_cast; linarith⟩
    faceCount_combination_eq_zero_or_one := Or.inr (by norm_num)
    meridianSign := -1
    meridianSign_eq_one_or_neg_one := Or.inr rfl
    exists_meridian_path := ⟨mt, mr, mφ, mβ, mp, mp', md, mr0, mr1, (h13 _ _ _).2 mP, mA, fun s => by
      rw [mE s]; congr 3; push_cast; ring_nf⟩
    circleLoopSign := 1
    circleLoopSign_eq_one_or_neg_one := Or.inl rfl
    circleLoopDegree := 1
    exists_circleLoop_paths := ⟨dt, dz, dφ, dβ, dc1, dc2, dk1, dk2, dp15, dp45, dd1, dd2, dd3, db0, db1, db2,
      dz0, dz1, dφ1, dφ2, by push_cast; linarith, (hW1 _ _ _).2 dW1, (hW1 _ _ _).2 dW1',
      (hW2 _ _ _).2 dW2, dA0, dA1, dA2, by push_cast; linarith, dE⟩ }
  refine ⟨S, fun A => ?_⟩
  simp only [FundamentalPiece.meridianExponent, FundamentalPiece.baseMeridianExponent, S]
  ring

instance instFactExistsSkeletonWithMeridianExponent
    [Fact TopologicalPropertiesHold] [Fact ClosedPieceMapCompatible] [Fact OffFixedPieceCharacterization] [Fact EndCellChartCover] [Fact HorizontalGluedPairFamily] [Fact VerticalPairFamilies]
    [Fact HorizontalNegFoldedPairFamily] [Fact HorizontalDeckFoldedPairFamily] [Fact SameQuotientEqvGenGluedPairs] [Fact MidVerticalPairs] [Fact MidHorizontalPairs] [Fact HorizontalPairJoinsFolds]
    [Fact FirstEndCellArgLoop] [Fact SecondEndCellArgLoop] [Fact FoldedPairArgRelations] [Fact ExistsHalfMeridianPath] [Fact ExistsThreeArcFixedCurveLoop] : Fact ExistsSkeletonWithMeridianExponent :=
  ⟨existsSkeletonWithMeridianExponent_holds⟩

theorem meridianGeneratesOfUnimodularFilling_of_skeleton [Fact AdmissibleHasRetractionFamily] [Fact ExistsSkeletonWithMeridianExponent] [Fact FourManifoldQuotient.FillingMeridianGenerates] : MeridianGeneratesOfUnimodularFilling := by
  intro g hg C X _ _ _ M A Sg _ _ _ Fl hA he
  obtain ⟨S, hS⟩ := (Fact.out : ExistsSkeletonWithMeridianExponent) g hg C X M ((Fact.out : AdmissibleHasRetractionFamily) g hg)
  exact (Fact.out : FourManifoldQuotient.FillingMeridianGenerates) X M.tubularInvolution S A Sg Fl hA (by rw [hS]; exact he)

instance instFactMeridianGeneratesOfUnimodularFilling [Fact AdmissibleHasRetractionFamily] [Fact ExistsSkeletonWithMeridianExponent]
    [Fact FourManifoldQuotient.FillingMeridianGenerates] : Fact MeridianGeneratesOfUnimodularFilling := ⟨meridianGeneratesOfUnimodularFilling_of_skeleton⟩

end BubbleGluing
end MonopoleEquations
