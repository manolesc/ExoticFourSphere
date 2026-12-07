import MonopoleEquations.QuotientGluingModel.HorizontalHoleBasePoint
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing

open MonopoleEquations.VerticalHoleBasePoint in
theorem horizontalPairJoinsFolds_holds [Fact TubeCoordMembership] [Fact OffFixedPieceCharacterization] [Fact NeighborPropertiesHold] [Fact ParameterBoundsHold] : HorizontalPairJoinsFolds := by
  intro g hg C X _ _ _ M
  have hP := (Fact.out : ParameterBoundsHold) g hg
  have hNb := (Fact.out : NeighborPropertiesHold) g hg
  have hMem : TubeCoordMembership := Fact.out
  have hoff := ((Fact.out : OffFixedPieceCharacterization) g hg C X M).1
  obtain ⟨-, -, -, -, -, hq0, -⟩ := parameter_bounds_of_cutoffProfileProperties hP
  obtain ⟨hn, hn'⟩ := norm_holeBasePoint_add_one_and_conj g.expNegDepth
  have hre' : (conj (holeBasePoint g.expNegDepth)).re ≤ holeBasePointRe g.expNegDepth := by rw [conj_re]; exact le_of_eq rfl
  refine ⟨holeBasePoint g.expNegDepth, conj (holeBasePoint g.expNegDepth), hn, hn', ne_one_of_re_le_of_lt_one (le_of_eq rfl) (holeBasePointRe_lt_one hq0),
    ne_one_of_re_le_of_lt_one hre' (holeBasePointRe_lt_one hq0), horizontalGluedPair_holeBasePoint hP hg hMem hNb M hoff, ?_, ?_⟩
  · intro v hv hre ϑ
    exact verticalDeckFoldedPair_tubeNearZeroNegOne hP hg hMem hNb M hoff hv hre ϑ
  · intro v hv hre ϑ
    rw [conj_re] at hre
    exact verticalInvFoldedPair_tubeAtInfinityAdd hP hg hMem hNb M hoff hv hre ϑ

instance instFactHorizontalPairJoinsFolds [Fact TubeCoordMembership] [Fact OffFixedPieceCharacterization] [Fact NeighborPropertiesHold]
    [Fact ParameterBoundsHold] : Fact HorizontalPairJoinsFolds := ⟨horizontalPairJoinsFolds_holds⟩

end MonopoleEquations.BubbleGluing
