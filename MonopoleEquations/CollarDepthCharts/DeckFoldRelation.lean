import MonopoleEquations.CollarDepthCharts.DeckTranslationFundamentalPiece
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.DeckTranslationRelation

theorem deckFoldRelationSpec_of_collarHeightSpec [Fact CollarHeightSpec] [Fact DepthFunctionProperties] : DeckFoldRelationSpec := by
  have hD : DepthFunctionProperties := Fact.out
  have hHH : CollarHeightSpec := Fact.out
  filter_upwards [hD] with c hc
  obtain ⟨-, -, hA, -⟩ := hc
  refine ⟨1, le_rfl, ?_⟩
  filter_upwards [eventually_ge_atTop (1000 * c.lengthOffset)] with L hL
  intro g _ hgL be hbe
  have hL1 : 1 ≤ g.depth := by rw [hgL]; linarith
  refine ⟨fun x => isDeckOrFoldRelated_refl x, isDeckOrFoldRelated_invariants_of_isAdmissibleBaseDepth hbe, fun X hX => ?_⟩
  obtain ⟨hXH, hXD⟩ := hX
  obtain ⟨hsm, hpos, hmono⟩ := hHH c g.depth hA (by rw [hgL]; exact hL)
  have hH : ContDiff ℝ ∞ X.heightFunction := hXH ▸ hsm
  have hHp : ∀ h, 0 < deriv X.heightFunction h := fun h => hXH ▸ (hpos h).1
  have hHm : StrictMono X.heightFunction := hXH ▸ hmono
  refine ⟨fun y hy => ⟨?_, isSmoothNear_collarChart X hH hy.1, fderiv_collarChart_isInvertible X hH hHp hy.1, fun a b => isDeckRelated_collarChart_angleShift X hy.1 a b,
    isFoldRelated_collarChart_negPlaneInvolution X hy.1⟩, fun y hy y' hy' h => exists_angleShift_of_isDeckOrFoldRelated_collarChart X hHm.injective hy.1 hy'.1 h,
    fun ρ hρ x _ h0 hx => eventually_forall_related_lt_evenCoordsNorm X hH hHm hL1 hρ (by rw [X.heightFunction_neg, hXH]; linarith) hx⟩
  show (realFourSpaceToComplexPair (X.collarChart y)).2 ∈ g.cuspComplement
  rw [realFourSpaceToComplexPair_collarChart]; exact (hXD (y 1) (y 0) hy.1).1.1

instance instFactDeckFoldRelationSpec [Fact CollarHeightSpec] [Fact DepthFunctionProperties] : Fact DeckFoldRelationSpec :=
  ⟨deckFoldRelationSpec_of_collarHeightSpec⟩

end MonopoleEquations.BubbleGluing
