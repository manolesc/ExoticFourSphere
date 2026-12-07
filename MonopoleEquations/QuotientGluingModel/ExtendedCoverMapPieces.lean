import MonopoleEquations.QuotientGluingModel.ExtendedCoverInjectivityHypotheses
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.ExtendedCoverInjectivity
open MonopoleEquations.BubbleGluing

theorem isLocalDiffeomorphAt_congr_of_eventuallyEq {E H E' H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {M N : Type} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
    {f g : M → N} {x : M} (hf : IsLocalDiffeomorphAt I J ∞ f x) (h : f =ᶠ[𝓝 x] g) :
    IsLocalDiffeomorphAt I J ∞ g x := by
  obtain ⟨Φ, hx, heq⟩ := hf
  obtain ⟨O, hOs, hO, hxO⟩ := mem_nhds_iff.1 h
  let Ψ : PartialDiffeomorph I J M N ∞ :=
    { toPartialEquiv := Φ.toPartialEquiv.restr O
      open_source := Φ.open_source.inter hO
      open_target := Φ.toOpenPartialHomeomorph.isOpen_inter_preimage_symm hO
      contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono inter_subset_left
      contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left }
  refine ⟨Ψ, ⟨hx, hxO⟩, ?_⟩
  intro y hy
  have h1 : f y = g y := hOs hy.2
  rw [← h1]
  exact heq hy.1

variable (g : GluingData)

theorem mem_pieceDomain_of_hasExtendedCoverCoords (hB : g.TubeNeighborProperties) {y : ComplexTwoSpace} {a : LabeledPiece × ComplexTwoSpace} (h : g.HasExtendedCoverCoords y a) : a.2 ∈ g.pieceDomain a.1 := by
  rw [pieceDomain_middle g (middleTubePoint_and_label_of_hasExtendedCoverCoords g hB h).1.1]; exact h.1

theorem mem_pieceDomain_swapLabel_of_hasExtendedCoverCoords (hB : g.TubeNeighborProperties) {y : ComplexTwoSpace} {a : LabeledPiece × ComplexTwoSpace} (h : g.HasExtendedCoverCoords y a) :
    a.2 ∈ g.pieceDomain (swapLabel a.1) := by
  have : (swapLabel a.1, a.2).1.1 = .middle := (middleTubePoint_and_label_of_hasExtendedCoverCoords g hB h).1.1
  rw [pieceDomain_middle g this]; exact h.1

theorem relAfterSectors_of_relAfterWalls {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterWalls a b) : g.RelAfterSectors a b := Or.inl (Or.inl h)
theorem relAfterSectors_of_relAfterFolds {a b : LabeledPiece × ComplexTwoSpace} (h : g.RelAfterFolds a b) : g.RelAfterSectors a b := Or.inl h

variable {g} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

theorem extendedCoverMap_eq_pieceMap (hB : g.TubeNeighborProperties) (hZ : g.ExtendedCoverCoordsProperties) (M : QuotientModel g C X) {y : ComplexTwoSpace} {a : LabeledPiece × ComplexTwoSpace}
    (ha : g.HasExtendedCoverCoords y a) : M.extendedCoverMap y = M.pieceMap a.1 a.2 := by
  have h : ∃ a, g.HasExtendedCoverCoords y a := ⟨a, ha⟩
  unfold QuotientModel.extendedCoverMap
  rw [dif_pos h]
  have hw := hZ.pieces_related y _ a h.choose_spec ha
  exact (M.isQuotientPresentation.eq_iff_rel _ _ _ (mem_pieceDomain_of_hasExtendedCoverCoords g hB h.choose_spec) _ (mem_pieceDomain_of_hasExtendedCoverCoords g hB ha)).2 (relAfterSectors_of_relAfterWalls g hw)

end MonopoleEquations.ExtendedCoverInjectivity
