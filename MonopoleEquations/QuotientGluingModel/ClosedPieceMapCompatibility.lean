import MonopoleEquations.QuotientGluingModel.SectorFaceContinuity
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SectorContinuity
open MonopoleEquations.BubbleGluing

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

theorem pieceDomain_endPiece (g : GluingData) (i : Fin 6) (b : Bool) : g.pieceDomain ((g.sectors i).endPiece, b) = g.endDomain := by
  fin_cases i <;> rfl

theorem mem_endDomain_and_closedPieceMap_eq_pieceMap_of_inSector (hk : TubeAtlas g.params) (hs : g.NormalizedTubeChartProperties) (hn : g.TubeNeighborProperties) (M : QuotientModel g C X) (i : Fin 6)
    {u κ : ComplexTwoSpace} (h : g.InSector i u κ) (hlt : g.scaledLogNormRadius κ < 40) :
    κ ∈ g.endDomain ∧ M.closedPieceMap u = M.pieceMap ((g.sectors i).endPiece, !(g.sectors i).flipsLabel) κ := by
  obtain ⟨h1, h2⟩ := inSector_coord_ne_zero hs hn h
  have hK : κ ∈ g.endDomain := ⟨h1, h2, hlt⟩
  refine ⟨hK, ?_⟩
  unfold QuotientModel.closedPieceMap
  by_cases hM : u ∈ g.middleDomain
  · rw [if_pos hM]
    have hU : κ ∈ g.pieceDomain ((g.sectors i).endPiece, !(g.sectors i).flipsLabel) := by rw [pieceDomain_endPiece]; exact hK
    refine (M.isQuotientPresentation.eq_iff_rel (.middle, true) _ u hM κ hU).mpr ?_
    have hr : ∀ a : LabeledPiece × ComplexTwoSpace, a.2 ∈ g.pieceDomain a.1 → g.RelAfterFolds a a := fun a ha => Or.inl (Or.inl ⟨ha, rfl⟩)
    exact Or.inr ⟨((.middle, true), u), (((g.sectors i).endPiece, !(g.sectors i).flipsLabel), κ), hr _ hM,
      Or.inl ⟨i, rfl, rfl, by simp, hM, hK, h⟩, hr _ hU⟩
  · rw [if_neg hM]
    have hex : ∃ i κ, g.InSector i u κ := ⟨i, κ, h⟩
    rw [dif_pos hex]
    have key : ∀ j κ', g.InSector j u κ' →
        M.pieceMap ((g.sectors j).endPiece, !(g.sectors j).flipsLabel) κ' = M.pieceMap ((g.sectors i).endPiece, !(g.sectors i).flipsLabel) κ := by
      intro j κ' hj
      obtain rfl := inSector_index_eq hn hj h
      obtain rfl := inSector_coord_eq hk hj h
      rfl
    exact key _ _ hex.choose_spec.choose_spec

theorem continuousOn_closedPieceMap (hk : TubeAtlas g.params) (hs : g.NormalizedTubeChartProperties) (hn : g.TubeNeighborProperties) (hO : IsOpen g.middleDomain)
    (M : QuotientModel g C X) : ContinuousOn M.closedPieceMap (g.setOfLogRadiusGe 0) := by
  intro u hu
  by_cases hM : u ∈ g.middleDomain
  · have hc : ContinuousAt (M.pieceMap (.middle, true)) u :=
      (M.isQuotientPresentation.isLocalDiffeomorphAt (.middle, true) u hM).contMDiffAt.continuousAt
    have he : M.pieceMap (.middle, true) =ᶠ[𝓝 u] M.closedPieceMap := by
      filter_upwards [hO.mem_nhds hM] with v hv
      unfold QuotientModel.closedPieceMap
      rw [if_pos hv]
    exact (hc.congr he).continuousWithinAt
  · have : ∃ i κ, g.InSector i u κ ∧ g.scaledLogNormRadius κ ≤ 30 := by
      by_contra hc
      push Not at hc
      exact hM ⟨hu.1, fun D p hp he => by linarith [hu.2 D p hp he], fun i κ h => hc i κ h⟩
    obtain ⟨i, κ, hin, hle⟩ := this
    obtain ⟨h1, h2⟩ := inSector_coord_ne_zero hs hn hin
    obtain ⟨κf, hc, hκ, hev⟩ := exists_continuousAt_eventually_inSector hk hs hn hin
    have hlt : ∀ᶠ v in 𝓝 u, g.scaledLogNormRadius (κf v) < 40 :=
      ((continuousAt_scaledLogNormRadius g h1 h2).comp_of_eq hc hκ).eventually_lt continuousAt_const
        (by simp only [Function.comp, hκ]; linarith)
    have hK : κ ∈ g.pieceDomain ((g.sectors i).endPiece, !(g.sectors i).flipsLabel) := by
      rw [pieceDomain_endPiece]; exact ⟨h1, h2, by linarith⟩
    have hce : ContinuousAt (M.pieceMap ((g.sectors i).endPiece, !(g.sectors i).flipsLabel)) κ :=
      (M.isQuotientPresentation.isLocalDiffeomorphAt _ κ hK).contMDiffAt.continuousAt
    have hcomp := hce.comp_of_eq hc hκ
    have heq : M.closedPieceMap =ᶠ[𝓝[g.setOfLogRadiusGe 0] u] (M.pieceMap ((g.sectors i).endPiece, !(g.sectors i).flipsLabel) ∘ κf) := by
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [hev, hlt] with v hv hv' _
      exact (mem_endDomain_and_closedPieceMap_eq_pieceMap_of_inSector hk hs hn M i hv hv').2
    have hu' : M.closedPieceMap u = (M.pieceMap ((g.sectors i).endPiece, !(g.sectors i).flipsLabel) ∘ κf) u := by
      simp only [Function.comp, hκ]
      exact (mem_endDomain_and_closedPieceMap_eq_pieceMap_of_inSector hk hs hn M i hin (by linarith)).2
    exact hcomp.continuousWithinAt.congr_of_eventuallyEq heq hu'

end MonopoleEquations.SectorContinuity

namespace MonopoleEquations.BubbleGluing

theorem closedPieceMapCompatible [Fact CompactPiecesSaturate] [Fact NeighborPropertiesHold] [Fact TubeStripPropertiesHold] [Fact TopologicalPropertiesHold] : ClosedPieceMapCompatible := by
  intro g hg C X _ _ _ M
  have hk : TubeAtlas g.params := hg.1
  have hs : g.NormalizedTubeChartProperties := (Fact.out : TubeStripPropertiesHold) g hg
  have hn : g.TubeNeighborProperties := (Fact.out : NeighborPropertiesHold) g hg
  have hO : IsOpen g.middleDomain := ((Fact.out : TopologicalPropertiesHold) g hg).isOpen_pieceDomain (.middle, true)
  have hC := ((Fact.out : CompactPiecesSaturate) g hg).1 (.middle, true)
  exact ⟨hC.1, hC.2, SectorContinuity.continuousOn_closedPieceMap hk hs hn hO M,
    fun i u _ κ h hlt => SectorContinuity.mem_endDomain_and_closedPieceMap_eq_pieceMap_of_inSector hk hs hn M i h hlt⟩

instance instFactClosedPieceMapCompatible
    [Fact CompactPiecesSaturate] [Fact NeighborPropertiesHold] [Fact TubeStripPropertiesHold] [Fact TopologicalPropertiesHold] : Fact ClosedPieceMapCompatible := ⟨closedPieceMapCompatible⟩

end MonopoleEquations.BubbleGluing
