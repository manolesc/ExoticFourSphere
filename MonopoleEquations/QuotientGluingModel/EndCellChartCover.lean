import MonopoleEquations.QuotientGluingModel.PieceMapOpenEmbedding
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.PolarCellCoordinates
open MonopoleEquations.BubbleGluing

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

lemma involution_endCellChart (hr : 0 < g.heightUnit) (M : QuotientModel g C X) (i : Fin 2) (y : CircleProdCircle × (ℝ × ℝ)) (hy : ‖y.2‖ < 40) :
    M.tubularInvolution.involution (M.endCellChart i y) = M.pieceMap (![GluingPiece.firstEnd, GluingPiece.secondEnd] i, false) (scaledCellPoint g y) := by
  rw [endCellChart_eq, M.involution_pieceMap _ _ (by rw [pieceDomain_eq_endDomain_of_ne_middle g (endPiece_ne_middle i)]; exact scaledCellPoint_mem_endDomain g hr hy)]
  rfl

def IsCoveredByPieceOrEndCell (M : QuotientModel g C X) (x : X) : Prop :=
  (∃ p ∈ g.middlePieceAwayFromCorners, M.closedPieceMap p = x ∨ M.closedPieceMap p = M.tubularInvolution.involution x) ∨
  ∃ (i : Fin 2) (s : CircleProdCircle) (r : ℝ × ℝ), ‖r‖ ≤ 36 ∧
    (M.endCellChart i (s, r) = x ∨ M.endCellChart i (s, r) = M.tubularInvolution.involution x)

lemma isCoveredByPieceOrEndCell_pieceMap_middle (M : QuotientModel g C X) (b : Bool) {v : ComplexTwoSpace} (hv : v ∈ g.middlePieceAwayFromCorners) (hvM : v ∈ g.middleDomain) :
    IsCoveredByPieceOrEndCell M (M.pieceMap (.middle, b) v) := by
  left
  refine ⟨v, hv, ?_⟩
  have hm : M.closedPieceMap v = M.pieceMap (.middle, true) v := by unfold QuotientModel.closedPieceMap; rw [if_pos hvM]
  rw [hm]
  cases b
  · exact Or.inr (M.involution_pieceMap (.middle, false) v hvM).symm
  · exact Or.inl rfl

lemma isCoveredByPieceOrEndCell_pieceMap_end (hr : 0 < g.heightUnit) (M : QuotientModel g C X) (i : Fin 2) (b : Bool) {v : ComplexTwoSpace}
    (h1 : v.1 ≠ 0) (h2 : v.2 ≠ 0) (h35 : g.scaledLogNormRadius v ≤ 35) :
    IsCoveredByPieceOrEndCell M (M.pieceMap (![GluingPiece.firstEnd, GluingPiece.secondEnd] i, b) v) := by
  have hKd : v ∈ g.endDomain := ⟨h1, h2, by linarith⟩
  have hU : ∀ b', v ∈ g.pieceDomain (![GluingPiece.firstEnd, GluingPiece.secondEnd] i, b') := fun b' => by
    rw [pieceDomain_eq_endDomain_of_ne_middle g (endPiece_ne_middle i)]; exact hKd
  right
  refine ⟨i, (Circle.exp (arg v.1), Circle.exp (arg v.2)), (g.scaledLogNorm v.1, g.scaledLogNorm v.2), ?_, ?_⟩
  · show g.scaledLogNormRadius v ≤ 36
    linarith
  have hk : M.endCellChart i ((Circle.exp (arg v.1), Circle.exp (arg v.2)), (g.scaledLogNorm v.1, g.scaledLogNorm v.2)) =
      M.pieceMap (![GluingPiece.firstEnd, GluingPiece.secondEnd] i, true) v := by
    rw [endCellChart_eq]
    congr 1
    have e : g.heightUnit • ((g.scaledLogNorm v.1, g.scaledLogNorm v.2) : ℝ × ℝ) = (logNorm v.1, logNorm v.2) := by
      simp only [Prod.smul_mk, smul_eq_mul, GluingData.scaledLogNorm]
      congr 1 <;> field_simp
    show polarPoint (g.heightUnit • ((g.scaledLogNorm v.1, g.scaledLogNorm v.2) : ℝ × ℝ)) _ _ = v
    rw [e]
    exact polarPoint_logNorm_arg h1 h2
  rw [hk]
  cases b
  · exact Or.inr (M.involution_pieceMap (![GluingPiece.firstEnd, GluingPiece.secondEnd] i, false) v (hU false)).symm
  · exact Or.inl rfl

end MonopoleEquations.PolarCellCoordinates

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.PolarCellCoordinates

theorem endCellChartCover_holds [Fact ParameterBoundsHold] [Fact CompactPiecesSaturate] : EndCellChartCover := by
  intro g hadm C X _ _ _ M
  have hr := heightUnit_pos ((Fact.out : ParameterBoundsHold) g hadm)
  have hSat := (Fact.out : CompactPiecesSaturate) g hadm
  refine ⟨fun i => isOpenEmbedding_pieceMap_scaledCellPoint hr M (endPiece_ne_middle i), fun i j s s' r r' hr1 hr2 => ⟨?_, ?_⟩, fun x => ?_⟩
  · intro h
    rw [involution_endCellChart hr M j (s', r') hr2, endCellChart_eq] at h
    have hR := (M.isQuotientPresentation.eq_iff_rel _ _ _ (by rw [pieceDomain_eq_endDomain_of_ne_middle g (endPiece_ne_middle i)]; exact scaledCellPoint_mem_endDomain g hr hr1) _
      (by rw [pieceDomain_eq_endDomain_of_ne_middle g (endPiece_ne_middle j)]; exact scaledCellPoint_mem_endDomain g hr hr2)).1 h
    have := eq_of_relAfterSectors_of_ne_middle (endPiece_ne_middle i) (endPiece_ne_middle j) hR
    simp at this
  · intro h
    rw [endCellChart_eq, endCellChart_eq] at h
    have hR := (M.isQuotientPresentation.eq_iff_rel _ _ _ (by rw [pieceDomain_eq_endDomain_of_ne_middle g (endPiece_ne_middle i)]; exact scaledCellPoint_mem_endDomain g hr hr1) _
      (by rw [pieceDomain_eq_endDomain_of_ne_middle g (endPiece_ne_middle j)]; exact scaledCellPoint_mem_endDomain g hr hr2)).1 h
    have := eq_of_relAfterSectors_of_ne_middle (endPiece_ne_middle i) (endPiece_ne_middle j) hR
    simp only [Prod.mk.injEq] at this
    have hij := this.1.1
    fin_cases i <;> fin_cases j <;> simp_all
  · show IsCoveredByPieceOrEndCell M x
    obtain ⟨i, u, hu, rfl⟩ := M.isQuotientPresentation.exists_eq x
    obtain ⟨j, v, hv, hR⟩ := hSat.2 i u hu
    have hvU := (hSat.1 j).2 hv
    rw [(M.isQuotientPresentation.eq_iff_rel i j u hu v hvU).2 hR]
    rcases j with ⟨K, b⟩
    cases K with
    | middle => exact isCoveredByPieceOrEndCell_pieceMap_middle M b hv hvU
    | firstEnd => exact isCoveredByPieceOrEndCell_pieceMap_end (i := 0) hr M b hv.1 hv.2.1 hv.2.2
    | secondEnd => exact isCoveredByPieceOrEndCell_pieceMap_end (i := 1) hr M b hv.1 hv.2.1 hv.2.2

instance instFactEndCellChartCover [Fact ParameterBoundsHold] [Fact CompactPiecesSaturate] : Fact EndCellChartCover :=
  ⟨endCellChartCover_holds⟩

end MonopoleEquations.BubbleGluing
