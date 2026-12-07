import MonopoleEquations.QuotientGluingModel.OffFixedPieceMembership
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace InvolutionFixedPoints

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]
variable [Fact EtalePreservedByFolding] [Fact TopologicalPropertiesHold] [Fact PairGluingIsFolding] [Fact FoldGluingRespectsRelAfterWalls] [Fact MiddleDomainPropertiesHold] [Fact TubeStripPropertiesHold]
  [Fact ClosedPieceMapCompatible] [Fact HorizontalDeckFoldRelProperties] [Fact TubeChartsCompatibleAtCrossings]

theorem expNegDepth_eq_exp : ((g.expNegDepth : ℝ) : ℂ) = exp (((-1 : ℤ) : ℝ) * g.depth : ℝ) := by
  simp [GluingData.expNegDepth, Complex.ofReal_exp]

theorem mem_offFixedPiece_horizontalDeck_iff (hg : g.IsAdmissible) [ClosedFourManifold X] (M : QuotientModel g C X)
    (N : ℂ) (s θ : ℝ) (hN : ‖N‖ = 1) (hp : (N, exp ((s : ℂ) + θ * I)) ∈ g.normalizedTubeDomain .horizontalDeck)
    (hPc : g.normalizedTubeChart .horizontalDeck (N, exp ((s : ℂ) + θ * I)) ∈ g.middlePieceAwayFromCorners) :
    (g.normalizedTubeChart .horizontalDeck (N, exp ((s : ℂ) + θ * I)) ∈ M.offFixedPiece ↔
      ¬ ∃ j : ℤ, 2 * g.areaCoord s + g.twists.angularTwist θ = j) := by
  set p : ComplexTwoSpace := (N, exp ((s : ℂ) + θ * I)) with hpdef
  have hMt : g.normalizedTubeChart .horizontalDeck p ∈ g.middleDomain := ((Fact.out : ClosedPieceMapCompatible) g hg C X M).2.1 hPc
  have h0 : g.scaledLogNorm p.1 = 0 := scaledLogNorm_eq_zero_of_norm_eq_one hN
  have hS := mem_tubeStrip_of_scaledLogNorm_lt_one hg hp (by rw [h0]; norm_num) hMt
  have hinj := ((Fact.out : TubeStripPropertiesHold) g hg).injOn_normalizedTubeChart .horizontalDeck
  constructor
  · rintro ⟨-, hY⟩ ⟨j, hj⟩
    apply hY
    rw [involution_closedPieceMap_eq_iff_relAfterSectors M hMt]
    apply relAfterSectors_of_foldGluing (a := ((.middle, true), g.normalizedTubeChart .horizontalDeck p)) (b := ((.middle, false), g.normalizedTubeChart .horizontalDeck p)) hMt hMt
    exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, hMt, hMt, p, hp, p, hp, rfl, rfl,
      by rw [h0]; norm_num, horizontalDeckFoldRel_self_of_eq_int hN hj⟩))
  · intro hno
    refine ⟨hPc.1, fun hfix => ?_⟩
    have h := (involution_closedPieceMap_eq_iff_relAfterSectors M hMt).1 hfix
    obtain ⟨-, hex, -⟩ := (Fact.out : HorizontalDeckFoldRelProperties) g hg
    obtain ⟨p', hp', hf⟩ := hex p hS
    obtain ⟨hp'd, hp'M⟩ := normalizedTubeChart_mem_middleDomain_of_mem_tubeStrip hg hp'
    have hb0 : g.FoldGluing ((.middle, true), g.normalizedTubeChart .horizontalDeck p) ((.middle, false), g.normalizedTubeChart .horizontalDeck p') :=
      Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, hMt, hp'M, p, hp, p', hp'd, rfl, rfl,
        by rw [h0]; norm_num, hf⟩))
    have hr : g.RelAfterWalls ((.middle, false), g.normalizedTubeChart .horizontalDeck p') ((.middle, false), g.normalizedTubeChart .horizontalDeck p) :=
      relAfterWalls_bnot_of_foldGluing_of_relAfterSectors hg true _ _ h hb0
    have J := ((Fact.out : TubeChartsCompatibleAtCrossings) g hg).2.2
    rcases eq_or_verticalGluing_of_relAfterWalls_middle false hr with e | ⟨hxM, hyM, r, hr, r', hr', hW, hlt, (⟨e1, e2⟩ | ⟨e1, e2⟩)⟩
    · have hpp : p' = p := hinj hp'd hp e
      rw [hpp] at hf
      exact hno (exists_int_eq_of_horizontalDeckFoldRel 0 hf rfl (by simp))
    · have hrS := mem_tubeStrip_of_scaledLogNorm_lt_one hg hr hlt (e1 ▸ hxM)
      obtain ⟨hper, hJ⟩ := J r hrS p' hp'd e1
      rw [← hW, e2] at hJ
      have hpp : p = g.horizontalDeckPeriodMap p' := hinj hp hper hJ
      have h2 : p.2 = (g.expNegDepth : ℂ) * p'.2 := congrArg Prod.snd hpp
      refine hno (exists_int_eq_of_horizontalDeckFoldRel 1 hf rfl ?_)
      rw [h2, expNegDepth_eq_exp, mul_comm, ← mul_assoc, ← Complex.exp_add]
      have e0 : (((((1 : ℤ) : ℝ) * g.depth : ℝ)) : ℂ) + ((((-1 : ℤ) : ℝ) * g.depth : ℝ) : ℂ) = 0 := by
        push_cast; ring
      rw [e0, Complex.exp_zero, one_mul]
    · have hrS := mem_tubeStrip_of_scaledLogNorm_lt_one hg hr hlt (e1 ▸ hyM)
      obtain ⟨hper, hJ⟩ := J r hrS p hp e1
      rw [← hW, e2] at hJ
      have hpp : p' = g.horizontalDeckPeriodMap p := hinj hp'd hper hJ
      have h2 : p'.2 = (g.expNegDepth : ℂ) * p.2 := congrArg Prod.snd hpp
      refine hno (exists_int_eq_of_horizontalDeckFoldRel (-1) hf rfl ?_)
      rw [h2, expNegDepth_eq_exp, mul_comm]

end InvolutionFixedPoints
end MonopoleEquations.BubbleGluing
