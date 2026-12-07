import MonopoleEquations.AreaEstimates.GluingHypotheses
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeckGluingCoordinates
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData} {g : GluingData}

theorem constants_bounds_of_gluingHypotheses (h : P.GluingHypotheses g) : 10 < P.baseModulus ∧ 1000 * P.baseModulus ≤ g.depth ∧ 20 ≤ P.constants.initialDepth ∧ 1 ≤ P.constants.lengthOffset ∧
    P.constants.initialDepth + 2 ≤ P.constants.terminalDepth ∧ 100 * (P.constants.terminalDepth + P.constants.lengthOffset) ≤ P.baseModulus := by
  have ok := h.standardHypotheses.isAdmissible
  have hs1 := ok.twenty_le_initialDepth; have hA := ok.one_le_lengthOffset; have hs3 := ok.initialDepth_add_two_le_terminalDepth; have hl0 := ok.hundred_mul_terminalDepth_add_lengthOffset_le; have hss := ok.one_le_neckShift
  have hB0 := ok.ten_mul_radius_le_stretchThreshold
  have hbig := h.le_depth
  simp only [LengthIndependentData.collarLength, LengthIndependentData.halfBaseModulus, LengthIndependentData.bumpRadius] at hbig hB0
  refine ⟨by linarith, by nlinarith, hs1, hA, hs3, hl0⟩

theorem ten_lt_baseModulus_and_depth (h : P.GluingHypotheses g) : 10 < P.baseModulus ∧ 10 < g.depth := by
  have := constants_bounds_of_gluingHypotheses h; exact ⟨this.1, by linarith [this.2.1]⟩

theorem modulusChange_modulusChange_eq (h : P.GluingHypotheses g) : (∀ z, P.modulusChange P.baseModulus g.depth (P.modulusChange g.depth P.baseModulus z) = z) ∧
    ∀ x, P.modulusChange g.depth P.baseModulus (P.modulusChange P.baseModulus g.depth x) = x := by
  obtain ⟨h0, h1⟩ := ten_lt_baseModulus_and_depth h
  have G := h.standardHypotheses.modulusChangeSpec.modulusChange_comp
  refine ⟨fun z => ?_, fun x => ?_⟩
  · rw [(G _ _ _ h1 h0 h1 z).1, (G _ _ _ h1 h1 h1 z).2]
  · rw [(G _ _ _ h0 h1 h0 x).1, (G _ _ _ h0 h0 h0 x).2]

theorem contDiff_modulusChange (h : P.GluingHypotheses g) : ContDiff ℝ ∞ (P.modulusChange g.depth P.baseModulus) ∧ ContDiff ℝ ∞ (P.modulusChange P.baseModulus g.depth) := by
  obtain ⟨h0, h1⟩ := ten_lt_baseModulus_and_depth h
  have S := h.standardHypotheses.modulusChangeSpec.isSmoothDiffeomorphFamily.contDiffOn_map
  constructor
  · have := S.comp_contDiff (f := fun z : ℂ => ((g.depth, P.baseModulus), z))
      (contDiff_const.prodMk contDiff_id) (fun z => ⟨⟨h1, h0⟩, trivial⟩)
    exact this
  · have := S.comp_contDiff (f := fun z : ℂ => ((P.baseModulus, g.depth), z))
      (contDiff_const.prodMk contDiff_id) (fun z => ⟨⟨h0, h1⟩, trivial⟩)
    exact this

theorem latticeTransplant_id [Fact TwoArtanhHalfProperties] (l : ℝ) (z : ℂ) : latticeTransplant l id z = z := by
  unfold latticeTransplant
  split_ifs with hr
  · have := ((Fact.out : TwoArtanhHalfProperties).twoArtanhHalf_localCoord_exp (latticeReduce l z) (by linarith)).1
    simp only [id]; rw [this]; simp only [latticeReduce]; ring
  · rfl

theorem scaledBubbleTwist_zero [Fact BubbleTwistProperties] (l : ℝ) : scaledBubbleTwist P.twists.radialTwist l 0 = id := by
  funext ζ
  have := (((Fact.out : BubbleTwistProperties) P.twists).2.2 0 (Real.exp (2 * l) * ζ)).1
  simp only [scaledBubbleTwist, this, id]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; simp

theorem twistedCoordinate_zero_modulusChange [Fact BubbleTwistProperties] [Fact TwoArtanhHalfProperties] (h : P.GluingHypotheses g) (z : ℂ) :
    P.twistedCoordinate g.depth 0 (P.modulusChange g.depth P.baseModulus z) = z := by
  simp only [LengthIndependentData.twistedCoordinate, Function.comp, (modulusChange_modulusChange_eq h).1, scaledBubbleTwist_zero, latticeTransplant_id]

theorem cuspDepth_modulusChange_eq [Fact BubbleTwistProperties] [Fact TwoArtanhHalfProperties] (h : P.GluingHypotheses g) (z : ℂ) :
    P.cuspDepthOfData (P.modulusChange g.depth P.baseModulus z) = cuspDepth P.constants g.depth z := by
  have := ((h.standardHypotheses.coordinateFamilySpec.twistCoordOfLog_twistedCoordinate g.depth 0 (ten_lt_baseModulus_and_depth h).2 (P.modulusChange g.depth P.baseModulus z)).2.2)
  rw [twistedCoordinate_zero_modulusChange h] at this; exact this.symm

end MonopoleEquations.NeckGluingCoordinates
