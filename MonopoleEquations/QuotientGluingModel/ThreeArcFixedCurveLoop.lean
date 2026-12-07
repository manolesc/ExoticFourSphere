import MonopoleEquations.QuotientGluingModel.DeckTubePointEndpoints
open scoped ComplexConjugate Real Topology
open Set Complex FourManifoldQuotient Metric
noncomputable section
namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.BubbleCollarCurves

theorem existsThreeArcFixedCurveLoop_of_propertiesHold [Fact TubeCoordMembership] [Fact CoverCoordsPropertiesHold] [Fact BasicCutoffProperties] [Fact BubbleGluing.ParameterBoundsHold] [Fact BubbleGluing.NormalizationPropertiesHold]
    [Fact BubbleGluing.TubeStripPropertiesHold] [Fact BubbleGluing.NeighborPropertiesHold] [Fact BubbleGluing.MiddleDomainPropertiesHold] [Fact BubbleGluing.TubeChartsCompatibleAtCrossings] : ExistsThreeArcFixedCurveLoop := by
  intro g hg C X _ _ _ M
  have hP := (Fact.out : BubbleGluing.ParameterBoundsHold) g hg
  have hv := angleExpNegDepth_lt_one hP
  have hv0 := angleExpNegDepth_pos g
  have hpi := Real.pi_gt_three
  have hval : Continuous fun s : unitInterval => (s : ℝ) := continuous_subtype_val
  let β0 : C(unitInterval, ComplexTwoSpace) := ⟨fun s => bubbleFaceTubePoint C s, continuous_bubbleFaceTubePoint C hg hP⟩
  let β1 : C(unitInterval, ComplexTwoSpace) := ⟨fun s => deckTubePointSheetZero C s, continuous_deckTubePointSheetZero C hg hP⟩
  let β2 : C(unitInterval, ComplexTwoSpace) := ⟨fun s => deckTubePointSheetNegOne C s, continuous_deckTubePointSheetNegOne C hg hP⟩
  let Λ0 : C(unitInterval, ℝ) := ⟨fun s => bubbleFaceAngle C s, continuous_bubbleFaceAngle C hg hP⟩
  let Λ1 : C(unitInterval, ℝ) := ⟨fun s => deckAngleSheetZero C s, continuous_deckAngleSheetZero C hg hP⟩
  let Λ2 : C(unitInterval, ℝ) := ⟨fun s => deckAngleSheetNegOne C s, continuous_deckAngleSheetNegOne C hg hP⟩
  let Φ0 : C(unitInterval, ℝ) := ⟨fun s => angleOfCollarMapIm C (doubleArctanAngle g s), (continuous_angleOfCollarMapIm C).comp ((continuous_doubleArctanAngle g).comp hval)⟩
  let Φ1 : C(unitInterval, ℝ) := ⟨fun s => angleOfCollarMapIm C (angleInterpToThree g s), (continuous_angleOfCollarMapIm C).comp ((continuous_angleInterpToThree g).comp hval)⟩
  let Φ2 : C(unitInterval, ℝ) := ⟨fun s => angleOfCollarMapIm C (angleInterpFromThree g s), (continuous_angleOfCollarMapIm C).comp ((continuous_angleInterpFromThree g).comp hval)⟩
  have hY10 := (closedPieceMap_deckTubePointSheetZero hg hP M (s := 0) le_rfl zero_le_one).1
  have hY20 := (closedPieceMap_deckTubePointSheetNegOne hg hP M (s := 0) le_rfl zero_le_one).1
  have hY21 := (closedPieceMap_deckTubePointSheetNegOne hg hP M (s := 1) zero_le_one le_rfl).1
  have hW2 := verticalGluedPair_horizontalDeckPoint_three hg hP M (by rw [← deckTubePointSheetNegOne_zero]; exact hY20)
  have hK : arg (deckRotatedCoordSheetZero C 1) = arg (deckRotatedCoordSheetNegOne C 0) := by
    obtain ⟨r, hr, he⟩ := hW2.2
    have : deckRotatedCoordSheetZero C 1 = (r : ℂ) * deckRotatedCoordSheetNegOne C 0 := by
      unfold deckRotatedCoordSheetZero deckRotatedCoordSheetNegOne; rw [deckTubePointSheetZero_one, deckTubePointSheetNegOne_zero, he, angleInterpToThree_one, angleInterpFromThree_zero]; ring
    rw [this, arg_real_mul _ hr]
  refine ⟨1, halfI, ![Φ0, Φ1, Φ2], ![β0, β1, β2], deckTubePointSheetZero C 0, deckTubePointSheetNegOne C 1, bubbleFaceTubePoint C 1, bubbleFaceTubePoint C 0, deckTubePointSheetZero C 1, deckTubePointSheetNegOne C 0,
    π + arg (-(bubbleFaceTubePoint C 1).1 / (deckTubePointSheetZero C 0).1), π + arg (-(bubbleFaceTubePoint C 0).1 / (deckTubePointSheetNegOne C 1).1), 0,
    bubbleFaceAngle C 1 - bubbleFaceAngle C 0, deckAngleSheetZero C 1 - deckAngleSheetZero C 0, deckAngleSheetNegOne C 1 - deckAngleSheetNegOne C 0, halfI_ne_zero, by rw [norm_halfI]; norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, angle_sum_eq_two_pi C hg hP hK, ?_⟩
  · show angleOfCollarMapIm C (doubleArctanAngle g 1) = angleOfCollarMapIm C (angleInterpToThree g 0)
    rw [doubleArctanAngle_one, angleInterpToThree_zero]
  · show angleOfCollarMapIm C (angleInterpToThree g 1) = angleOfCollarMapIm C (angleInterpFromThree g 0)
    rw [angleInterpToThree_one, angleInterpFromThree_zero]
  · show angleOfCollarMapIm C (angleInterpFromThree g 1) - angleOfCollarMapIm C (doubleArctanAngle g 0) = 2 * π
    rw [angleInterpFromThree_one, doubleArctanAngle_zero, angleOfCollarMapIm_add_four_pi]; ring
  · rw [deckTubePointSheetZero_zero, bubbleFaceTubePoint_one]
    refine horizontalGluedPair_deckPoint_bubbleFacePoint hg hP M (horizontalDeckPoint_zero_mem_tubeStrip C hg hP le_rfl (by linarith)) ?_ (abs_of_pos (expNegDepth_pos g))
      (localCoordAtOne_exp_angleExpNegDepth_mul_I g) (by rw [← deckTubePointSheetZero_zero]; exact hY10)
    rw [collarMapReAlongCurve_eq_of_areaCoord (C := C) (v := angleExpNegDepth g) (x := 0) (by
      rw [areaCoord_zero, angularTwist_eq_zero g (by linarith) (by linarith)]; ring)]
    push_cast; ring
  · rw [deckTubePointSheetNegOne_one, bubbleFaceTubePoint_zero]
    refine horizontalGluedPair_deckPoint_bubbleFacePoint hg hP M (horizontalDeckPoint_neg_one_mem_tubeStrip C hg hP (by linarith) (by linarith)) ?_
      (by rw [abs_neg, abs_of_pos (expNegDepth_pos g)]) ?_ (by rw [← deckTubePointSheetNegOne_one]; exact hY21)
    · rw [collarMapReAlongCurve_eq_of_areaCoord (C := C) (v := -angleExpNegDepth g + 4 * π) (x := -g.depth) (by
        rw [areaCoord_neg_depth, angularTwist_add_four_pi_eq_two g (by linarith) (by linarith)]; ring)]
      push_cast; ring
    · rw [exp_add_four_pi_mul_I]; exact localCoordAtOne_exp_neg_angleExpNegDepth_mul_I g
  · rw [deckTubePointSheetNegOne_zero, deckTubePointSheetZero_one]; exact hW2.1
  · exact ⟨fun s => (closedPieceMap_bubbleFaceTubePoint hg hP M s.2.1 s.2.2).1, rfl, rfl, Λ0,
      fun s => circleExp_bubbleFaceAngle_eq_phase C hg hP s.2.1 s.2.2, rfl⟩
  · exact ⟨fun s => (closedPieceMap_deckTubePointSheetZero hg hP M s.2.1 s.2.2).1, rfl, rfl, Λ1,
      fun s => circleExp_deckAngleSheetZero_eq_phase C hg hP s.2.1 s.2.2, rfl⟩
  · exact ⟨fun s => (closedPieceMap_deckTubePointSheetNegOne hg hP M s.2.1 s.2.2).1, rfl, rfl, Λ2,
      fun s => circleExp_deckAngleSheetNegOne_eq_phase C hg hP s.2.1 s.2.2, rfl⟩
  · intro j s
    fin_cases j
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [neg_one_mul]; exact (closedPieceMap_bubbleFaceTubePoint hg hP M s.2.1 s.2.2).2
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [one_mul]; exact (closedPieceMap_deckTubePointSheetZero hg hP M s.2.1 s.2.2).2
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [one_mul]; exact (closedPieceMap_deckTubePointSheetNegOne hg hP M s.2.1 s.2.2).2

instance instFactInstantonDeformation
    [Fact TubeCoordMembership] [Fact CoverCoordsPropertiesHold] [Fact BasicCutoffProperties] [Fact BubbleGluing.ParameterBoundsHold] [Fact BubbleGluing.NormalizationPropertiesHold]
    [Fact BubbleGluing.TubeStripPropertiesHold] [Fact BubbleGluing.NeighborPropertiesHold] [Fact BubbleGluing.MiddleDomainPropertiesHold] [Fact BubbleGluing.TubeChartsCompatibleAtCrossings] : Fact ExistsThreeArcFixedCurveLoop :=
  ⟨existsThreeArcFixedCurveLoop_of_propertiesHold⟩

end MonopoleEquations.BubbleGluing
