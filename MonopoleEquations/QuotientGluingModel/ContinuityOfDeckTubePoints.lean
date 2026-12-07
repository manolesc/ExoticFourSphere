import MonopoleEquations.QuotientGluingModel.DeckTubePoints
open scoped ComplexConjugate Real Topology
open Set Complex FourManifoldQuotient Metric
noncomputable section
namespace MonopoleEquations.BubbleCollarCurves
open MonopoleEquations.BubbleGluing

section
variable (g : GluingData)
theorem continuous_scaledCenteredCoord : Continuous (scaledCenteredCoord g) := by unfold scaledCenteredCoord; fun_prop
theorem continuous_doubleArctanAngle : Continuous (doubleArctanAngle g) := by
  unfold doubleArctanAngle; exact continuous_const.mul (Real.continuous_arctan.comp ((continuous_scaledCenteredCoord g).div_const _))
theorem continuous_angleInterpToThree : Continuous (angleInterpToThree g) := by unfold angleInterpToThree; fun_prop
theorem continuous_angleInterpFromThree : Continuous (angleInterpFromThree g) := by unfold angleInterpFromThree; fun_prop
end

theorem continuous_arg_comp_of_re_pos {f : unitInterval → ℂ} (hf : Continuous f) (hre : ∀ s, 0 < (f s).re) :
    Continuous fun s => arg (f s) :=
  continuous_iff_continuousAt.2 fun s =>
    (continuousAt_arg (mem_slitPlane_iff.2 (Or.inl (hre s)))).comp hf.continuousAt

section
variable {g : GluingData} (C : FixedCurveCollar g) [Fact TubeCoordMembership] [Fact BasicCutoffProperties] [Fact BubbleGluing.TubeStripPropertiesHold]

theorem continuous_normalizedTubeChart_comp {D : TubeFace} (hg : g.IsAdmissible) {p : unitInterval → ComplexTwoSpace} (hp : Continuous p)
    (hd : ∀ s, p s ∈ g.normalizedTubeDomain D) : Continuous fun s => g.normalizedTubeChart D (p s) :=
  continuous_iff_continuousAt.2 fun s =>
    (((Fact.out : BubbleGluing.TubeStripPropertiesHold) g hg).isSmoothLocalDiffeomorphAt_normalizedTubeChart D _ (hd s)).contMDiffAt.continuousAt.comp hp.continuousAt

theorem continuous_bubbleFaceTubePoint (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) : Continuous fun s : unitInterval => bubbleFaceTubePoint C s :=
  continuous_normalizedTubeChart_comp (g := g) hg ((continuous_bubbleFacePoint C).comp ((continuous_scaledCenteredCoord g).comp (continuous_subtype_val : Continuous fun s : unitInterval => (s : ℝ))))
    fun s => (bubbleFacePoint_mem_strip_domain_and_tube C hg hP (abs_scaledCenteredCoord_le g s.2.1 s.2.2)).2.1

theorem continuous_deckTubePointSheetZero (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) : Continuous fun s : unitInterval => deckTubePointSheetZero C s :=
  continuous_normalizedTubeChart_comp (g := g) hg ((continuous_horizontalDeckPoint C 0).comp ((continuous_angleInterpToThree g).comp (continuous_subtype_val : Continuous fun s : unitInterval => (s : ℝ))))
    fun s => (horizontalDeckPoint_zero_mem_tubeStrip C hg hP (angleInterpToThree_bounds g hP s.2.1 s.2.2).1 (angleInterpToThree_bounds g hP s.2.1 s.2.2).2).2.1

theorem continuous_deckTubePointSheetNegOne (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) : Continuous fun s : unitInterval => deckTubePointSheetNegOne C s :=
  continuous_normalizedTubeChart_comp (g := g) hg ((continuous_horizontalDeckPoint C (-1)).comp ((continuous_angleInterpFromThree g).comp (continuous_subtype_val : Continuous fun s : unitInterval => (s : ℝ))))
    fun s => (horizontalDeckPoint_neg_one_mem_tubeStrip C hg hP (angleInterpFromThree_bounds g hP s.2.1 s.2.2).1 (angleInterpFromThree_bounds g hP s.2.1 s.2.2).2).2.1

theorem continuous_bubbleFaceAngle (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) : Continuous fun s : unitInterval => bubbleFaceAngle C s := by
  have ha : Continuous fun s : unitInterval => expNegDepthSqAddImag g (scaledCenteredCoord g s) := by
    unfold expNegDepthSqAddImag; have := (continuous_scaledCenteredCoord g).comp (continuous_subtype_val : Continuous fun s : unitInterval => (s : ℝ)); fun_prop
  have hK : Continuous fun s : unitInterval => bubbleFaceRotatedCoord C s := by
    unfold bubbleFaceRotatedCoord
    have h1 := (continuous_bubbleFaceTubePoint C hg hP).fst
    have h2 := continuous_arg_comp_of_re_pos ha fun s => re_expNegDepthSqAddImag_pos g _
    fun_prop
  unfold bubbleFaceAngle
  exact (continuous_const.mul (continuous_arg_comp_of_re_pos ha fun s => re_expNegDepthSqAddImag_pos g _)).add
    (continuous_arg_comp_of_re_pos hK fun s => bubbleFaceRotatedCoord_re_pos C hg hP s.2.1 s.2.2)

theorem continuous_deckAngleSheetZero (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) : Continuous fun s : unitInterval => deckAngleSheetZero C s := by
  have ht := (continuous_angleInterpToThree g).comp (continuous_subtype_val : Continuous fun s : unitInterval => (s : ℝ))
  have hK : Continuous fun s : unitInterval => deckRotatedCoordSheetZero C s := by
    unfold deckRotatedCoordSheetZero; have h1 := (continuous_deckTubePointSheetZero C hg hP).fst; fun_prop
  exact ht.add (continuous_arg_comp_of_re_pos hK fun s => deckRotatedCoordSheetZero_re_pos C hg hP s.2.1 s.2.2)

theorem continuous_deckAngleSheetNegOne (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) : Continuous fun s : unitInterval => deckAngleSheetNegOne C s := by
  have ht := (continuous_angleInterpFromThree g).comp (continuous_subtype_val : Continuous fun s : unitInterval => (s : ℝ))
  have hK : Continuous fun s : unitInterval => deckRotatedCoordSheetNegOne C s := by
    unfold deckRotatedCoordSheetNegOne; have h1 := (continuous_deckTubePointSheetNegOne C hg hP).fst; fun_prop
  exact ht.add (continuous_arg_comp_of_re_pos hK fun s => deckRotatedCoordSheetNegOne_re_pos C hg hP s.2.1 s.2.2)
end

section
variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]
  [Fact TubeCoordMembership] [Fact CoverCoordsPropertiesHold]

theorem closedPieceMap_bubbleFaceTubePoint (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) (M : QuotientModel g C X) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    bubbleFaceTubePoint C s ∈ M.offFixedPiece ∧ M.closedPieceMap (bubbleFaceTubePoint C s) = M.tubularInvolution.tube ((1, Circle.exp (angleOfCollarMapIm C (doubleArctanAngle g s))), -halfI) := by
  have ht := abs_scaledCenteredCoord_le g h0 h1
  obtain ⟨hs, -, hpc⟩ := bubbleFacePoint_mem_strip_domain_and_tube C hg hP ht
  have hv : |doubleArctanAngle g s| < 1 := lt_of_le_of_lt (abs_doubleArctanAngle_le g h0 h1) (angleExpNegDepth_lt_one hP)
  have hZ := hasCoverCoords_bubbleFacePoint C (collarMapReAlongCurve_doubleArctanAngle_eq_zero C hP h0 h1) (exp_doubleArctanAngle_mul_I g s) hv hs
  obtain ⟨-, hm⟩ := closedPieceMap_eq_tube_neg_halfI_of_hasCoverCoords hg M hZ
  refine ⟨mem_offFixedPiece_of_closedPieceMap_eq_tube M (mem_setOfLogRadiusGe_zero_of_mem_middlePiece hpc) (neg_ne_zero.2 halfI_ne_zero) (by rw [norm_neg, norm_halfI]; norm_num) hm, hm⟩

theorem closedPieceMap_deckTubePointSheetZero (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) (M : QuotientModel g C X) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    deckTubePointSheetZero C s ∈ M.offFixedPiece ∧ M.closedPieceMap (deckTubePointSheetZero C s) = M.tubularInvolution.tube ((1, Circle.exp (angleOfCollarMapIm C (angleInterpToThree g s))), halfI) := by
  have hb := angleInterpToThree_bounds g hP h0 h1
  obtain ⟨hs, -, hpc⟩ := horizontalDeckPoint_zero_mem_tubeStrip C hg hP hb.1 hb.2
  obtain ⟨-, hm⟩ := closedPieceMap_eq_tube_halfI_of_hasCoverCoords hg M (hasCoverCoords_horizontalDeckPoint C hs)
  exact ⟨mem_offFixedPiece_of_closedPieceMap_eq_tube M (mem_setOfLogRadiusGe_zero_of_mem_middlePiece hpc) halfI_ne_zero (by rw [norm_halfI]; norm_num) hm, hm⟩

theorem closedPieceMap_deckTubePointSheetNegOne (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) (M : QuotientModel g C X) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    deckTubePointSheetNegOne C s ∈ M.offFixedPiece ∧ M.closedPieceMap (deckTubePointSheetNegOne C s) = M.tubularInvolution.tube ((1, Circle.exp (angleOfCollarMapIm C (angleInterpFromThree g s))), halfI) := by
  have hb := angleInterpFromThree_bounds g hP h0 h1
  obtain ⟨hs, -, hpc⟩ := horizontalDeckPoint_neg_one_mem_tubeStrip C hg hP hb.1 hb.2
  obtain ⟨-, hm⟩ := closedPieceMap_eq_tube_halfI_of_hasCoverCoords hg M (hasCoverCoords_horizontalDeckPoint C hs)
  exact ⟨mem_offFixedPiece_of_closedPieceMap_eq_tube M (mem_setOfLogRadiusGe_zero_of_mem_middlePiece hpc) halfI_ne_zero (by rw [norm_halfI]; norm_num) hm, hm⟩
end

end MonopoleEquations.BubbleCollarCurves
