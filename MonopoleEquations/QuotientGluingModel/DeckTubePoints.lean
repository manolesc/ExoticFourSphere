import MonopoleEquations.QuotientGluingModel.DeckPointsInTubeStrip
open scoped ComplexConjugate Real Topology
open Set Complex FourManifoldQuotient Metric
noncomputable section
namespace MonopoleEquations.BubbleCollarCurves
open MonopoleEquations.BubbleGluing

section
variable {g : GluingData} (C : FixedCurveCollar g)

def bubbleFaceTubePoint (s : ℝ) : ComplexTwoSpace := g.normalizedTubeChart .horizontalNeg (bubbleFacePoint C (scaledCenteredCoord g s))
def deckTubePointSheetZero (s : ℝ) : ComplexTwoSpace := g.normalizedTubeChart .horizontalDeck (horizontalDeckPoint C (angleInterpToThree g s) 0)
def deckTubePointSheetNegOne (s : ℝ) : ComplexTwoSpace := g.normalizedTubeChart .horizontalDeck (horizontalDeckPoint C (angleInterpFromThree g s) (-1))
def bubbleFaceRotatedCoord (s : ℝ) : ℂ := (bubbleFaceTubePoint C s).1 * exp (-((((-2 * arg (expNegDepthSqAddImag g (scaledCenteredCoord g s))) : ℝ) : ℂ) * I))
def deckRotatedCoordSheetZero (s : ℝ) : ℂ := (deckTubePointSheetZero C s).1 * exp (-(((angleInterpToThree g s : ℝ) : ℂ) * I))
def deckRotatedCoordSheetNegOne (s : ℝ) : ℂ := (deckTubePointSheetNegOne C s).1 * exp (-(((angleInterpFromThree g s : ℝ) : ℂ) * I))
def bubbleFaceAngle (s : ℝ) : ℝ := -2 * arg (expNegDepthSqAddImag g (scaledCenteredCoord g s)) + arg (bubbleFaceRotatedCoord C s)
def deckAngleSheetZero (s : ℝ) : ℝ := angleInterpToThree g s + arg (deckRotatedCoordSheetZero C s)
def deckAngleSheetNegOne (s : ℝ) : ℝ := angleInterpFromThree g s + arg (deckRotatedCoordSheetNegOne C s)

theorem bubbleFaceRotatedCoord_eq (t : ℝ) (s : ℝ) (ht : t = scaledCenteredCoord g s) :
    bubbleFaceRotatedCoord C s = (cutoffHorizontalCoord g (g.fromNormalized .horizontalNeg (bubbleFacePoint C t)))⁻¹ := by
  subst ht
  have hn : ‖(bubbleFacePoint C (scaledCenteredCoord g s)).2‖ = 1 := norm_horizontalNegBaseCoord_ofReal_mul_I g _
  unfold bubbleFaceRotatedCoord bubbleFaceTubePoint
  rw [normalizedTubeChart_horizontalNeg_fst g _ hn]
  show -(g.horizontalNegBaseCoord (scaledCenteredCoord g s * I) * _)⁻¹ * _ = _
  rw [mul_inv, ← neg_mul, neg_inv_horizontalNegBaseCoord_ofReal_mul_I]
  have e : exp (-((((-2 * arg (expNegDepthSqAddImag g (scaledCenteredCoord g s))) : ℝ) : ℂ) * I)) =
      exp (((2 * arg (expNegDepthSqAddImag g (scaledCenteredCoord g s)) : ℝ) : ℂ) * I) := by congr 1; push_cast; ring
  rw [e, mul_comm (conj (expNegDepthSqAddImag g (scaledCenteredCoord g s)) / expNegDepthSqAddImag g (scaledCenteredCoord g s)), mul_assoc,
    conj_div_mul_exp_two_arg_eq_one (expNegDepthSqAddImag_ne_zero g _), mul_one]

theorem deckRotatedCoordSheetZero_eq (s : ℝ) : deckRotatedCoordSheetZero C s = ((Real.exp (collarMapReAlongCurve C (angleInterpToThree g s) - ((0 : ℤ) : ℝ) * g.depth) : ℝ) : ℂ) *
    cutoffHorizontalCoord g (g.fromNormalized .horizontalDeck (horizontalDeckPoint C (angleInterpToThree g s) 0)) := by
  unfold deckRotatedCoordSheetZero deckTubePointSheetZero
  rw [normalizedTubeChart_horizontalDeck_fst]
  show exp (((collarMapReAlongCurve C (angleInterpToThree g s) - ((0 : ℤ) : ℝ) * g.depth : ℝ) : ℂ) + ((angleInterpToThree g s : ℝ) : ℂ) * I) * _ * _ = _
  rw [mul_comm _ (exp _), ← mul_assoc, ← Complex.exp_add, ofReal_exp]
  congr 2; ring

theorem deckRotatedCoordSheetNegOne_eq (s : ℝ) : deckRotatedCoordSheetNegOne C s = ((Real.exp (collarMapReAlongCurve C (angleInterpFromThree g s) - ((-1 : ℤ) : ℝ) * g.depth) : ℝ) : ℂ) *
    cutoffHorizontalCoord g (g.fromNormalized .horizontalDeck (horizontalDeckPoint C (angleInterpFromThree g s) (-1))) := by
  unfold deckRotatedCoordSheetNegOne deckTubePointSheetNegOne
  rw [normalizedTubeChart_horizontalDeck_fst]
  show exp (((collarMapReAlongCurve C (angleInterpFromThree g s) - ((-1 : ℤ) : ℝ) * g.depth : ℝ) : ℂ) + ((angleInterpFromThree g s : ℝ) : ℂ) * I) * _ * _ = _
  rw [mul_comm _ (exp _), ← mul_assoc, ← Complex.exp_add, ofReal_exp]
  congr 2; ring

theorem inv_re_pos_of_re_pos {z : ℂ} (h : 0 < z.re) : 0 < z⁻¹.re := by
  rw [inv_re]; apply div_pos h
  rw [normSq_pos]; intro h0; rw [h0, zero_re] at h; exact lt_irrefl _ h

theorem ofReal_mul_re_pos {r : ℝ} {z : ℂ} (hr : 0 < r) (h : 0 < z.re) : 0 < ((r : ℂ) * z).re := by
  rw [re_ofReal_mul]; exact mul_pos hr h

variable [Fact TubeCoordMembership] [Fact BasicCutoffProperties]

theorem bubbleFaceRotatedCoord_re_pos (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 0 < (bubbleFaceRotatedCoord C s).re := by
  rw [bubbleFaceRotatedCoord_eq C _ s rfl]
  exact inv_re_pos_of_re_pos (cutoffHorizontalCoord_re_pos g hP (bubbleFacePoint_mem_strip_domain_and_tube C hg hP (abs_scaledCenteredCoord_le g h0 h1)).2.1.2.2)

theorem deckRotatedCoordSheetZero_re_pos (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 0 < (deckRotatedCoordSheetZero C s).re := by
  have hb := angleInterpToThree_bounds g hP h0 h1
  rw [deckRotatedCoordSheetZero_eq]
  exact ofReal_mul_re_pos (Real.exp_pos _) (cutoffHorizontalCoord_re_pos g hP (horizontalDeckPoint_zero_mem_tubeStrip C hg hP hb.1 hb.2).2.1.2.2)

theorem deckRotatedCoordSheetNegOne_re_pos (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 0 < (deckRotatedCoordSheetNegOne C s).re := by
  have hb := angleInterpFromThree_bounds g hP h0 h1
  rw [deckRotatedCoordSheetNegOne_eq]
  exact ofReal_mul_re_pos (Real.exp_pos _) (cutoffHorizontalCoord_re_pos g hP (horizontalDeckPoint_neg_one_mem_tubeStrip C hg hP hb.1 hb.2).2.1.2.2)

theorem circleExp_bubbleFaceAngle_eq_phase (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    Circle.exp (bubbleFaceAngle C s) = phase (bubbleFaceTubePoint C s).1 := (phase_eq_circleExp_add_arg_of_re_pos _ (bubbleFaceRotatedCoord_re_pos C hg hP h0 h1)).symm
theorem circleExp_deckAngleSheetZero_eq_phase (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    Circle.exp (deckAngleSheetZero C s) = phase (deckTubePointSheetZero C s).1 := (phase_eq_circleExp_add_arg_of_re_pos _ (deckRotatedCoordSheetZero_re_pos C hg hP h0 h1)).symm
theorem circleExp_deckAngleSheetNegOne_eq_phase (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    Circle.exp (deckAngleSheetNegOne C s) = phase (deckTubePointSheetNegOne C s).1 := (phase_eq_circleExp_add_arg_of_re_pos _ (deckRotatedCoordSheetNegOne_re_pos C hg hP h0 h1)).symm
end

end MonopoleEquations.BubbleCollarCurves
