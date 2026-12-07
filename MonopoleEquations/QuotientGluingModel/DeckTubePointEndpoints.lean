import MonopoleEquations.QuotientGluingModel.DeckPointGluedPairs
open scoped ComplexConjugate Real Topology
open Set Complex FourManifoldQuotient Metric
noncomputable section
namespace MonopoleEquations.BubbleCollarCurves
open MonopoleEquations.BubbleGluing

section
variable {g : GluingData} (C : FixedCurveCollar g)

theorem bubbleFaceTubePoint_zero : bubbleFaceTubePoint C 0 = g.normalizedTubeChart .horizontalNeg (bubbleFacePoint C (-g.expNegDepth)) := by unfold bubbleFaceTubePoint; rw [scaledCenteredCoord_zero]
theorem bubbleFaceTubePoint_one : bubbleFaceTubePoint C 1 = g.normalizedTubeChart .horizontalNeg (bubbleFacePoint C g.expNegDepth) := by unfold bubbleFaceTubePoint; rw [scaledCenteredCoord_one]
theorem deckTubePointSheetZero_zero : deckTubePointSheetZero C 0 = g.normalizedTubeChart .horizontalDeck (horizontalDeckPoint C (angleExpNegDepth g) 0) := by unfold deckTubePointSheetZero; rw [angleInterpToThree_zero]
theorem deckTubePointSheetZero_one : deckTubePointSheetZero C 1 = g.normalizedTubeChart .horizontalDeck (horizontalDeckPoint C 3 0) := by unfold deckTubePointSheetZero; rw [angleInterpToThree_one]
theorem deckTubePointSheetNegOne_zero : deckTubePointSheetNegOne C 0 = g.normalizedTubeChart .horizontalDeck (horizontalDeckPoint C 3 (-1)) := by unfold deckTubePointSheetNegOne; rw [angleInterpFromThree_zero]
theorem deckTubePointSheetNegOne_one : deckTubePointSheetNegOne C 1 = g.normalizedTubeChart .horizontalDeck (horizontalDeckPoint C (-angleExpNegDepth g + 4 * π) (-1)) := by unfold deckTubePointSheetNegOne; rw [angleInterpFromThree_one]

theorem exp_add_four_pi_mul_I (x : ℝ) : exp (((x + 4 * π : ℝ) : ℂ) * I) = exp ((x : ℂ) * I) := by
  rw [show ((x + 4 * π : ℝ) : ℂ) * I = (x : ℂ) * I + 2 * π * I + 2 * π * I by push_cast; ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, mul_one]

theorem exp_neg_two_arg_mul_I_eq_conj_div {a : ℂ} (ha : a ≠ 0) : exp (((-2 * arg a : ℝ) : ℂ) * I) = conj a / a := by
  have h := conj_div_mul_exp_two_arg_eq_one ha
  have e : exp (((-2 * arg a : ℝ) : ℂ) * I) = (exp (((2 * arg a : ℝ) : ℂ) * I))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  rw [e]; exact (eq_inv_of_mul_eq_one_left h).symm

theorem eq_mul_exp_of_eq_mul_exp_neg {x K u : ℂ} (h : K = x * exp (-u)) : x = K * exp u := by
  rw [h, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

theorem bubbleFaceTubePoint_fst (s : ℝ) : (bubbleFaceTubePoint C s).1 = bubbleFaceRotatedCoord C s * (conj (expNegDepthSqAddImag g (scaledCenteredCoord g s)) / expNegDepthSqAddImag g (scaledCenteredCoord g s)) := by
  rw [← exp_neg_two_arg_mul_I_eq_conj_div (expNegDepthSqAddImag_ne_zero g _)]; exact eq_mul_exp_of_eq_mul_exp_neg rfl
theorem deckTubePointSheetZero_fst (s : ℝ) : (deckTubePointSheetZero C s).1 = deckRotatedCoordSheetZero C s * exp ((angleInterpToThree g s : ℂ) * I) := eq_mul_exp_of_eq_mul_exp_neg rfl
theorem deckTubePointSheetNegOne_fst (s : ℝ) : (deckTubePointSheetNegOne C s).1 = deckRotatedCoordSheetNegOne C s * exp ((angleInterpFromThree g s : ℂ) * I) := eq_mul_exp_of_eq_mul_exp_neg rfl

theorem conj_expNegDepthSqAddImag_div_ne_zero (t : ℝ) : conj (expNegDepthSqAddImag g t) / expNegDepthSqAddImag g t ≠ 0 := by
  rw [conj_expNegDepthSqAddImag]; exact div_ne_zero (expNegDepthSqAddImag_ne_zero g _) (expNegDepthSqAddImag_ne_zero g _)

theorem neg_bubbleFaceTubePoint_one_div_sheetZero (hK : deckRotatedCoordSheetZero C 0 ≠ 0) : -(bubbleFaceTubePoint C 1).1 / (deckTubePointSheetZero C 0).1 = bubbleFaceRotatedCoord C 1 / deckRotatedCoordSheetZero C 0 := by
  rw [bubbleFaceTubePoint_fst, deckTubePointSheetZero_fst, angleInterpToThree_zero, scaledCenteredCoord_one, ← neg_conj_div_expNegDepthSqAddImag_eq_exp]
  have := conj_expNegDepthSqAddImag_div_ne_zero (g := g) g.expNegDepth
  generalize conj (expNegDepthSqAddImag g g.expNegDepth) / expNegDepthSqAddImag g g.expNegDepth = E at this ⊢
  field_simp

theorem neg_bubbleFaceTubePoint_zero_div_sheetNegOne (hK : deckRotatedCoordSheetNegOne C 1 ≠ 0) : -(bubbleFaceTubePoint C 0).1 / (deckTubePointSheetNegOne C 1).1 = bubbleFaceRotatedCoord C 0 / deckRotatedCoordSheetNegOne C 1 := by
  rw [bubbleFaceTubePoint_fst, deckTubePointSheetNegOne_fst, angleInterpFromThree_one, scaledCenteredCoord_zero, exp_add_four_pi_mul_I, ← neg_conj_div_expNegDepthSqAddImag_neg_eq_exp_neg]
  have := conj_expNegDepthSqAddImag_div_ne_zero (g := g) (-g.expNegDepth)
  generalize conj (expNegDepthSqAddImag g (-g.expNegDepth)) / expNegDepthSqAddImag g (-g.expNegDepth) = E at this ⊢
  field_simp

variable [Fact TubeCoordMembership] [Fact BasicCutoffProperties]

theorem angle_sum_eq_two_pi (hg : g.IsAdmissible) (hP : g.CutoffProfileProperties) (hK : arg (deckRotatedCoordSheetZero C 1) = arg (deckRotatedCoordSheetNegOne C 0)) :
    (bubbleFaceAngle C 1 - bubbleFaceAngle C 0) - (π + arg (-(bubbleFaceTubePoint C 1).1 / (deckTubePointSheetZero C 0).1)) + (deckAngleSheetZero C 1 - deckAngleSheetZero C 0) - 0 +
      (deckAngleSheetNegOne C 1 - deckAngleSheetNegOne C 0) + (π + arg (-(bubbleFaceTubePoint C 0).1 / (deckTubePointSheetNegOne C 1).1)) = 2 * π := by
  have k00 := bubbleFaceRotatedCoord_re_pos C hg hP (s := 0) le_rfl zero_le_one
  have k01 := bubbleFaceRotatedCoord_re_pos C hg hP (s := 1) zero_le_one le_rfl
  have k10 := deckRotatedCoordSheetZero_re_pos C hg hP (s := 0) le_rfl zero_le_one
  have k21 := deckRotatedCoordSheetNegOne_re_pos C hg hP (s := 1) zero_le_one le_rfl
  have n10 : deckRotatedCoordSheetZero C 0 ≠ 0 := fun h => by rw [h, zero_re] at k10; exact lt_irrefl _ k10
  have n21 : deckRotatedCoordSheetNegOne C 1 ≠ 0 := fun h => by rw [h, zero_re] at k21; exact lt_irrefl _ k21
  rw [neg_bubbleFaceTubePoint_one_div_sheetZero C n10, neg_bubbleFaceTubePoint_zero_div_sheetNegOne C n21, arg_div_of_re_pos k01 k10, arg_div_of_re_pos k00 k21]
  unfold bubbleFaceAngle deckAngleSheetZero deckAngleSheetNegOne
  rw [scaledCenteredCoord_one, scaledCenteredCoord_zero, angleInterpToThree_one, angleInterpToThree_zero, angleInterpFromThree_one, angleInterpFromThree_zero, arg_expNegDepthSqAddImag_neg, hK]
  have := four_mul_arg_add_two_mul_angleExpNegDepth g
  linarith
end

end MonopoleEquations.BubbleCollarCurves
