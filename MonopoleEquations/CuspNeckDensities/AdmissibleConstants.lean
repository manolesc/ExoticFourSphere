import MonopoleEquations.CuspNeckDensities.ModulusChangeSpecification
import MonopoleEquations.ControlledCharts.SmoothStepAndEndCoordinate
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.PotentialSmoothness
noncomputable section
namespace MonopoleEquations.PeriodicInitialDensity

lemma localCoordAtOne_eq : localCoordAtOne = fun w : ℂ => (2 * w + -2) / (1 * w + 1) := by
  funext w; simp only [localCoordAtOne]; ring

lemma hasDerivAt_localCoordAtOne {w : ℂ} (h : w + 1 ≠ 0) : HasDerivAt localCoordAtOne (4 / (w + 1) ^ 2) w := by
  rw [localCoordAtOne_eq]
  have := hasDerivAt_linearFractional 2 (-2) 1 1 (w := w) (by simpa using h)
  convert this using 1; simp; ring

lemma twistCoordinate_eq : twistCoordinate = fun η : ℂ => (2 * η + -1) / (2 * η + 1) := by
  funext η; simp only [twistCoordinate]; ring

lemma hasDerivAt_twistCoordinate {η : ℂ} (h : 2 * η + 1 ≠ 0) : HasDerivAt twistCoordinate (4 / (2 * η + 1) ^ 2) η := by
  rw [twistCoordinate_eq]
  have := hasDerivAt_linearFractional 2 (-1) 2 1 (w := η) h
  convert this using 1; ring

lemma localCoordAtOne_twistCoordinate {η : ℂ} (h0 : η ≠ 0) (h1 : 2 * η + 1 ≠ 0) : localCoordAtOne (twistCoordinate η) = -1 / η := by
  simp only [localCoordAtOne, twistCoordinate]
  have h2 : (2 * η - 1) / (2 * η + 1) + 1 = 4 * η / (2 * η + 1) := by field_simp; ring
  have h3 : (2 * η - 1) / (2 * η + 1) - 1 = -2 / (2 * η + 1) := by field_simp; ring
  rw [h2, h3]; field_simp; ring

lemma twistCoordinate_ne_one {η : ℂ} (h1 : 2 * η + 1 ≠ 0) : twistCoordinate η ≠ 1 := by
  simp only [twistCoordinate]; rw [Ne, div_eq_one_iff_eq h1]; intro h; have := congrArg (· - 2 * η) h; simp at this; norm_num at this

lemma twistCoordinate_ne_zero {η : ℂ} (h1 : 2 * η + 1 ≠ 0) (h2 : 2 * η - 1 ≠ 0) : twistCoordinate η ≠ 0 := by
  simp only [twistCoordinate]; exact div_ne_zero h2 h1

lemma logNorm_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a * b) = logNorm a + logNorm b := by
  simp only [logNorm, norm_mul]; exact Real.log_mul (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb)

lemma logNorm_div {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a / b) = logNorm a - logNorm b := by
  simp only [logNorm, norm_div]; exact Real.log_div (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb)

lemma logNorm_inv (a : ℂ) : logNorm a⁻¹ = -logNorm a := by simp [logNorm, Real.log_inv]

lemma logNorm_neg (a : ℂ) : logNorm (-a) = logNorm a := by simp [logNorm]

lemma logNorm_conj (a : ℂ) : logNorm (conj a) = logNorm a := by simp [logNorm]

lemma logNorm_exp (a : ℂ) : logNorm (exp a) = a.re := by simp [logNorm, Complex.norm_exp]

lemma logNorm_ofReal {x : ℝ} (hx : 0 < x) : logNorm (x : ℂ) = Real.log x := by
  simp [logNorm, Complex.norm_of_nonneg hx.le]

lemma localCoordAtOne_conj (w : ℂ) : localCoordAtOne (conj w) = conj (localCoordAtOne w) := by
  simp [localCoordAtOne, map_div₀, map_mul, map_sub, map_add, map_one, map_ofNat]

structure AdmissibleConstants (c : ConstantChoice) : Prop where
  twenty_le_initialDepth : 20 ≤ c.initialDepth
  one_le_lengthOffset : 1 ≤ c.lengthOffset
  initialDepth_add_two_le_terminalDepth : c.initialDepth + 2 ≤ c.terminalDepth

lemma admissibleConstants_of_isAdmissible (P : LengthIndependentData) (hP : P.IsAdmissible) : AdmissibleConstants P.constants := ⟨hP.twenty_le_initialDepth, hP.one_le_lengthOffset, hP.initialDepth_add_two_le_terminalDepth⟩

lemma smoothStep_eq_one_of_one_le {x : ℝ} (h : 1 ≤ x) : smoothStep x = 1 := Real.smoothTransition.one_of_one_le h

lemma selfInteractionTerm_zero {A t : ℝ} (hA : A ≠ 0) : selfInteractionTerm A t 0 = 0 := by simp [selfInteractionTerm, div_self hA]

lemma farInteractionTerm_zero {A t : ℝ} : farInteractionTerm A t 0 = 0 := by simp [farInteractionTerm]

lemma smoothRamp_eq_self_of_add_one_le {a s : ℝ} (h : a + 1 ≤ s) : smoothRamp a s = s := by simp [smoothRamp, smoothStep_eq_one_of_one_le (by linarith : 1 ≤ s - a)]

lemma endDepth_of_not_isVertical {D : TubeFace} (hD : isVertical D = false) (j : Fin 3) (w : ℂ) :
    endDepth D j w = ![-2 * logNorm w, 2 * logNorm w, -logNorm (localCoordAtOne w)] j := by simp [endDepth, hD]

lemma endCoordinate_of_not_isVertical {D : TubeFace} (hD : isVertical D = false) (j : Fin 3) :
    endCoordinate D j = fun w => ![w, w⁻¹, localCoordAtOne w] j := by funext w; simp [endCoordinate, hD]

lemma neighbourDepth_zero_of_not_isVertical {c : ConstantChoice} {D : TubeFace} (hD : isVertical D = false) (w : ℂ) : c.neighbourDepth D 0 w = smoothRamp c.initialDepth (-2 * logNorm w) := by
  simp [ConstantChoice.neighbourDepth, endDepth_of_not_isVertical hD]
lemma neighbourDepth_one_of_not_isVertical {c : ConstantChoice} {D : TubeFace} (hD : isVertical D = false) (w : ℂ) : c.neighbourDepth D 1 w = smoothRamp c.initialDepth (2 * logNorm w) := by
  simp [ConstantChoice.neighbourDepth, endDepth_of_not_isVertical hD]
lemma neighbourDepth_two_of_not_isVertical {c : ConstantChoice} {D : TubeFace} (hD : isVertical D = false) (w : ℂ) : c.neighbourDepth D 2 w = smoothRamp c.initialDepth (-logNorm (localCoordAtOne w)) := by
  simp [ConstantChoice.neighbourDepth, endDepth_of_not_isVertical hD]

lemma pantsLogDensity_sub_pantsEndLogDensity (D : TubeFace) (j : Fin 3) (w : ℂ) : pantsLogDensity w - pantsEndLogDensity D j w = 2 * logNorm (deriv (endCoordinate D j) w / endCoordinate D j w) := by
  simp [pantsEndLogDensity]

lemma pantsLogDensity_sub_pantsEndLogDensity_zero {D : TubeFace} (hD : isVertical D = false) {w : ℂ} (hw : w ≠ 0) : pantsLogDensity w - pantsEndLogDensity D 0 w = -2 * logNorm w := by
  rw [pantsLogDensity_sub_pantsEndLogDensity, endCoordinate_of_not_isVertical hD]
  simp only [Matrix.cons_val_zero]
  rw [deriv_id'', one_div, logNorm_inv]; ring

lemma pantsLogDensity_sub_pantsEndLogDensity_one {D : TubeFace} (hD : isVertical D = false) {w : ℂ} (hw : w ≠ 0) : pantsLogDensity w - pantsEndLogDensity D 1 w = -2 * logNorm w := by
  rw [pantsLogDensity_sub_pantsEndLogDensity, endCoordinate_of_not_isVertical hD]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [deriv_inv, show -(w ^ 2)⁻¹ / w⁻¹ = -w⁻¹ by field_simp, logNorm_neg, logNorm_inv]; ring

lemma pantsLogDensity_sub_pantsEndLogDensity_two {D : TubeFace} (hD : isVertical D = false) {w : ℂ} (hw : w + 1 ≠ 0) :
    pantsLogDensity w - pantsEndLogDensity D 2 w = 2 * logNorm (4 / (w + 1) ^ 2 / localCoordAtOne w) := by
  rw [pantsLogDensity_sub_pantsEndLogDensity, endCoordinate_of_not_isVertical hD]
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [(hasDerivAt_localCoordAtOne hw).deriv]

lemma basePotential_eq_of_single_active_end (c : ConstantChoice) (hs3 : 0 < c.terminalDepth) (hA : c.lengthOffset ≠ 0) (t : ℝ) (D : TubeFace) (w : ℂ) (j : Fin 3)
    (hact : c.terminalDepth + 1 ≤ c.neighbourDepth D j w) (hoth : ∀ j', j' ≠ j → c.neighbourDepth D j' w = 0) :
    c.basePotential t D w = pantsLogDensity w - pantsEndLogDensity D j w + selfInteractionTerm c.lengthOffset t (c.neighbourDepth D j w) + (if cornerInTriangle D j then 0 else farInteractionTerm c.lengthOffset t (c.neighbourDepth D j w)) := by
  have h1 : smoothStep (c.neighbourDepth D j w - c.terminalDepth) = 1 := smoothStep_eq_one_of_one_le (by linarith)
  have h0 : smoothStep (0 - c.terminalDepth) = 0 := smoothStep_of_nonpos (by linarith)
  simp only [ConstantChoice.basePotential, Fin.sum_univ_three]
  fin_cases j
  · simp only [Fin.zero_eta] at h1 ⊢
    rw [hoth 1 (by decide), hoth 2 (by decide), h1, h0, selfInteractionTerm_zero hA, farInteractionTerm_zero]; simp; ring
  · simp only [Fin.mk_one] at h1 ⊢
    rw [hoth 0 (by decide), hoth 2 (by decide), h1, h0, selfInteractionTerm_zero hA, farInteractionTerm_zero]; simp; ring
  · simp only [Fin.reduceFinMk] at h1 ⊢
    rw [hoth 0 (by decide), hoth 1 (by decide), h1, h0, selfInteractionTerm_zero hA, farInteractionTerm_zero]; simp; ring

lemma one_le_norm_localCoordAtOne_of_far {w : ℂ} (h : 3 ≤ ‖w‖ ∨ ‖w‖ ≤ 1 / 3) : 1 ≤ ‖localCoordAtOne w‖ := by
  have hw1 : w + 1 ≠ 0 := by
    intro h'; have : w = -1 := by linear_combination h'
    rw [this] at h; norm_num at h
  have hn : 0 < ‖w + 1‖ := norm_pos_iff.2 hw1
  have e1 : ‖w + 1‖ ≤ ‖w‖ + 1 := by simpa using norm_add_le w 1
  have e2 : |‖w‖ - 1| ≤ ‖w - 1‖ := by simpa using abs_norm_sub_norm_le w 1
  rw [localCoordAtOne, norm_div, norm_mul, le_div_iff₀ hn]
  simp only [Complex.norm_ofNat]
  rcases h with h | h
  · have := le_abs_self (‖w‖ - 1); linarith
  · have := neg_abs_le (‖w‖ - 1); linarith

lemma three_le_norm_or_norm_le_third_of_two_le_abs_logNorm {w : ℂ} (hw : w ≠ 0) (h : 2 ≤ |logNorm w|) : 3 ≤ ‖w‖ ∨ ‖w‖ ≤ 1 / 3 := by
  have hp : 0 < ‖w‖ := norm_pos_iff.2 hw
  have e2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  rcases le_abs'.1 h with h | h
  · right
    have : ‖w‖ ≤ Real.exp (-2) := by
      rw [← Real.exp_log hp]; exact Real.exp_le_exp.2 (by simp only [logNorm] at h; linarith)
    have : Real.exp (-2) ≤ 1 / 3 := by
      rw [Real.exp_neg]; rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    linarith
  · left
    have : Real.exp 2 ≤ ‖w‖ := by
      rw [← Real.exp_log hp]; exact Real.exp_le_exp.2 (by simp only [logNorm] at h; linarith)
    linarith

lemma neighbourDepth_two_eq_zero_of_two_le_abs_logNorm {c : ConstantChoice} (hc : AdmissibleConstants c) {D : TubeFace} (hD : isVertical D = false) {w : ℂ} (hw : w ≠ 0) (h : 2 ≤ |logNorm w|) :
    c.neighbourDepth D 2 w = 0 := by
  rw [neighbourDepth_two_of_not_isVertical hD]; apply smoothRamp_of_le
  have := one_le_norm_localCoordAtOne_of_far (three_le_norm_or_norm_le_third_of_two_le_abs_logNorm hw h)
  have : 0 ≤ logNorm (localCoordAtOne w) := Real.log_nonneg this
  linarith [hc.twenty_le_initialDepth]

lemma selfInteractionTerm_add_farInteractionTerm_reflect (hP : ProfileFunctionProperties) {A l x : ℝ} (hA : 0 < A) (hl : 0 < l) (hx0 : 0 ≤ x) (hx1 : x ≤ 2 * l) :
    selfInteractionTerm A (2 * l + 2 * A)⁻¹ (2 * l - x) + farInteractionTerm A (2 * l + 2 * A)⁻¹ (2 * l - x) =
      selfInteractionTerm A (2 * l + 2 * A)⁻¹ x + farInteractionTerm A (2 * l + 2 * A)⁻¹ x := by
  set t := (2 * l + 2 * A)⁻¹ with ht
  have hM : 0 < 2 * l + 2 * A := by linarith
  have htp : 0 < t := inv_pos.2 hM
  have key : t * (2 * l + 2 * A) = 1 := inv_mul_cancel₀ hM.ne'
  have a1 : t * A < 1 := by nlinarith
  have a2 : t * (A + x) < 1 := by nlinarith
  have a3 : t * (A + (2 * l - x)) < 1 := by nlinarith
  rw [hP.ownTerm_eq_sub_profile A t _ hA htp a1 (by linarith) a3, hP.ownTerm_eq_sub_profile A t _ hA htp a1 (by linarith) a2]
  simp only [farInteractionTerm]
  have b1 : 1 - t * (A + (2 * l - x)) = t * (A + x) := by linear_combination -key
  have b2 : 1 - t * (A + x) = t * (A + (2 * l - x)) := by linear_combination -key
  rw [b1, b2]; ring

end MonopoleEquations.PeriodicInitialDensity
