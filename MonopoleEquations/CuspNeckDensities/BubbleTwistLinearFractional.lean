import MonopoleEquations.CuspNeckDensities.NeckRescalingAndLattice
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace BubbleTwistSmoothness
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

def inverseLinearFractional (w : ℂ) : ℂ := (1 + w) / (2 * (1 - w))

def twistRotationFactor (bt : ℝ → ℝ) (a : ℝ) (η : ℂ) : ℂ := exp ((a * bt (logNorm (twistCoordinate η)) : ℝ) * I)

theorem twistCoordinate_ne_one (η : ℂ) (h : 2 * η + 1 ≠ 0) : twistCoordinate η ≠ 1 := by
  unfold twistCoordinate; intro h1
  rw [div_eq_one_iff_eq h] at h1
  have : (-2 : ℂ) = 0 := by linear_combination h1
  norm_num at this

theorem inverseLinearFractional_twistCoordinate (η : ℂ) (h : 2 * η + 1 ≠ 0) : inverseLinearFractional (twistCoordinate η) = η := by
  have e1 : 1 + twistCoordinate η = 4 * η / (2 * η + 1) := by
    unfold twistCoordinate; rw [eq_div_iff h, add_mul, div_mul_cancel₀ _ h]; ring
  have e2 : 2 * (1 - twistCoordinate η) = 4 / (2 * η + 1) := by
    unfold twistCoordinate; rw [eq_div_iff h, mul_assoc, sub_mul, div_mul_cancel₀ _ h]; ring
  rw [inverseLinearFractional, e1, e2, div_div_div_cancel_right₀ h]
  rw [mul_div_assoc, mul_comm, div_mul_cancel₀ _ (by norm_num : (4 : ℂ) ≠ 0)]

theorem two_mul_inverseLinearFractional_add_one (w : ℂ) (hw : w ≠ 1) : 2 * inverseLinearFractional w + 1 = 2 / (1 - w) := by
  have h : 1 - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
  unfold inverseLinearFractional; field_simp; ring

theorem two_mul_inverseLinearFractional_sub_one (w : ℂ) (hw : w ≠ 1) : 2 * inverseLinearFractional w - 1 = 2 * w / (1 - w) := by
  have h : 1 - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
  unfold inverseLinearFractional; field_simp; ring

theorem two_mul_inverseLinearFractional_add_one_ne_zero (w : ℂ) (hw : w ≠ 1) : 2 * inverseLinearFractional w + 1 ≠ 0 := by
  have h : 1 - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
  rw [two_mul_inverseLinearFractional_add_one w hw]; exact div_ne_zero two_ne_zero h

theorem twistCoordinate_inverseLinearFractional (w : ℂ) (hw : w ≠ 1) : twistCoordinate (inverseLinearFractional w) = w := by
  have h : 1 - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
  unfold twistCoordinate; rw [two_mul_inverseLinearFractional_add_one w hw, two_mul_inverseLinearFractional_sub_one w hw, div_div_div_cancel_right₀ h]
  field_simp

theorem bubbleTwist_eq_inverseLinearFractional (bt : ℝ → ℝ) (a : ℝ) (η : ℂ) (h : 2 * η + 1 ≠ 0) :
    bubbleTwist bt a η = inverseLinearFractional (twistCoordinate η * twistRotationFactor bt a η) := by
  rw [bubbleTwist, if_neg h]; rfl

theorem logNorm_mul_exp_mul_I (v : ℂ) (x : ℝ) : logNorm (v * exp (x * I)) = logNorm v := by
  unfold logNorm; rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]

theorem norm_twistRotationFactor (bt : ℝ → ℝ) (a : ℝ) (η : ℂ) : ‖twistRotationFactor bt a η‖ = 1 := norm_exp_ofReal_mul_I _

theorem twistCoordinate_mul_twistRotationFactor_ne_one (t : TwistFunctions) (a : ℝ) (η : ℂ) (h : 2 * η + 1 ≠ 0) : twistCoordinate η * twistRotationFactor t.radialTwist a η ≠ 1 := by
  intro h1
  have hn : ‖twistCoordinate η‖ = 1 := by
    have := congrArg norm h1
    rwa [norm_mul, norm_twistRotationFactor, mul_one, norm_one] at this
  have hb : t.radialTwist (logNorm (twistCoordinate η)) = 0 := t.radialTwist_eq_zero _ (by rw [logNorm, hn, Real.log_one, abs_zero]; norm_num)
  rw [twistRotationFactor, hb, mul_zero, ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h1
  exact twistCoordinate_ne_one η h h1

theorem twistRotationFactor_inverseLinearFractional (bt : ℝ → ℝ) (b : ℝ) (w : ℂ) (hw : w ≠ 1) :
    twistRotationFactor bt b (inverseLinearFractional w) = exp ((b * bt (logNorm w) : ℝ) * I) := by
  unfold twistRotationFactor; rw [twistCoordinate_inverseLinearFractional w hw]

theorem bubbleTwist_neg_bubbleTwist (t : TwistFunctions) (a : ℝ) (η : ℂ) : bubbleTwist t.radialTwist (-a) (bubbleTwist t.radialTwist a η) = η := by
  by_cases h : 2 * η + 1 = 0
  · have e : bubbleTwist t.radialTwist a η = η := if_pos h
    rw [e]; exact if_pos h
  · have hw := twistCoordinate_mul_twistRotationFactor_ne_one t a η h
    rw [bubbleTwist_eq_inverseLinearFractional t.radialTwist a η h, bubbleTwist_eq_inverseLinearFractional t.radialTwist (-a) _ (two_mul_inverseLinearFractional_add_one_ne_zero _ hw)]
    have key : twistCoordinate (inverseLinearFractional (twistCoordinate η * twistRotationFactor t.radialTwist a η)) * twistRotationFactor t.radialTwist (-a) (inverseLinearFractional (twistCoordinate η * twistRotationFactor t.radialTwist a η)) = twistCoordinate η := by
      rw [twistCoordinate_inverseLinearFractional _ hw, twistRotationFactor_inverseLinearFractional _ _ _ hw, twistRotationFactor, logNorm_mul_exp_mul_I, mul_assoc, ← Complex.exp_add]
      push_cast
      rw [show ((a : ℂ) * (t.radialTwist (logNorm (twistCoordinate η)) : ℂ)) * I + (-(a : ℂ) * (t.radialTwist (logNorm (twistCoordinate η)) : ℂ)) * I = 0 by ring,
        Complex.exp_zero, mul_one]
    rw [key, inverseLinearFractional_twistCoordinate η h]

theorem bubbleTwist_zero (t : TwistFunctions) (η : ℂ) : bubbleTwist t.radialTwist 0 η = η := by
  by_cases h : 2 * η + 1 = 0
  · exact if_pos h
  · rw [bubbleTwist_eq_inverseLinearFractional t.radialTwist 0 η h, twistRotationFactor, zero_mul, ofReal_zero, zero_mul, Complex.exp_zero, mul_one, inverseLinearFractional_twistCoordinate η h]

theorem bubbleTwist_eq_self_of_abs_logNorm_le_one (t : TwistFunctions) (a : ℝ) (η : ℂ) (hl : |logNorm (twistCoordinate η)| ≤ 1) : bubbleTwist t.radialTwist a η = η := by
  by_cases h : 2 * η + 1 = 0
  · exact if_pos h
  · rw [bubbleTwist_eq_inverseLinearFractional t.radialTwist a η h, twistRotationFactor, t.radialTwist_eq_zero _ hl, mul_zero, ofReal_zero, zero_mul, Complex.exp_zero,
      mul_one, inverseLinearFractional_twistCoordinate η h]

theorem abs_log_le_one_of_le_of_le (x : ℝ) (h1 : 5 / 7 ≤ x) (h2 : x ≤ 7 / 5) : |Real.log x| ≤ 1 := by
  have hx : 0 < x := by linarith
  have l1 := Real.log_le_sub_one_of_pos hx
  have l2 := Real.log_le_sub_one_of_pos (inv_pos.2 hx)
  rw [Real.log_inv] at l2
  have : x⁻¹ ≤ 7 / 5 := by rw [inv_eq_one_div, div_le_iff₀ hx]; linarith
  rw [abs_le]; constructor <;> linarith

theorem abs_logNorm_twistCoordinate_le_one (η : ℂ) (h : 3 ≤ ‖η‖) : |logNorm (twistCoordinate η)| ≤ 1 := by
  have n2 : ‖(2 : ℂ) * η‖ = 2 * ‖η‖ := by rw [norm_mul]; norm_num
  have a1 : ‖2 * η - 1‖ ≤ 2 * ‖η‖ + 1 := by
    have := norm_sub_le (2 * η) (1 : ℂ); rw [n2, norm_one] at this; exact this
  have a2 : 2 * ‖η‖ - 1 ≤ ‖2 * η - 1‖ := by
    have := norm_sub_norm_le (2 * η) (1 : ℂ); rw [n2, norm_one] at this; linarith
  have a3 : ‖2 * η + 1‖ ≤ 2 * ‖η‖ + 1 := by
    have := norm_add_le (2 * η) (1 : ℂ); rw [n2, norm_one] at this; exact this
  have a4 : 2 * ‖η‖ - 1 ≤ ‖2 * η + 1‖ := by
    have := norm_sub_norm_le (2 * η) (-1 : ℂ); rw [n2, norm_neg, norm_one, sub_neg_eq_add] at this; linarith
  have hq : 0 < ‖2 * η + 1‖ := by linarith
  unfold logNorm twistCoordinate; rw [norm_div]
  apply abs_log_le_one_of_le_of_le
  · rw [le_div_iff₀ hq]; linarith
  · rw [div_le_iff₀ hq]; linarith

theorem bubbleTwist_eq_self_of_three_le_norm (t : TwistFunctions) (a : ℝ) (η : ℂ) (h : 3 ≤ ‖η‖) : bubbleTwist t.radialTwist a η = η := bubbleTwist_eq_self_of_abs_logNorm_le_one t a η (abs_logNorm_twistCoordinate_le_one η h)

theorem norm_bubbleTwist_lt_three (t : TwistFunctions) (a : ℝ) (η : ℂ) (h : ‖η‖ < 3) : ‖bubbleTwist t.radialTwist a η‖ < 3 := by
  by_contra hc; push Not at hc
  have e1 := bubbleTwist_neg_bubbleTwist t a η
  rw [bubbleTwist_eq_self_of_three_le_norm t (-a) _ hc] at e1
  rw [e1] at hc; linarith

theorem two_mul_bubbleTwist_add_one_eq_zero_iff (t : TwistFunctions) (a : ℝ) (η : ℂ) : 2 * bubbleTwist t.radialTwist a η + 1 = 0 ↔ 2 * η + 1 = 0 := by
  by_cases h : 2 * η + 1 = 0
  · have e : bubbleTwist t.radialTwist a η = η := if_pos h
    rw [e]
  · rw [bubbleTwist_eq_inverseLinearFractional t.radialTwist a η h]
    exact ⟨fun h' => absurd h' (two_mul_inverseLinearFractional_add_one_ne_zero _ (twistCoordinate_mul_twistRotationFactor_ne_one t a η h)), fun h' => absurd h' h⟩

theorem two_mul_bubbleTwist_sub_one_eq_zero_iff (t : TwistFunctions) (a : ℝ) (η : ℂ) : 2 * bubbleTwist t.radialTwist a η - 1 = 0 ↔ 2 * η - 1 = 0 := by
  by_cases h : 2 * η + 1 = 0
  · have e : bubbleTwist t.radialTwist a η = η := if_pos h
    rw [e]
  · have hw := twistCoordinate_mul_twistRotationFactor_ne_one t a η h
    have h1 : 1 - twistCoordinate η * twistRotationFactor t.radialTwist a η ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
    have hex : twistRotationFactor t.radialTwist a η ≠ 0 := Complex.exp_ne_zero _
    rw [bubbleTwist_eq_inverseLinearFractional t.radialTwist a η h, two_mul_inverseLinearFractional_sub_one _ hw, div_eq_zero_iff, or_iff_left h1, mul_eq_zero,
      or_iff_right two_ne_zero, mul_eq_zero, or_iff_left hex, twistCoordinate, div_eq_zero_iff,
      or_iff_left h]

theorem twistCoordinate_bubbleTwist (t : TwistFunctions) (a : ℝ) (η : ℂ) :
    twistCoordinate (bubbleTwist t.radialTwist a η) = twistCoordinate η * exp ((a * t.radialTwist (logNorm (twistCoordinate η)) : ℝ) * I) := by
  by_cases h : 2 * η + 1 = 0
  · have e : bubbleTwist t.radialTwist a η = η := if_pos h
    have e2 : twistCoordinate η = 0 := by rw [twistCoordinate, h, div_zero]
    rw [e, e2, zero_mul]
  · rw [bubbleTwist_eq_inverseLinearFractional t.radialTwist a η h, twistCoordinate_inverseLinearFractional _ (twistCoordinate_mul_twistRotationFactor_ne_one t a η h)]; rfl

end BubbleTwistSmoothness
end MonopoleEquations
