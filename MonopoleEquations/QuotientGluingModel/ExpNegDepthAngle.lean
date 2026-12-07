import MonopoleEquations.QuotientGluingModel.ArgOfRightHalfPlane
open scoped ComplexConjugate Real
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleCollarCurves
open MonopoleEquations.BubbleGluing

section
variable (g : GluingData)

def expNegDepthSqAddImag (t : ℝ) : ℂ := (g.expNegDepth : ℂ) ^ 2 + 2 * t * I
def angleExpNegDepth : ℝ := 2 * Real.arctan (g.expNegDepth / 2)
def cosAngleExpNegDepth : ℝ := (4 - g.expNegDepth ^ 2) / (4 + g.expNegDepth ^ 2)

theorem expNegDepth_pos : 0 < g.expNegDepth := Real.exp_pos _

theorem re_expNegDepthSqAddImag (t : ℝ) : (expNegDepthSqAddImag g t).re = g.expNegDepth ^ 2 := by
  simp [expNegDepthSqAddImag, sq]

theorem re_expNegDepthSqAddImag_pos (t : ℝ) : 0 < (expNegDepthSqAddImag g t).re := by rw [re_expNegDepthSqAddImag]; exact pow_pos (expNegDepth_pos g) 2

theorem expNegDepthSqAddImag_ne_zero (t : ℝ) : expNegDepthSqAddImag g t ≠ 0 := fun h => by
  have := re_expNegDepthSqAddImag_pos g t; rw [h, zero_re] at this; exact lt_irrefl _ this

theorem conj_expNegDepthSqAddImag (t : ℝ) : conj (expNegDepthSqAddImag g t) = expNegDepthSqAddImag g (-t) := by
  apply Complex.ext <;> simp [expNegDepthSqAddImag, sq]

theorem horizontalNegBaseCoord_ofReal_mul_I (t : ℝ) : g.horizontalNegBaseCoord (t * I) = -expNegDepthSqAddImag g t / conj (expNegDepthSqAddImag g t) := by
  rw [conj_expNegDepthSqAddImag]; unfold GluingData.horizontalNegBaseCoord expNegDepthSqAddImag
  rw [map_mul, conj_ofReal, conj_I]
  congr 1 <;> push_cast <;> ring

theorem neg_inv_horizontalNegBaseCoord_ofReal_mul_I (t : ℝ) : -(g.horizontalNegBaseCoord (t * I))⁻¹ = conj (expNegDepthSqAddImag g t) / expNegDepthSqAddImag g t := by
  rw [horizontalNegBaseCoord_ofReal_mul_I, inv_div]; ring

theorem norm_horizontalNegBaseCoord_ofReal_mul_I (t : ℝ) : ‖g.horizontalNegBaseCoord (t * I)‖ = 1 := by
  rw [horizontalNegBaseCoord_ofReal_mul_I, norm_div, norm_neg, Complex.norm_conj, div_self (norm_ne_zero_iff.2 (expNegDepthSqAddImag_ne_zero g t))]

theorem horizontalNegBaseCoord_ofReal_mul_I_ne_zero (t : ℝ) : g.horizontalNegBaseCoord (t * I) ≠ 0 := fun h => by
  have := norm_horizontalNegBaseCoord_ofReal_mul_I g t; rw [h, norm_zero] at this; exact zero_ne_one this

theorem horizontalNegBaseCoord_ofReal_mul_I_ne_one (t : ℝ) : g.horizontalNegBaseCoord (t * I) ≠ 1 := fun h => by
  rw [horizontalNegBaseCoord_ofReal_mul_I, div_eq_one_iff_eq] at h
  · have := congrArg Complex.re h
    rw [neg_re, conj_re, re_expNegDepthSqAddImag] at this
    have := pow_pos (expNegDepth_pos g) 2; linarith
  · rw [conj_expNegDepthSqAddImag]; exact expNegDepthSqAddImag_ne_zero g _

theorem horizontalNegBaseCoord_zero : g.horizontalNegBaseCoord 0 = -1 := by
  have := horizontalNegBaseCoord_ofReal_mul_I g 0
  simp only [ofReal_zero, zero_mul] at this
  rw [this, conj_expNegDepthSqAddImag, neg_zero, neg_div, div_self (expNegDepthSqAddImag_ne_zero g 0)]

theorem localCoordAtOne_neg_div {a b : ℂ} (hb : b ≠ 0) (hab : b - a ≠ 0) : localCoordAtOne (-a / b) = 2 * (-a - b) / (b - a) := by
  unfold localCoordAtOne
  rw [div_add_one hb, div_sub_one hb]
  have : -a + b = b - a := by ring
  rw [this]
  field_simp

theorem localCoordAtOne_horizontalNegBaseCoord {t : ℝ} (ht : t ≠ 0) : localCoordAtOne (g.horizontalNegBaseCoord (t * I)) = (g.expNegDepth : ℂ) ^ 2 / (t * I) := by
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht
  have hd : expNegDepthSqAddImag g (-t) - expNegDepthSqAddImag g t = -4 * t * I := by unfold expNegDepthSqAddImag; push_cast; ring
  have hd' : expNegDepthSqAddImag g (-t) - expNegDepthSqAddImag g t ≠ 0 := by rw [hd]; simp [ht', I_ne_zero]
  rw [horizontalNegBaseCoord_ofReal_mul_I, conj_expNegDepthSqAddImag, localCoordAtOne_neg_div (expNegDepthSqAddImag_ne_zero g _) hd', hd, div_eq_div_iff (by simp [ht', I_ne_zero]) (by simp [ht', I_ne_zero])]
  unfold expNegDepthSqAddImag; push_cast; ring

theorem norm_localCoordAtOne_horizontalNegBaseCoord {t : ℝ} (ht : t ≠ 0) : ‖localCoordAtOne (g.horizontalNegBaseCoord (t * I))‖ = g.expNegDepth ^ 2 / |t| := by
  rw [localCoordAtOne_horizontalNegBaseCoord g ht, norm_div, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg (expNegDepth_pos g).le]

theorem localCoordAtOne_horizontalNegBaseCoord_zero : localCoordAtOne (g.horizontalNegBaseCoord ((0 : ℝ) * I)) = 0 := by
  rw [ofReal_zero, zero_mul, horizontalNegBaseCoord_zero]; unfold localCoordAtOne; norm_num

theorem exp_angleExpNegDepth_mul_I : exp (((angleExpNegDepth g) : ℂ) * I) = (2 + g.expNegDepth * I) / (2 - g.expNegDepth * I) := exp_two_arctan_half_mul_I g.expNegDepth

theorem exp_neg_angleExpNegDepth_mul_I : exp (((-(angleExpNegDepth g) : ℝ) : ℂ) * I) = (2 + ((-g.expNegDepth : ℝ) : ℂ) * I) / (2 - ((-g.expNegDepth : ℝ) : ℂ) * I) := by
  rw [← exp_two_arctan_half_mul_I (-g.expNegDepth)]; congr 3; unfold angleExpNegDepth; rw [neg_div, Real.arctan_neg]; ring

theorem localCoordAtOne_exp_angleExpNegDepth_mul_I : localCoordAtOne (exp (((angleExpNegDepth g) : ℂ) * I)) = g.expNegDepth * I := by rw [exp_angleExpNegDepth_mul_I, localCoordAtOne_two_add_div_two_sub]

theorem localCoordAtOne_exp_neg_angleExpNegDepth_mul_I : localCoordAtOne (exp (((-(angleExpNegDepth g) : ℝ) : ℂ) * I)) = ((-g.expNegDepth : ℝ) : ℂ) * I := by
  rw [exp_neg_angleExpNegDepth_mul_I, localCoordAtOne_two_add_div_two_sub]

theorem angleExpNegDepth_pos : 0 < (angleExpNegDepth g) := by
  unfold angleExpNegDepth; have := Real.arctan_pos.2 (half_pos (expNegDepth_pos g)); linarith

theorem angleExpNegDepth_lt_of_expNegDepth_lt_one (hq : g.expNegDepth < 1) : (angleExpNegDepth g) < 1.6 := by
  unfold angleExpNegDepth
  have h1 : Real.arctan (g.expNegDepth / 2) < Real.arctan 1 := Real.arctan_strictMono (by linarith)
  rw [Real.arctan_one] at h1
  have := Real.pi_lt_d2; linarith

theorem neg_conj_div_expNegDepthSqAddImag_eq_exp : -(conj (expNegDepthSqAddImag g g.expNegDepth) / expNegDepthSqAddImag g g.expNegDepth) = exp (((angleExpNegDepth g) : ℂ) * I) := by
  rw [exp_angleExpNegDepth_mul_I, conj_expNegDepthSqAddImag]
  have h1 := expNegDepthSqAddImag_ne_zero g g.expNegDepth
  have h2 := two_sub_ofReal_mul_I_ne_zero g.expNegDepth
  have hq : (g.expNegDepth : ℂ) ≠ 0 := ofReal_ne_zero.2 (expNegDepth_pos g).ne'
  rw [← neg_div, div_eq_div_iff h1 h2]
  unfold expNegDepthSqAddImag; push_cast; ring_nf; rw [I_sq]; ring

theorem neg_conj_div_expNegDepthSqAddImag_neg_eq_exp_neg : -(conj (expNegDepthSqAddImag g (-g.expNegDepth)) / expNegDepthSqAddImag g (-g.expNegDepth)) = exp (((-(angleExpNegDepth g) : ℝ) : ℂ) * I) := by
  rw [exp_neg_angleExpNegDepth_mul_I, conj_expNegDepthSqAddImag]
  have h1 := expNegDepthSqAddImag_ne_zero g (-g.expNegDepth)
  have h2 := two_sub_ofReal_mul_I_ne_zero (-g.expNegDepth)
  rw [← neg_div, div_eq_div_iff h1 h2]
  unfold expNegDepthSqAddImag; push_cast; ring_nf; rw [I_sq]; ring

theorem arg_expNegDepthSqAddImag_expNegDepth : arg (expNegDepthSqAddImag g g.expNegDepth) = π / 2 - Real.arctan (g.expNegDepth / 2) := by
  have hs : (0 : ℝ) < √(1 + (g.expNegDepth / 2) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hq := expNegDepth_pos g
  have e : expNegDepthSqAddImag g g.expNegDepth = ((2 * g.expNegDepth * √(1 + (g.expNegDepth / 2) ^ 2) : ℝ) : ℂ) *
      exp (((π / 2 - Real.arctan (g.expNegDepth / 2) : ℝ) : ℂ) * I) := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
      Real.cos_arctan, Real.sin_arctan]
    have hs' : ((√(1 + (g.expNegDepth / 2) ^ 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
    generalize √(1 + (g.expNegDepth / 2) ^ 2) = s at hs hs' ⊢
    unfold expNegDepthSqAddImag; push_cast; field_simp
  rw [e, arg_ofReal_mul_exp_mul_I (by positivity)]
  · have := Real.arctan_lt_pi_div_two (g.expNegDepth / 2); linarith [Real.pi_pos]
  · have := Real.neg_pi_div_two_lt_arctan (g.expNegDepth / 2); linarith

theorem four_mul_arg_add_two_mul_angleExpNegDepth : 4 * arg (expNegDepthSqAddImag g g.expNegDepth) + 2 * angleExpNegDepth g = 2 * π := by
  rw [arg_expNegDepthSqAddImag_expNegDepth]; unfold angleExpNegDepth; ring

theorem arg_expNegDepthSqAddImag_neg : arg (expNegDepthSqAddImag g (-g.expNegDepth)) = -arg (expNegDepthSqAddImag g g.expNegDepth) := by
  rw [← conj_expNegDepthSqAddImag, arg_conj_of_re_pos (re_expNegDepthSqAddImag_pos g _)]

theorem cos_angleExpNegDepth : Real.cos (angleExpNegDepth g) = cosAngleExpNegDepth g := by
  rw [← Complex.exp_ofReal_mul_I_re, exp_angleExpNegDepth_mul_I]
  unfold cosAngleExpNegDepth
  have h4 : (0 : ℝ) < 4 + g.expNegDepth ^ 2 := by positivity
  simp only [Complex.div_re, Complex.normSq_apply]
  simp
  field_simp
  ring

theorem expNegDepth_le_norm_localCoordAtOne (hq1 : g.expNegDepth ≤ 1) (w : ℂ) (hw1 : w + 1 ≠ 0) (h : w.re ≤ ‖w‖ * cosAngleExpNegDepth g ∨ 3 ≤ ‖w‖) :
    g.expNegDepth ≤ ‖localCoordAtOne w‖ := by
  have hp : 0 < ‖w + 1‖ := norm_pos_iff.2 hw1
  have hk0 := expNegDepth_pos g
  unfold localCoordAtOne; rw [norm_div, norm_mul, le_div_iff₀ hp]
  have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2n]
  have hA : 0 ≤ g.expNegDepth * ‖w + 1‖ := by positivity
  have hB : 0 ≤ 2 * ‖w - 1‖ := by positivity
  rcases h with h | h
  · have h4 : 0 < 4 + g.expNegDepth ^ 2 := by positivity
    have hCe : cosAngleExpNegDepth g * (4 + g.expNegDepth ^ 2) = 4 - g.expNegDepth ^ 2 := by unfold cosAngleExpNegDepth; field_simp
    have h' : w.re * (4 + g.expNegDepth ^ 2) ≤ ‖w‖ * (4 - g.expNegDepth ^ 2) := by
      have := mul_le_mul_of_nonneg_right h h4.le
      rwa [mul_assoc, hCe] at this
    have e1 : ‖w + 1‖ ^ 2 = ‖w‖ ^ 2 + 2 * w.re + 1 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, one_re, one_im]; ring
    have e2 : ‖w - 1‖ ^ 2 = ‖w‖ ^ 2 - 2 * w.re + 1 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, one_re, one_im]; ring
    have hn := norm_nonneg w
    have hsq : (g.expNegDepth * ‖w + 1‖) ^ 2 ≤ (2 * ‖w - 1‖) ^ 2 := by
      rw [mul_pow, mul_pow, e1, e2]
      have h4' : 0 ≤ 4 - g.expNegDepth ^ 2 := by nlinarith
      nlinarith [mul_nonneg h4' (sq_nonneg (‖w‖ - 1))]
    nlinarith
  · have h1 : ‖w‖ - 1 ≤ ‖w - 1‖ := by
      have := norm_sub_norm_le w 1; rwa [norm_one] at this
    have h2 : ‖w + 1‖ ≤ ‖w‖ + 1 := by
      have := norm_add_le w 1; rwa [norm_one] at this
    nlinarith

theorem cos_le_cosAngleExpNegDepth (hq : g.expNegDepth < 1) {θ : ℝ} (h1 : angleExpNegDepth g ≤ θ) (h2 : θ ≤ 2 * π - angleExpNegDepth g) :
    Real.cos θ ≤ cosAngleExpNegDepth g := by
  rw [← cos_angleExpNegDepth]
  have := angleExpNegDepth_pos g; have := angleExpNegDepth_lt_of_expNegDepth_lt_one g hq; have := Real.pi_gt_d2
  rcases le_total θ π with h | h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (angleExpNegDepth_pos g).le h h1
  · rw [← Real.cos_two_pi_sub θ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (angleExpNegDepth_pos g).le (by linarith) (by linarith)

end
end MonopoleEquations.BubbleCollarCurves
