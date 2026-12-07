import MonopoleEquations.QuotientGluingModel.AreaCoordTwistValues
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.RealBasePointBounds
open MonopoleEquations.BubbleGluing

variable {g : GluingData}

def unitCirclePoint (θ : ℝ) : ℂ := exp (((0 : ℝ) : ℂ) + (θ : ℂ) * I)
def circlePointHalfDepth (g : GluingData) (θ : ℝ) : ℂ := exp (((g.depth / 2 : ℝ) : ℂ) + ((θ - 2 * π : ℝ) : ℂ) * I)
def circlePointNegHalfDepth (g : GluingData) (θ : ℝ) : ℂ := exp (((-(g.depth / 2) : ℝ) : ℂ) + (θ : ℂ) * I)

lemma norm_exp_ofReal_add_mul_I (a b : ℝ) : ‖exp ((a : ℂ) + (b : ℂ) * I)‖ = Real.exp a := by
  rw [Complex.norm_exp]; simp

lemma unitCirclePoint_eq_exp (θ : ℝ) : unitCirclePoint θ = exp ((θ : ℂ) * I) := by simp [unitCirclePoint]

lemma unitCirclePoint_re (θ : ℝ) : (unitCirclePoint θ).re = Real.cos θ := by rw [unitCirclePoint_eq_exp, Complex.exp_ofReal_mul_I_re]
lemma unitCirclePoint_im (θ : ℝ) : (unitCirclePoint θ).im = Real.sin θ := by rw [unitCirclePoint_eq_exp, Complex.exp_ofReal_mul_I_im]

lemma norm_unitCirclePoint (θ : ℝ) : ‖unitCirclePoint θ‖ = 1 := by rw [unitCirclePoint, norm_exp_ofReal_add_mul_I, Real.exp_zero]

lemma one_le_norm_unitCirclePoint_sub_one (θ : ℝ) (h1 : 2 ≤ θ) (h2 : θ ≤ 14 / 5) : 1 ≤ ‖unitCirclePoint θ - 1‖ := by
  have := Complex.abs_re_le_norm (unitCirclePoint θ - 1)
  rw [sub_re, one_re, unitCirclePoint_re] at this
  have hc := cos_lt_zero_of_two_le_of_le θ h1 h2
  rw [abs_of_neg (by linarith)] at this
  linarith

lemma unitCirclePoint_ne_one (θ : ℝ) (h1 : 2 ≤ θ) (h2 : θ ≤ 14 / 5) : unitCirclePoint θ ≠ 1 := by
  intro h; have := one_le_norm_unitCirclePoint_sub_one θ h1 h2; rw [h, sub_self, norm_zero] at this; norm_num at this

lemma one_le_norm_localCoordAtOne_unitCirclePoint (θ : ℝ) (h1 : 2 ≤ θ) (h2 : θ ≤ 14 / 5) : 1 ≤ ‖localCoordAtOne (unitCirclePoint θ)‖ := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith [Real.pi_gt_three])
  have hne : unitCirclePoint θ + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    rw [add_im, unitCirclePoint_im, one_im, zero_im] at this; linarith
  have hle : ‖unitCirclePoint θ + 1‖ ≤ 2 := by
    have := norm_add_le (unitCirclePoint θ) 1; rw [norm_unitCirclePoint, norm_one] at this; linarith
  have hp : 0 < ‖unitCirclePoint θ + 1‖ := norm_pos_iff.2 hne
  have hs1 := one_le_norm_unitCirclePoint_sub_one θ h1 h2
  rw [localCoordAtOne, norm_div, norm_mul, le_div_iff₀ hp]
  have : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [this]; linarith

lemma three_le_exp_half_depth (hn : NumericalBounds g) : 3 ≤ Real.exp (g.depth / 2) := by
  have := Real.add_one_le_exp (g.depth / 2); linarith [hn.le_depth]

lemma sub_one_le_norm_circlePointHalfDepth_sub_one (hn : NumericalBounds g) (θ : ℝ) : Real.exp (g.depth / 2) - 1 ≤ ‖circlePointHalfDepth g θ - 1‖ := by
  have := norm_sub_norm_le (circlePointHalfDepth g θ) 1
  rw [circlePointHalfDepth, norm_exp_ofReal_add_mul_I, norm_one] at this; rw [circlePointHalfDepth]; linarith

lemma one_le_norm_localCoordAtOne_circlePointHalfDepth (hn : NumericalBounds g) (θ : ℝ) : 1 ≤ ‖localCoordAtOne (circlePointHalfDepth g θ)‖ := by
  have hR := three_le_exp_half_depth hn
  have hs := sub_one_le_norm_circlePointHalfDepth_sub_one hn θ
  have hle : ‖circlePointHalfDepth g θ + 1‖ ≤ Real.exp (g.depth / 2) + 1 := by
    have := norm_add_le (circlePointHalfDepth g θ) 1; rw [circlePointHalfDepth, norm_exp_ofReal_add_mul_I, norm_one] at this; rw [circlePointHalfDepth]; linarith
  have hge : Real.exp (g.depth / 2) - 1 ≤ ‖circlePointHalfDepth g θ + 1‖ := by
    have := norm_sub_norm_le (circlePointHalfDepth g θ) (-1)
    rw [circlePointHalfDepth, norm_exp_ofReal_add_mul_I, norm_neg, norm_one, sub_neg_eq_add] at this; rw [circlePointHalfDepth]; linarith
  have hp : 0 < ‖circlePointHalfDepth g θ + 1‖ := by linarith
  rw [localCoordAtOne, norm_div, norm_mul, le_div_iff₀ hp]
  have : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [this]; linarith

lemma half_le_norm_circlePointNegHalfDepth_sub_one (hn : NumericalBounds g) (θ : ℝ) : 1 / 2 ≤ ‖circlePointNegHalfDepth g θ - 1‖ := by
  have h := norm_sub_norm_le 1 (circlePointNegHalfDepth g θ)
  rw [norm_one, circlePointNegHalfDepth, norm_exp_ofReal_add_mul_I] at h
  have hx : Real.exp (-(g.depth / 2)) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    have := three_le_exp_half_depth hn
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  rw [norm_sub_rev] at h; rw [circlePointNegHalfDepth]; linarith

lemma scaledLogNorm_circlePointHalfDepth (hn : NumericalBounds g) (θ : ℝ) : g.scaledLogNorm (circlePointHalfDepth g θ) = 500 := by
  have hL := hn.le_depth
  rw [scaledLogNorm_eq, circlePointHalfDepth, norm_exp_ofReal_add_mul_I, Real.log_exp, GluingData.heightUnit]; field_simp; ring

lemma not_exists_int_eq_half : ¬ ∃ j : ℤ, (1 / 2 : ℝ) = j := by
  rintro ⟨j, hj⟩
  have h0 : (0 : ℝ) < j := by rw [← hj]; norm_num
  have h1 : (j : ℝ) < 1 := by rw [← hj]; norm_num
  have a : (0 : ℤ) < j := by exact_mod_cast h0
  have b : j < 1 := by exact_mod_cast h1
  omega

lemma cutoffNearOne_eq_zero_of_half_le_norm_sub_one (hB : BasicCutoffProperties) (hn : NumericalBounds g) (w : ℂ) (h : 1 / 2 ≤ ‖w - 1‖) : g.params.cutoffNearOne w = 0 :=
  hB.cutoffNearOne_eq_zero g.params w hn.cutoffRadius_pos (by linarith [hn.cutoffRadius_lt])

lemma arg_exp_ofReal (r : ℝ) : arg (exp (r : ℂ)) = 0 := by
  rw [← Complex.ofReal_exp]; exact Complex.arg_ofReal_of_nonneg (Real.exp_pos r).le

lemma unitCirclePoint_div_circlePointHalfDepth (θ : ℝ) : unitCirclePoint θ / circlePointHalfDepth g θ = exp ((-(g.depth / 2) : ℝ) : ℂ) := by
  rw [unitCirclePoint, circlePointHalfDepth, ← Complex.exp_sub]
  have : ((0 : ℝ) : ℂ) + (θ : ℂ) * I - (((g.depth / 2 : ℝ) : ℂ) + ((θ - 2 * π : ℝ) : ℂ) * I) =
      ((-(g.depth / 2) : ℝ) : ℂ) + 2 * π * I := by push_cast; ring
  rw [this, exp_add_two_pi_mul_I]

lemma circlePointNegHalfDepth_div_unitCirclePoint (θ : ℝ) : circlePointNegHalfDepth g θ / unitCirclePoint θ = exp ((-(g.depth / 2) : ℝ) : ℂ) := by
  rw [unitCirclePoint, circlePointNegHalfDepth, ← Complex.exp_sub]; congr 1; push_cast; ring

end MonopoleEquations.RealBasePointBounds
