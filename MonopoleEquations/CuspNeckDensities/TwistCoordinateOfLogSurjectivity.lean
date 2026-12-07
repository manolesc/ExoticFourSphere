import MonopoleEquations.CuspNeckDensities.TwistCoordinateOfLogAnalyticity
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.PunctureLocalCoordinates
open MonopoleEquations.SurfaceDegenerationHypotheses

lemma exists_twistCoordOfLog_eq (h : TwoArtanhHalfProperties) (l : ℝ) (hl : 10 < l) (v : ℂ)
    (hv : 2 * Real.exp (-(2 * l)) < ‖localCoordAtOne v‖ ∨ v = -1) (h1 : v ≠ 1) :
    ∃ W : ℂ, ‖W‖ < 1 ∧ W ≠ -((puncturePos l : ℝ) : ℂ) ∧ twistCoordOfLog l W = v := by
  have hεp := exp_neg_two_mul_pos l
  have h1v : (1 : ℂ) - v ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have hsm : Real.exp (-(2 * l)) * ‖(1 + v) / (2 * (1 - v))‖ ≤ 1 / 2 := by
    rcases hv with hv | hv
    · by_cases hm : v = -1
      · rw [hm]; norm_num
      · have hv1 : v + 1 ≠ 0 := fun e => hm (by linear_combination e)
        have e : (1 + v) / (2 * (1 - v)) * localCoordAtOne v = -1 := by
          rw [localCoordAtOne_eq]
          have h1v' : v - 1 ≠ 0 := sub_ne_zero.2 h1
          field_simp; ring
        have e2 : ‖(1 + v) / (2 * (1 - v))‖ * ‖localCoordAtOne v‖ = 1 := by rw [← norm_mul, e]; simp
        have := mul_le_mul_of_nonneg_left hv.le (norm_nonneg ((1 + v) / (2 * (1 - v))))
        nlinarith
    · rw [hv]; norm_num
  have hζ : ‖((Real.exp (-(2 * l)) : ℝ) : ℂ) * ((1 + v) / (2 * (1 - v)))‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hεp]; exact hsm
  set ζ0 := ((Real.exp (-(2 * l)) : ℝ) : ℂ) * ((1 + v) / (2 * (1 - v))) with hζ0
  have hx : localCoordAtOne (exp (twoArtanhHalf ζ0)) = ζ0 := (h.localCoord_exp_twoArtanhHalf ζ0 (by linarith)).1
  have hW : ‖twoArtanhHalf ζ0‖ ≤ 3 / 4 := by have := (h.norm_twoArtanhHalf_bounds ζ0 (by linarith)).2; linarith
  have heta : scaledLocalCoordExp l (twoArtanhHalf ζ0) = (1 + v) / (2 * (1 - v)) := by
    unfold scaledLocalCoordExp; rw [hx, hζ0, ← mul_assoc, exp_two_mul_mul_exp_neg_two_mul, one_mul]
  have hne : 2 * ((1 + v) / (2 * (1 - v))) + 1 ≠ 0 := by
    have : 2 * ((1 + v) / (2 * (1 - v))) + 1 = 2 / (1 - v) := by field_simp; ring
    rw [this]; exact div_ne_zero two_ne_zero h1v
  refine ⟨twoArtanhHalf ζ0, by linarith, ?_, ?_⟩
  · intro e
    have := (two_mul_scaledLocalCoordExp_add_one_eq_zero_iff h l hl (by linarith : ‖twoArtanhHalf ζ0‖ < 3)).2 e
    rw [heta] at this; exact hne this
  · rw [twistCoordOfLog_eq, heta]; unfold twistCoordinate; rw [div_eq_iff hne]; field_simp; ring

lemma punctureRatio_sub_one (l : ℝ) (hl : 10 < l) :
    punctureRatio l - 1 = Real.exp (-(2 * l)) / (2 - Real.exp (-(2 * l)) / 2) := by
  have := exp_neg_two_mul_le_of_ten_lt l hl
  have hne : (2:ℝ) - Real.exp (-(2 * l)) / 2 ≠ 0 := ne_of_gt (by linarith)
  unfold punctureRatio; rw [div_sub_one hne]; congr 1; ring

lemma punctureRatio_add_one (l : ℝ) (hl : 10 < l) :
    punctureRatio l + 1 = 4 / (2 - Real.exp (-(2 * l)) / 2) := by
  have := exp_neg_two_mul_le_of_ten_lt l hl
  have hne : (2:ℝ) - Real.exp (-(2 * l)) / 2 ≠ 0 := ne_of_gt (by linarith)
  unfold punctureRatio; rw [div_add_one hne]; congr 1; ring

lemma exp_two_mul_eq_punctureRatio (l : ℝ) (hl : 10 < l) : Real.exp (2 * l) = (punctureRatio l + 1) / (4 * (punctureRatio l - 1)) := by
  have := exp_neg_two_mul_le_of_ten_lt l hl; have hp := exp_neg_two_mul_pos l
  have hne : (2:ℝ) - Real.exp (-(2 * l)) / 2 ≠ 0 := ne_of_gt (by linarith)
  have e : Real.exp (2 * l) = (Real.exp (-(2 * l)))⁻¹ := by rw [Real.exp_neg, inv_inv]
  rw [punctureRatio_sub_one l hl, punctureRatio_add_one l hl, e]
  have := hp.ne'
  field_simp
  have h4 : (2:ℝ) ^ 2 - Real.exp (-(2 * l)) ≠ 0 := ne_of_gt (by nlinarith)
  rw [div_self h4]

lemma twistCoordinate_mul_localCoordAtOne_eq_div {s w : ℂ} (hw : w + 1 ≠ 0) (hs : s - 1 ≠ 0) :
    twistCoordinate ((s + 1) / (4 * (s - 1)) * localCoordAtOne w) = (w - s) / (s * w - 1) := by
  have hk : (2 : ℂ) / ((s - 1) * (w + 1)) ≠ 0 := div_ne_zero two_ne_zero (mul_ne_zero hs hw)
  have e1 : 2 * ((s + 1) / (4 * (s - 1)) * localCoordAtOne w) - 1 = (w - s) * (2 / ((s - 1) * (w + 1))) := by
    rw [localCoordAtOne_eq]; field_simp; ring
  have e2 : 2 * ((s + 1) / (4 * (s - 1)) * localCoordAtOne w) + 1 = (s * w - 1) * (2 / ((s - 1) * (w + 1))) := by
    rw [localCoordAtOne_eq]; field_simp; ring
  unfold twistCoordinate; rw [e1, e2, mul_div_mul_right _ _ hk]

lemma one_lt_punctureRatio (l : ℝ) (hl : 10 < l) : 1 < punctureRatio l := by
  have := punctureRatio_sub_one l hl; have := exp_neg_two_mul_le_of_ten_lt l hl; have hp := exp_neg_two_mul_pos l
  have : 0 < Real.exp (-(2 * l)) / (2 - Real.exp (-(2 * l)) / 2) := div_pos hp (by linarith)
  linarith

lemma twistCoordOfLog_eq_div (l : ℝ) (hl : 10 < l) (W : ℂ) (hW : ‖W‖ < 3) :
    twistCoordOfLog l W = (exp W - (punctureRatio l : ℂ)) / ((punctureRatio l : ℂ) * exp W - 1) := by
  rw [twistCoordOfLog_eq]; unfold scaledLocalCoordExp
  have e : ((Real.exp (2 * l) : ℝ) : ℂ) = ((punctureRatio l : ℂ) + 1) / (4 * ((punctureRatio l : ℂ) - 1)) := by
    rw [exp_two_mul_eq_punctureRatio l hl]; push_cast; ring
  rw [e]
  apply twistCoordinate_mul_localCoordAtOne_eq_div (exp_add_one_ne_zero_of_norm_lt_three hW)
  have := one_lt_punctureRatio l hl
  intro h0
  have : (punctureRatio l : ℂ) = 1 := by linear_combination h0
  exact absurd (by exact_mod_cast this : punctureRatio l = 1) (ne_of_gt (one_lt_punctureRatio l hl))

lemma sq_add_le_sixteen_mul_and_pos {t u x : ℝ} (ht1 : 1 < t) (ht2 : t ≤ 2) (hu1 : 1 ≤ t * u) (hu2 : u ≤ t)
    (hx : x ≤ u) :
    (t ^ 2 - u) ^ 2 + 2 * t ^ 2 * (u - x) ≤ 16 * ((t ^ 2 * u - 1) ^ 2 + 2 * t ^ 2 * (u - x)) ∧
    (t ^ 2 * u - 1) ^ 2 + 2 * t ^ 2 * (u - x) ≤ 16 * ((t ^ 2 - u) ^ 2 + 2 * t ^ 2 * (u - x)) ∧
    0 < (t ^ 2 * u - 1) ^ 2 + 2 * t ^ 2 * (u - x) := by
  have key : t ^ 3 - 4 * t ^ 2 + 4 * t - 1 ≤ 0 := by
    have a : (t - 1) * (t - 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have b : (t - 1) * ((t - 1) * (t - 2) - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linear_combination b
  have tp : 0 < t := by linarith
  have h1 : t ^ 2 * (t * u) ≥ t ^ 2 * 1 := mul_le_mul_of_nonneg_left hu1 (sq_nonneg t)
  have h2 : t ^ 2 * u ≤ t ^ 2 * t := mul_le_mul_of_nonneg_left hu2 (sq_nonneg t)
  have h3 : t * (t * u) ≥ t * 1 := mul_le_mul_of_nonneg_left hu1 tp.le
  have ht : t ^ 2 - t > 0 := by nlinarith
  have d1 : 0 < t ^ 2 - u := by linarith
  have d2 : 0 < t ^ 2 * u - 1 := by nlinarith
  have d3' : t * (t ^ 2 - u) ≤ t * (4 * (t ^ 2 * u - 1)) := by nlinarith
  have d3 : t ^ 2 - u ≤ 4 * (t ^ 2 * u - 1) := le_of_mul_le_mul_left d3' tp
  have d4 : t ^ 2 * u - 1 ≤ 4 * (t ^ 2 - u) := by nlinarith
  have q1 : (t ^ 2 - u) ^ 2 ≤ (4 * (t ^ 2 * u - 1)) ^ 2 := pow_le_pow_left₀ d1.le d3 2
  have q2 : (t ^ 2 * u - 1) ^ 2 ≤ (4 * (t ^ 2 - u)) ^ 2 := pow_le_pow_left₀ d2.le d4 2
  have C0 : 0 ≤ 2 * t ^ 2 * (u - x) := mul_nonneg (by positivity) (by linarith)
  have q3 : 0 < (t ^ 2 * u - 1) ^ 2 := by positivity
  refine ⟨by nlinarith, by nlinarith, by linarith⟩

lemma norm_sub_div_norm_mul_sub_one_bounds {w : ℂ} {t : ℝ} (ht1 : 1 < t) (ht2 : t ≤ 2) (hu1 : 1 ≤ t * ‖w‖)
    (hu2 : ‖w‖ ≤ t) : 1 / 4 ≤ ‖w - ((t ^ 2 : ℝ) : ℂ)‖ / ‖((t ^ 2 : ℝ) : ℂ) * w - 1‖ ∧
      ‖w - ((t ^ 2 : ℝ) : ℂ)‖ / ‖((t ^ 2 : ℝ) : ℂ) * w - 1‖ ≤ 4 := by
  have nu : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
  have N1 : ‖w - ((t ^ 2 : ℝ) : ℂ)‖ ^ 2 = (t ^ 2 - ‖w‖) ^ 2 + 2 * t ^ 2 * (‖w‖ - w.re) := by
    rw [Complex.sq_norm, normSq_apply]; simp only [sub_re, sub_im, ofReal_re, ofReal_im]
    linear_combination (-1 : ℝ) * nu
  have N2 : ‖((t ^ 2 : ℝ) : ℂ) * w - 1‖ ^ 2 = (t ^ 2 * ‖w‖ - 1) ^ 2 + 2 * t ^ 2 * (‖w‖ - w.re) := by
    rw [Complex.sq_norm, normSq_apply]
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, one_re, one_im]
    linear_combination (-(t ^ 2) ^ 2) * nu
  obtain ⟨r1, r2, r3⟩ := sq_add_le_sixteen_mul_and_pos ht1 ht2 hu1 hu2 (re_le_norm w)
  rw [← N1, ← N2] at r1 r2; rw [← N2] at r3
  have A0 := norm_nonneg (w - ((t ^ 2 : ℝ) : ℂ))
  have B0 := norm_nonneg (((t ^ 2 : ℝ) : ℂ) * w - 1)
  have Bp : 0 < ‖((t ^ 2 : ℝ) : ℂ) * w - 1‖ := by
    rcases B0.lt_or_eq with h | h
    · exact h
    · rw [← h] at r3; norm_num at r3
  have s1 : ‖w - ((t ^ 2 : ℝ) : ℂ)‖ ≤ 4 * ‖((t ^ 2 : ℝ) : ℂ) * w - 1‖ :=
    (pow_le_pow_iff_left₀ A0 (by positivity) two_ne_zero).1 (by rw [mul_pow]; linarith)
  have s2 : ‖((t ^ 2 : ℝ) : ℂ) * w - 1‖ ≤ 4 * ‖w - ((t ^ 2 : ℝ) : ℂ)‖ :=
    (pow_le_pow_iff_left₀ B0 (by positivity) two_ne_zero).1 (by rw [mul_pow]; linarith)
  constructor
  · rw [le_div_iff₀ Bp]; linarith
  · rw [div_le_iff₀ Bp]; linarith

end MonopoleEquations.PunctureLocalCoordinates
