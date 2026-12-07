import MonopoleEquations.CuspNeckDensities.ModulusChangeSpecification
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.PunctureLocalCoordinates
open MonopoleEquations.SurfaceDegenerationHypotheses

lemma localCoordAtOne_eq (w : ℂ) : localCoordAtOne w = 2 * (w - 1) / (w + 1) := rfl

lemma abs_im_lt_pi_of_norm_lt_three {z : ℂ} (hz : ‖z‖ < 3) : |z.im| < π :=
  lt_of_le_of_lt (abs_im_le_norm z) (lt_trans hz Real.pi_gt_three)

lemma exp_add_one_ne_zero_of_norm_lt_three {z : ℂ} (hz' : ‖z‖ < 3) : exp z + 1 ≠ 0 := by
  have hz := abs_im_lt_pi_of_norm_lt_three hz'
  intro h
  have h1 : exp z = -1 := by linear_combination h
  have h2 : log (exp z) = z := log_exp (by linarith [(abs_lt.1 hz).1]) (by linarith [(abs_lt.1 hz).2])
  rw [h1, log_neg_one] at h2
  have : z.im = π := by rw [← h2]; simp
  rw [this, abs_of_pos Real.pi_pos] at hz
  exact lt_irrefl _ hz

lemma eq_of_localCoordAtOne_exp_eq (h : TwoArtanhHalfProperties) {W1 W2 : ℂ} (h1 : ‖W1‖ < 3) (h2 : ‖W2‖ < 3)
    (e : localCoordAtOne (exp W1) = localCoordAtOne (exp W2)) : W1 = W2 := by
  rw [← (h.twoArtanhHalf_localCoord_exp W1 h1).1, e, (h.twoArtanhHalf_localCoord_exp W2 h2).1]

lemma exp_two_mul_mul_exp_neg_two_mul (l : ℝ) : ((Real.exp (2 * l) : ℝ) : ℂ) * ((Real.exp (-(2 * l)) : ℝ) : ℂ) = 1 := by
  rw [← ofReal_mul, ← Real.exp_add]; simp

lemma exp_neg_two_mul_pos (l : ℝ) : 0 < Real.exp (-(2 * l)) := Real.exp_pos _

lemma exp_neg_two_mul_le_of_ten_lt (l : ℝ) (hl : 10 < l) : Real.exp (-(2 * l)) ≤ 1 / 121 := by
  have h1 : Real.exp (2 * l) = Real.exp l * Real.exp l := by rw [two_mul, Real.exp_add]
  have h2 := Real.add_one_le_exp l
  have h3 : (121 : ℝ) ≤ Real.exp (2 * l) := by rw [h1]; nlinarith
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h3

def punctureRatio (l : ℝ) : ℝ := (2 + Real.exp (-(2 * l)) / 2) / (2 - Real.exp (-(2 * l)) / 2)

lemma punctureRatio_pos (l : ℝ) (hl : 10 < l) : 0 < punctureRatio l := by
  have := exp_neg_two_mul_le_of_ten_lt l hl; have := exp_neg_two_mul_pos l
  unfold punctureRatio; apply div_pos <;> linarith

lemma puncturePos_eq_log_punctureRatio (l : ℝ) (hl : 10 < l) : puncturePos l = Real.log (punctureRatio l) ∧
    ((puncturePos l : ℝ) : ℂ) = twoArtanhHalf ((Real.exp (-(2 * l)) / 2 : ℝ) : ℂ) := by
  have e : (2 + ((Real.exp (-(2 * l)) / 2 : ℝ) : ℂ)) / (2 - ((Real.exp (-(2 * l)) / 2 : ℝ) : ℂ)) =
      ((punctureRatio l : ℝ) : ℂ) := by unfold punctureRatio; push_cast; ring
  have ha : twoArtanhHalf ((Real.exp (-(2 * l)) / 2 : ℝ) : ℂ) = ((Real.log (punctureRatio l) : ℝ) : ℂ) := by
    unfold twoArtanhHalf; rw [e, ofReal_log (punctureRatio_pos l hl).le]
  have hp : puncturePos l = Real.log (punctureRatio l) := by unfold puncturePos; rw [ha, ofReal_re]
  exact ⟨hp, by rw [ha, hp]⟩

lemma puncturePos_le_exp_and_exp_div_four_le (l : ℝ) (hl : 10 < l) : Real.exp (-(2 * l)) / 4 ≤ puncturePos l ∧ puncturePos l ≤ Real.exp (-(2 * l)) := by
  have he := exp_neg_two_mul_le_of_ten_lt l hl; have hp := exp_neg_two_mul_pos l
  rw [(puncturePos_eq_log_punctureRatio l hl).1]
  have hr := punctureRatio_pos l hl
  constructor
  · have h1 : Real.log (punctureRatio l)⁻¹ ≤ (punctureRatio l)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hr)
    rw [Real.log_inv] at h1
    have h2 : (punctureRatio l)⁻¹ = (2 - Real.exp (-(2 * l)) / 2) / (2 + Real.exp (-(2 * l)) / 2) := by
      unfold punctureRatio; rw [inv_div]
    rw [h2] at h1
    have h3 : 1 - (2 - Real.exp (-(2 * l)) / 2) / (2 + Real.exp (-(2 * l)) / 2) =
        Real.exp (-(2 * l)) / (2 + Real.exp (-(2 * l)) / 2) := by field_simp; ring
    have h4 : Real.exp (-(2 * l)) / 4 ≤ Real.exp (-(2 * l)) / (2 + Real.exp (-(2 * l)) / 2) := by
      apply div_le_div_of_nonneg_left hp.le (by linarith) (by linarith)
    linarith
  · have h1 := Real.log_le_sub_one_of_pos hr
    have h3 : punctureRatio l - 1 = Real.exp (-(2 * l)) / (2 - Real.exp (-(2 * l)) / 2) := by
      have hne : (2:ℝ) - Real.exp (-(2 * l)) / 2 ≠ 0 := ne_of_gt (by linarith)
      unfold punctureRatio; rw [div_sub_one hne]; congr 1; ring
    have h4 : Real.exp (-(2 * l)) / (2 - Real.exp (-(2 * l)) / 2) ≤ Real.exp (-(2 * l)) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith

lemma localCoordAtOne_exp_puncturePos (h : TwoArtanhHalfProperties) (l : ℝ) (hl : 10 < l) :
    localCoordAtOne (exp ((puncturePos l : ℝ) : ℂ)) = ((Real.exp (-(2 * l)) / 2 : ℝ) : ℂ) := by
  rw [(puncturePos_eq_log_punctureRatio l hl).2]
  apply (h.localCoord_exp_twoArtanhHalf _ _).1
  have := exp_neg_two_mul_le_of_ten_lt l hl; have := exp_neg_two_mul_pos l
  rw [norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith

lemma localCoordAtOne_exp_neg_puncturePos (h : TwoArtanhHalfProperties) (l : ℝ) (hl : 10 < l) :
    localCoordAtOne (exp (-((puncturePos l : ℝ) : ℂ))) = -((Real.exp (-(2 * l)) / 2 : ℝ) : ℂ) := by
  rw [(h.localCoord_exp_neg_and_conj _).1, localCoordAtOne_exp_puncturePos h l hl]

lemma puncturePos_pos_and_le (l : ℝ) (hl : 10 < l) : 0 < puncturePos l ∧ puncturePos l ≤ 1 / 121 := by
  have := puncturePos_le_exp_and_exp_div_four_le l hl; have := exp_neg_two_mul_le_of_ten_lt l hl; have := exp_neg_two_mul_pos l
  constructor <;> linarith

lemma norm_puncturePos (l : ℝ) (hl : 10 < l) : ‖((puncturePos l : ℝ) : ℂ)‖ = puncturePos l := by
  rw [norm_real, Real.norm_eq_abs, abs_of_pos (puncturePos_pos_and_le l hl).1]

lemma norm_exp_sub_one_bounds_of_norm_le_one {u : ℂ} (hu : ‖u‖ ≤ 1) : ‖u‖ - ‖u‖ ^ 2 ≤ ‖exp u - 1‖ ∧ ‖exp u - 1‖ ≤ ‖u‖ + ‖u‖ ^ 2 := by
  have h := Complex.norm_exp_sub_one_sub_id_le hu
  have e1 : u = (exp u - 1) - (exp u - 1 - u) := by ring
  have a1 := norm_sub_le (exp u - 1) (exp u - 1 - u); rw [← e1] at a1
  have e2 : exp u - 1 = (exp u - 1 - u) + u := by ring
  have a2 := norm_add_le (exp u - 1 - u) u; rw [← e2] at a2
  constructor <;> linarith

lemma localCoordAtOne_exp_sub (W q : ℂ) (h1 : exp W + 1 ≠ 0) (h2 : exp q + 1 ≠ 0) :
    localCoordAtOne (exp W) - localCoordAtOne (exp q) = 4 * (exp q * (exp (W - q) - 1)) / ((exp W + 1) * (exp q + 1)) := by
  have h3 := exp_ne_zero q
  rw [localCoordAtOne_eq, localCoordAtOne_eq, exp_sub]; field_simp; ring

lemma norm_bounds_of_norm_sub_le {a b : ℂ} {d : ℝ} (h : ‖a - b‖ ≤ d) : ‖b‖ - d ≤ ‖a‖ ∧ ‖a‖ ≤ ‖b‖ + d := by
  have := abs_le.1 ((abs_norm_sub_norm_le a b).trans h)
  constructor <;> linarith [this.1, this.2]

lemma norm_exp_bounds_of_norm_le {q : ℂ} (hq : ‖q‖ ≤ 1 / 10) : 89 / 100 ≤ ‖exp q‖ ∧ ‖exp q‖ ≤ 111 / 100 := by
  have h := norm_exp_sub_one_bounds_of_norm_le_one (by linarith : ‖q‖ ≤ 1)
  have h2 : ‖exp q - 1‖ ≤ 11 / 100 := by nlinarith [norm_nonneg q]
  have := norm_bounds_of_norm_sub_le h2
  rw [norm_one] at this
  constructor <;> linarith [this.1, this.2]

lemma norm_exp_add_one_bounds_of_norm_le {q : ℂ} (hq : ‖q‖ ≤ 1 / 10) : 189 / 100 ≤ ‖exp q + 1‖ ∧ ‖exp q + 1‖ ≤ 211 / 100 := by
  have h := norm_exp_sub_one_bounds_of_norm_le_one (by linarith : ‖q‖ ≤ 1)
  have h2 : ‖exp q + 1 - 2‖ ≤ 11 / 100 := by
    have e : exp q + 1 - 2 = exp q - 1 := by ring
    rw [e]; nlinarith [norm_nonneg q]
  have := norm_bounds_of_norm_sub_le h2
  have n2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [n2] at this
  constructor <;> linarith [this.1, this.2]

lemma norm_localCoordAtOne_exp_sub_bounds {W q : ℂ} (hW : ‖W‖ ≤ 1 / 10) (hq : ‖q‖ ≤ 1 / 10) :
    ‖W - q‖ / 2 ≤ ‖localCoordAtOne (exp W) - localCoordAtOne (exp q)‖ ∧ ‖localCoordAtOne (exp W) - localCoordAtOne (exp q)‖ ≤ 2 * ‖W - q‖ := by
  have hW3 : ‖W‖ < 3 := by linarith
  have hq3 : ‖q‖ < 3 := by linarith
  rw [localCoordAtOne_exp_sub W q (exp_add_one_ne_zero_of_norm_lt_three hW3) (exp_add_one_ne_zero_of_norm_lt_three hq3)]
  have hn : ‖W - q‖ ≤ 1 / 5 := by have := norm_sub_le W q; linarith
  obtain ⟨e1, e2⟩ := norm_exp_sub_one_bounds_of_norm_le_one (by linarith : ‖W - q‖ ≤ 1)
  obtain ⟨a1, a2⟩ := norm_exp_bounds_of_norm_le hq
  obtain ⟨b1, b2⟩ := norm_exp_add_one_bounds_of_norm_le hW
  obtain ⟨c1, c2⟩ := norm_exp_add_one_bounds_of_norm_le hq
  have n4 : ‖(4 : ℂ)‖ = 4 := by simp
  rw [norm_div, norm_mul, norm_mul, norm_mul, n4]
  have hn0 := norm_nonneg (W - q)
  have hBC1 : (189 / 100) * (189 / 100) ≤ ‖exp W + 1‖ * ‖exp q + 1‖ :=
    mul_le_mul b1 c1 (by norm_num) (by linarith)
  have hBC2 : ‖exp W + 1‖ * ‖exp q + 1‖ ≤ (211 / 100) * (211 / 100) :=
    mul_le_mul b2 c2 (norm_nonneg _) (by norm_num)
  have hsq : ‖W - q‖ ^ 2 ≤ ‖W - q‖ / 5 := by nlinarith
  have hAE1 : (89 / 100) * (‖W - q‖ - ‖W - q‖ ^ 2) ≤ ‖exp q‖ * ‖exp (W - q) - 1‖ :=
    mul_le_mul a1 e1 (by nlinarith) (by linarith)
  have hAE2 : ‖exp q‖ * ‖exp (W - q) - 1‖ ≤ (111 / 100) * (‖W - q‖ + ‖W - q‖ ^ 2) :=
    mul_le_mul a2 e2 (norm_nonneg _) (by norm_num)
  have hBC0 : 0 < ‖exp W + 1‖ * ‖exp q + 1‖ := by linarith
  have k1 := mul_le_mul_of_nonneg_left hBC2 hn0
  have k2 := mul_le_mul_of_nonneg_left hBC1 hn0
  constructor
  · rw [le_div_iff₀ hBC0]; nlinarith
  · rw [div_le_iff₀ hBC0]; nlinarith

lemma abs_log_le_two_of_mem_Icc {r : ℝ} (h1 : 1 / 4 ≤ r) (h2 : r ≤ 4) : |Real.log r| ≤ 2 := by
  have l4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have l2 := Real.log_two_lt_d9
  have hr : 0 < r := by linarith
  rw [abs_le]; constructor
  · have := Real.log_le_log (by norm_num) h1
    rw [one_div, Real.log_inv] at this; linarith
  · have := Real.log_le_log hr h2; linarith

end MonopoleEquations.PunctureLocalCoordinates
