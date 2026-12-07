import MonopoleEquations.CuspNeckDensities.LatticeBumpSumPoleBoundSmallParam
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDensityBounds
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

lemma neg_log_two_le_regularizedLogSincProfile {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) : -Real.log 2 ≤ regularizedLogSincProfile y := by
  unfold regularizedLogSincProfile
  rcases eq_or_lt_of_le h0 with e | hy
  · rw [← e]; simp; exact Real.log_nonneg (by norm_num)
  have hpy : 0 < π * y := by positivity
  have hs : 0 < Real.sinc (π * y) := by
    rw [Real.sinc_of_ne_zero hpy.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hpy (by nlinarith [Real.pi_pos])) hpy
  have hs2 : Real.sinc (π * y) ≤ 2 * (1 - y) := by
    rcases le_or_gt y (1 / 2) with hy2 | hy2
    · linarith [Real.sinc_le_one (π * y)]
    · rw [Real.sinc_of_ne_zero hpy.ne', div_le_iff₀ hpy]
      have : Real.sin (π * y) ≤ π * (1 - y) := by
        rw [← Real.sin_pi_sub, show π - π * y = π * (1 - y) by ring]
        exact Real.sin_le (by nlinarith [Real.pi_pos])
      nlinarith [mul_pos (mul_pos Real.pi_pos (show 0 < 1 - y by linarith)) (show (0:ℝ) < 2 * y - 1 by linarith)]
  have := Real.log_le_log hs hs2
  rw [Real.log_mul (by norm_num) (by linarith)] at this
  linarith

lemma regularizedLogSincProfile_le_log_two {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) : regularizedLogSincProfile y ≤ Real.log 2 := by
  unfold regularizedLogSincProfile
  have hl : Real.log (1 - y) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  rcases eq_or_lt_of_le h0 with e | hy
  · rw [← e]; simp; exact Real.log_nonneg (by norm_num)
  have hpy : 0 < π * y := by positivity
  have hs : 1 / 2 ≤ Real.sinc (π * y) := by
    rw [Real.sinc_of_ne_zero hpy.ne', le_div_iff₀ hpy]
    have := Real.mul_le_sin hpy.le (by nlinarith [Real.pi_pos])
    have e : 2 / π * (π * y) = 2 * y := by field_simp
    nlinarith [Real.pi_le_four]
  have := Real.log_le_log (by norm_num) hs
  rw [one_div, Real.log_inv] at this
  linarith

lemma neg_two_mul_log_sub_two_le_selfInteractionTerm {A t l : ℝ} (hA : 1 ≤ A) (ht : 0 ≤ t) (hl : 0 ≤ l) (h1 : t * (A + l) < 1) (h2 : t * A ≤ 1 / 2) :
    -2 * Real.log (A + l) - 2 ≤ selfInteractionTerm A t l := by
  unfold selfInteractionTerm
  have e : Real.log ((A + l) / A) = Real.log (A + l) - Real.log A := Real.log_div (by linarith) (by linarith)
  have hlA := Real.log_nonneg hA
  have a1 := neg_log_two_le_regularizedLogSincProfile (y := t * (A + l)) (by positivity) h1
  have a2 := regularizedLogSincProfile_le_log_two (y := t * A) (by positivity) h2
  have l2 := Real.log_two_lt_d9
  linarith

lemma two_mul_log_le_div_four_add_three {y : ℝ} (hy : 0 < y) : 2 * Real.log y ≤ y / 4 + 3 := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < y / 8 by positivity)
  rw [Real.log_div hy.ne' (by norm_num)] at h1
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  linarith

lemma modulusChange_self (h : DensityHypotheses P) {l : ℝ} (hl : 4 ≤ l) (z : ℂ) : P.modulusChange l l z = z := by
  have hA := (h.neckRescaleProperties P.profile P.profileInv h.isAdmissible.isNeckCoordinate).2.2.2.2 l l (by linarith) (by linarith)
  have hrad : radialNeckMap P.profile P.profileInv l l = id := funext fun ζ => (hA.2.2 ζ).1
  have hloc : latticeTransplant l (radialNeckMap P.profile P.profileInv l l) z = z := by
    unfold latticeTransplant; rw [hrad]; split_ifs with hr
    · simp only [id]; rw [(h.twoArtanhHalfProperties.twoArtanhHalf_localCoord_exp _ (by linarith)).1, add_comm]; exact (eq_latticeReduce_add_latticePoint l z).symm
    · rfl
  show stripNeckRescale P.profile P.profileInv l l (latticeTransplant l (radialNeckMap P.profile P.profileInv l l) z) = z
  rw [hloc]; unfold stripNeckRescale; rw [(hA.2.1 z.re).2.1]; exact Complex.re_add_im z

lemma le_logNorm_deriv_div_twistCoordOfLog (ha : TwoArtanhHalfProperties) {l : ℝ} (hp : LengthIndependentData.PunctureCoordSpec l) (hl : 0 ≤ l) {W : ℂ} (hW : ‖W‖ ≤ 1)
    (h1 : W ≠ (puncturePos l : ℂ)) (h2 : W ≠ -(puncturePos l : ℂ)) (hη : ‖bubbleCoordinate l W‖ ≤ 3) :
    2 * l + |logNorm (twistCoordOfLog l W)| - 20 ≤ logNorm (deriv (twistCoordOfLog l) W / twistCoordOfLog l W) := by
  obtain ⟨e1, e2⟩ := bubbleCoordinate_ne_half_and_neg_half ha hp hl (show ‖W‖ < 2 by linarith)
  have hE := exp_add_one_ne_zero_of_norm_lt_two ha (show ‖W‖ < 2 by linarith)
  have ha0 := e1 h2
  have hb0 := e2 h1
  rw [deriv_twistCoordOfLog_div_eq l hE ha0 hb0]
  set η := bubbleCoordinate l W
  have hna : ‖2 * η + 1‖ ≠ 0 := norm_ne_zero_iff.mpr ha0
  have hnb : ‖2 * η - 1‖ ≠ 0 := norm_ne_zero_iff.mpr hb0
  have hnE : ‖exp W + 1‖ ≠ 0 := norm_ne_zero_iff.mpr hE
  have hv : logNorm (twistCoordOfLog l W) = Real.log ‖2 * η - 1‖ - Real.log ‖2 * η + 1‖ := by
    rw [logNorm, twistCoordOfLog_eq_twistCoordinate_bubbleCoordinate, twistCoordinate, norm_div, Real.log_div hnb hna]
  have hn : ‖16 * ((Real.exp (2 * l) : ℝ) : ℂ) * exp W / ((exp W + 1) ^ 2 * ((2 * η + 1) * (2 * η - 1)))‖ =
      16 * Real.exp (2 * l) * Real.exp W.re / (‖exp W + 1‖ ^ 2 * (‖2 * η + 1‖ * ‖2 * η - 1‖)) := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    norm_num
  rw [hv, logNorm, hn, Real.log_div (by positivity) (mul_ne_zero (pow_ne_zero 2 hnE) (mul_ne_zero hna hnb)),
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, Real.log_mul (pow_ne_zero 2 hnE) (mul_ne_zero hna hnb),
    Real.log_pow, Real.log_mul hna hnb]
  have hre := abs_le.mp (le_trans (Complex.abs_re_le_norm W) hW)
  have hEn : ‖exp W + 1‖ ≤ 4 := by
    have := norm_add_le (exp W) 1
    rw [Complex.norm_exp, norm_one] at this
    have : Real.exp W.re ≤ Real.exp 1 := Real.exp_le_exp.mpr hre.2
    have := Real.exp_one_lt_d9
    linarith
  have hlE : Real.log ‖exp W + 1‖ ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr hE); linarith
  have hla : Real.log ‖2 * η + 1‖ ≤ 6 := by
    have := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr ha0)
    have := norm_add_le (2 * η) 1
    rw [norm_mul, norm_one] at this; norm_num at this
    linarith
  have hlb : Real.log ‖2 * η - 1‖ ≤ 6 := by
    have := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr hb0)
    have := norm_sub_le (2 * η) 1
    rw [norm_mul, norm_one] at this; norm_num at this
    linarith
  have h16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  have habs : |Real.log ‖2 * η - 1‖ - Real.log ‖2 * η + 1‖| ≤
      12 - Real.log ‖2 * η - 1‖ - Real.log ‖2 * η + 1‖ := by
    rw [abs_le]; constructor <;> linarith
  push_cast
  linarith

end MonopoleEquations.CuspDensityBounds
