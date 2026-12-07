import MonopoleEquations.QuotientGluingModel.NormalizedGluingMaps
open scoped ComplexConjugate Real
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeChartGluing
open MonopoleEquations.BubbleGluing

variable (g : GluingData)

lemma heightUnit_pos (hA : g.CutoffProfileProperties) : 0 < g.heightUnit := by unfold GluingData.heightUnit; linarith [hA.depth_ge]

lemma scaledLogNorm_def (z : ℂ) : g.scaledLogNorm z = Real.log ‖z‖ / g.heightUnit := rfl

lemma norm_lt_exp_of_scaledLogNorm_lt (hA : g.CutoffProfileProperties) {z : ℂ} (hz : z ≠ 0) {a : ℝ} (h : g.scaledLogNorm z < a) :
    ‖z‖ < Real.exp (a * g.heightUnit) := by
  have hr := heightUnit_pos g hA
  rw [scaledLogNorm_def, div_lt_iff₀ hr] at h
  exact (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz)).1 h

lemma exp_lt_norm_of_lt_scaledLogNorm (hA : g.CutoffProfileProperties) {z : ℂ} (hz : z ≠ 0) {a : ℝ} (h : a < g.scaledLogNorm z) :
    Real.exp (a * g.heightUnit) < ‖z‖ := by
  have hr := heightUnit_pos g hA
  rw [scaledLogNorm_def, lt_div_iff₀ hr] at h
  exact (Real.lt_log_iff_exp_lt (norm_pos_iff.2 hz)).1 h

lemma scaledLogNorm_mul_exp {z : ℂ} (hz : z ≠ 0) {t : ℝ} :
    g.scaledLogNorm (z * (Real.exp t : ℂ)) = g.scaledLogNorm z + t / g.heightUnit := by
  rw [scaledLogNorm_def, scaledLogNorm_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t),
    Real.log_mul (norm_ne_zero_iff.2 hz) (Real.exp_pos t).ne', Real.log_exp, add_div]

lemma scaledLogNorm_neg_inv_conj (z : ℂ) : g.scaledLogNorm (-(conj z)⁻¹) = - g.scaledLogNorm z := by
  rw [scaledLogNorm_def, scaledLogNorm_def, norm_neg, norm_inv, Complex.norm_conj, Real.log_inv, neg_div]

lemma scaledLogNorm_conj (z : ℂ) : g.scaledLogNorm (conj z) = g.scaledLogNorm z := by
  rw [scaledLogNorm_def, scaledLogNorm_def, Complex.norm_conj]

lemma localCoordAtOne_conj (w : ℂ) : localCoordAtOne (conj w) = conj (localCoordAtOne w) := by
  simp only [localCoordAtOne, map_div₀, map_mul, map_sub, map_add, map_one, map_ofNat]

lemma one_le_norm_localCoordAtOne_of_three_le_norm {f : ℂ} (hf : 3 ≤ ‖f‖) : 1 ≤ ‖localCoordAtOne f‖ := by
  have h1 : f + 1 ≠ 0 := by
    intro h; have : f = -1 := by linear_combination h
    rw [this] at hf; norm_num at hf
  have hp : 0 < ‖f + 1‖ := norm_pos_iff.2 h1
  have e1 : ‖f + 1‖ ≤ ‖f‖ + 1 := by simpa using norm_add_le f 1
  have e2 : ‖f‖ - 1 ≤ ‖f - 1‖ := by simpa using norm_sub_norm_le f 1
  rw [localCoordAtOne, norm_div, norm_mul, le_div_iff₀ hp]
  simp; nlinarith

lemma one_le_norm_localCoordAtOne_of_norm_le {f : ℂ} (hf : ‖f‖ ≤ 1 / 10) : 1 ≤ ‖localCoordAtOne f‖ := by
  have e1 : ‖f + 1‖ ≤ ‖f‖ + 1 := by simpa using norm_add_le f 1
  have e2 : 1 - ‖f‖ ≤ ‖f - 1‖ := by
    have := norm_sub_norm_le (1 : ℂ) f; rw [norm_sub_rev] at this; simpa using this
  have h1 : f + 1 ≠ 0 := by
    intro h; have : f = -1 := by linear_combination h
    rw [this] at hf; norm_num at hf
  have hp : 0 < ‖f + 1‖ := norm_pos_iff.2 h1
  rw [localCoordAtOne, norm_div, norm_mul, le_div_iff₀ hp]
  simp; nlinarith [norm_nonneg f]

lemma one_le_norm_transitionAtZero {f : ℂ} (hf : 3 ≤ ‖f‖) : 1 ≤ ‖transitionAtZero f‖ := by
  have h1 : 2 - f ≠ 0 := by
    intro h; have : f = 2 := by linear_combination -h
    rw [this] at hf; norm_num at hf
  have hp : 0 < ‖2 - f‖ := norm_pos_iff.2 h1
  have e1 : ‖2 - f‖ ≤ 2 + ‖f‖ := by simpa using norm_sub_le (2 : ℂ) f
  rw [transitionAtZero, norm_div, norm_mul, le_div_iff₀ hp]
  simp; nlinarith

lemma one_le_norm_transitionAtInfinity {f : ℂ} (hf : ‖f‖ ≤ 1 / 10) : 1 ≤ ‖transitionAtInfinity f‖ := by
  have e1 : ‖2 * f - 1‖ ≤ 2 * ‖f‖ + 1 := by
    have := norm_sub_le (2 * f) 1; simpa [norm_mul] using this
  have h1 : 2 * f - 1 ≠ 0 := by
    intro h; have : f = 1 / 2 := by linear_combination h / 2
    rw [this] at hf; norm_num at hf
  have hp : 0 < ‖2 * f - 1‖ := norm_pos_iff.2 h1
  rw [transitionAtInfinity, norm_div, le_div_iff₀ hp]
  simp; nlinarith

lemma smoothRamp_neg_logNorm_eq_zero (hA : g.CutoffProfileProperties) {z : ℂ} (hz : 1 ≤ ‖z‖) : smoothRampFromFour (-logNorm z) = 0 :=
  hA.smoothRamp_eq_zero_of_le _ (by
    have : 0 ≤ logNorm z := Real.log_nonneg hz
    linarith)

lemma neckProfileAtZero_eq_zero (hA : g.CutoffProfileProperties) {f : ℂ} (hf : 3 ≤ ‖f‖) : neckProfileAtZero f = 0 := by
  rw [neckProfileAtZero, smoothRamp_neg_logNorm_eq_zero g hA (one_le_norm_localCoordAtOne_of_three_le_norm hf), smoothRamp_neg_logNorm_eq_zero g hA (one_le_norm_transitionAtZero hf)]; simp

lemma neckProfileAtInfinity_eq_zero (hA : g.CutoffProfileProperties) {f : ℂ} (hf : ‖f‖ ≤ 1 / 10) : neckProfileAtInfinity f = 0 := by
  rw [neckProfileAtInfinity, smoothRamp_neg_logNorm_eq_zero g hA (one_le_norm_localCoordAtOne_of_norm_le hf), smoothRamp_neg_logNorm_eq_zero g hA (one_le_norm_transitionAtInfinity hf)]; simp

lemma three_le_norm_of_norm_transitionAtInfinity_le {f : ℂ} (h0 : transitionAtInfinity f ≠ 0) (h : ‖transitionAtInfinity f‖ ≤ 1 / 4) : 3 ≤ ‖f‖ := by
  have h1 : 2 * f - 1 ≠ 0 := by
    intro h'; apply h0; rw [transitionAtInfinity, h', div_zero]
  have hp : 0 < ‖2 * f - 1‖ := norm_pos_iff.2 h1
  have e : ‖transitionAtInfinity f‖ = 2 / ‖2 * f - 1‖ := by rw [transitionAtInfinity, norm_div]; simp
  rw [e, div_le_iff₀ hp] at h
  have e1 : ‖2 * f - 1‖ ≤ 2 * ‖f‖ + 1 := by
    have := norm_sub_le (2 * f) 1; simpa [norm_mul] using this
  linarith

lemma norm_le_of_norm_transitionAtZero_le {f : ℂ} (h0 : transitionAtZero f ≠ 0) (h : ‖transitionAtZero f‖ ≤ 1 / 100) : ‖f‖ ≤ 1 / 10 := by
  have h1 : 2 - f ≠ 0 := by
    intro h'; apply h0; rw [transitionAtZero, h', div_zero]
  have key : f * (2 + transitionAtZero f) = 2 * transitionAtZero f := by
    rw [transitionAtZero]; field_simp; ring
  have e1 : 2 - ‖transitionAtZero f‖ ≤ ‖2 + transitionAtZero f‖ := by
    have := norm_sub_norm_le (2 : ℂ) (-transitionAtZero f); simpa [sub_neg_eq_add] using this
  have e2 : ‖f‖ * ‖2 + transitionAtZero f‖ = 2 * ‖transitionAtZero f‖ := by
    rw [← norm_mul, key, norm_mul]; simp
  nlinarith [norm_nonneg f, norm_nonneg (transitionAtZero f)]

end MonopoleEquations.TubeChartGluing
