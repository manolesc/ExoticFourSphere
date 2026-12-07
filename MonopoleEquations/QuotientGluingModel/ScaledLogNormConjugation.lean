import MonopoleEquations.QuotientGluingModel.ScaledLogNormTubeStrip
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
open scoped ComplexConjugate Real
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ScaledLogNormIdentities
open MonopoleEquations.BubbleGluing

variable (g : GluingData)

theorem localCoordAtOne_ne_two (w : ℂ) : localCoordAtOne w ≠ 2 := by
  unfold localCoordAtOne
  by_cases h : w + 1 = 0
  · simp [h]
  · intro e
    rw [div_eq_iff h] at e
    have : (4 : ℂ) = 0 := by linear_combination -e
    norm_num at this

theorem two_add_div_two_sub_localCoordAtOne {w : ℂ} (hw : w + 1 ≠ 0) : (2 + localCoordAtOne w) / (2 - localCoordAtOne w) = w := by
  unfold localCoordAtOne
  rw [show 2 + 2 * (w - 1) / (w + 1) = 4 * w / (w + 1) by field_simp; ring,
    show 2 - 2 * (w - 1) / (w + 1) = 4 / (w + 1) by field_simp; ring]
  field_simp

theorem localCoordAtOne_two_add_div_two_sub {ζ : ℂ} (h : ζ ≠ 2) : localCoordAtOne ((2 + ζ) / (2 - ζ)) = ζ := by
  have h2 : 2 - ζ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  unfold localCoordAtOne
  rw [show (2 + ζ) / (2 - ζ) - 1 = 2 * ζ / (2 - ζ) by field_simp; ring,
    show (2 + ζ) / (2 - ζ) + 1 = 4 / (2 - ζ) by field_simp; ring]
  field_simp; ring

theorem eq_of_localCoordAtOne_eq {u v : ℂ} (h : localCoordAtOne u = localCoordAtOne v) (h0 : localCoordAtOne u ≠ 0) : u = v := by
  have hu : u + 1 ≠ 0 := fun e => h0 (by simp [localCoordAtOne, e])
  have hv : v + 1 ≠ 0 := fun e => h0 (by rw [h]; simp [localCoordAtOne, e])
  rw [← two_add_div_two_sub_localCoordAtOne hu, ← two_add_div_two_sub_localCoordAtOne hv, h]

theorem expNegDepth_sq_ne_zero : ((g.expNegDepth : ℂ)) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (expNegDepth_pos g).ne')

theorem horizontalNegBaseCoord_eq_of_conj_eq {ζ X : ℂ} (hX : X ≠ 0) (hX2 : X ≠ 2) (hζ : conj ζ = -(g.expNegDepth : ℂ) ^ 2 / X) :
    g.horizontalNegBaseCoord ζ = (2 + X) / (2 - X) := by
  have hq := expNegDepth_sq_ne_zero g
  have h2 : 2 - X ≠ 0 := sub_ne_zero.mpr (Ne.symm hX2)
  unfold GluingData.horizontalNegBaseCoord
  rw [hζ, show 2 * (-(g.expNegDepth : ℂ) ^ 2 / X) - (g.expNegDepth : ℂ) ^ 2 = -(g.expNegDepth : ℂ) ^ 2 * (2 + X) / X by
      field_simp; ring,
    show 2 * (-(g.expNegDepth : ℂ) ^ 2 / X) + (g.expNegDepth : ℂ) ^ 2 = -(g.expNegDepth : ℂ) ^ 2 * (2 - X) / X by field_simp; ring]
  rw [div_div_div_cancel_right₀ hX, mul_div_mul_left _ _ (neg_ne_zero.mpr hq)]

theorem conj_expNegDepth_sq : conj ((g.expNegDepth : ℂ) ^ 2) = (g.expNegDepth : ℂ) ^ 2 := by simp [map_pow, Complex.conj_ofReal]

theorem horizontalNegBaseCoord_ne_zero_and_ne_one {ζ : ℂ} (h1 : 2 * ζ ≠ (g.expNegDepth : ℂ) ^ 2) (h2 : 2 * ζ ≠ -(g.expNegDepth : ℂ) ^ 2) :
    2 * conj ζ + (g.expNegDepth : ℂ) ^ 2 ≠ 0 ∧ g.horizontalNegBaseCoord ζ ≠ 0 ∧ g.horizontalNegBaseCoord ζ ≠ 1 := by
  have hq := expNegDepth_sq_ne_zero g
  have hd : 2 * conj ζ + (g.expNegDepth : ℂ) ^ 2 ≠ 0 := by
    intro e
    apply h2
    have := congrArg conj e
    simp only [map_add, map_mul, conj_conj, conj_expNegDepth_sq, map_ofNat, map_zero] at this
    linear_combination this
  refine ⟨hd, ?_, ?_⟩
  · unfold GluingData.horizontalNegBaseCoord
    rw [div_ne_zero_iff]
    refine ⟨fun e => h1 ?_, hd⟩
    have := congrArg conj e
    simp only [map_sub, map_mul, conj_conj, conj_expNegDepth_sq, map_ofNat, map_zero] at this
    linear_combination this
  · unfold GluingData.horizontalNegBaseCoord
    rw [Ne, div_eq_one_iff_eq hd]
    intro e
    exact hq (by linear_combination -e / 2)

theorem localCoordAtOne_horizontalNegBaseCoord {ζ : ℂ} (h0 : ζ ≠ 0) (hd : 2 * conj ζ + (g.expNegDepth : ℂ) ^ 2 ≠ 0) :
    localCoordAtOne (g.horizontalNegBaseCoord ζ) = -(g.expNegDepth : ℂ) ^ 2 / conj ζ := by
  have hc : conj ζ ≠ 0 := by simpa using h0
  unfold localCoordAtOne GluingData.horizontalNegBaseCoord
  rw [show (2 * conj ζ - (g.expNegDepth : ℂ) ^ 2) / (2 * conj ζ + (g.expNegDepth : ℂ) ^ 2) - 1 =
      -2 * (g.expNegDepth : ℂ) ^ 2 / (2 * conj ζ + (g.expNegDepth : ℂ) ^ 2) by field_simp; ring,
    show (2 * conj ζ - (g.expNegDepth : ℂ) ^ 2) / (2 * conj ζ + (g.expNegDepth : ℂ) ^ 2) + 1 =
      4 * conj ζ / (2 * conj ζ + (g.expNegDepth : ℂ) ^ 2) by field_simp; ring]
  field_simp; ring

theorem scaledLogNorm_eq (z : ℂ) : g.scaledLogNorm z = Real.log ‖z‖ / (g.depth / 1000) := rfl

theorem scaledLogNorm_exp (z : ℂ) : g.scaledLogNorm (exp z) = z.re / (g.depth / 1000) := by
  rw [scaledLogNorm_eq, Complex.norm_exp, Real.log_exp]

theorem scaledLogNorm_mul_exp_mul_I (z : ℂ) (x : ℝ) : g.scaledLogNorm (z * exp (x * I)) = g.scaledLogNorm z :=
  scaledLogNorm_eq_of_norm_eq g (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])

theorem scaledLogNorm_conj (z : ℂ) : g.scaledLogNorm (conj z) = g.scaledLogNorm z := scaledLogNorm_eq_of_norm_eq g (by simp)

theorem scaledLogNorm_neg_expNegDepth_sq_div (hL : g.depth ≠ 0) {c : ℂ} (hc : c ≠ 0) : g.scaledLogNorm (-(g.expNegDepth : ℂ) ^ 2 / c) = -2000 - g.scaledLogNorm c := by
  rw [scaledLogNorm_eq, scaledLogNorm_eq, norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (expNegDepth_pos g), Real.log_div (by positivity [expNegDepth_pos g]) (norm_ne_zero_iff.mpr hc),
    Real.log_pow, GluingData.expNegDepth, Real.log_exp]
  field_simp; ring

theorem exp_neg_mul_depth_le_one_div_ten {c : ℝ} (hc : 1 / 2 ≤ c) (hL : 100000 ≤ g.depth) : Real.exp (-(c * g.depth)) ≤ 1 / 10 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  nlinarith [Real.add_one_le_exp (c * g.depth)]

theorem norm_le_exp_of_scaledLogNorm_le (hL : 0 < g.depth) {X : ℂ} (h0 : X ≠ 0) (h : g.scaledLogNorm X ≤ -1001) :
    ‖X‖ ≤ Real.exp (-(1001 / 1000 * g.depth)) := by
  have : Real.log ‖X‖ ≤ -(1001 / 1000 * g.depth) := by
    rw [scaledLogNorm_eq, div_le_iff₀ (by positivity)] at h; linarith
  exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr h0)).mp this

theorem norm_neg_expNegDepth_sq_div_conj_le (hL : 100000 ≤ g.depth) {X : ℂ} (h : -1001 < g.scaledLogNorm X) :
    ‖-(g.expNegDepth : ℂ) ^ 2 / conj X‖ ≤ 1 / 10 := by
  by_cases h0 : X = 0
  · simp [h0]
  have hX : 0 < ‖X‖ := norm_pos_iff.mpr h0
  have hlog : -(1001 / 1000 * g.depth) < Real.log ‖X‖ := by
    rw [scaledLogNorm_eq, lt_div_iff₀ (by positivity)] at h; linarith
  have hX' : Real.exp (-(1001 / 1000 * g.depth)) < ‖X‖ := by
    rw [← Real.exp_log hX]; exact Real.exp_lt_exp.mpr hlog
  have e : g.expNegDepth ^ 2 = Real.exp (-(999 / 1000 * g.depth)) * Real.exp (-(1001 / 1000 * g.depth)) := by
    rw [GluingData.expNegDepth, ← Real.exp_add, sq, ← Real.exp_add]; congr 1; ring
  have hs := exp_neg_mul_depth_le_one_div_ten g (c := 999 / 1000) (by norm_num) hL
  rw [norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (expNegDepth_pos g),
    Complex.norm_conj, div_le_iff₀ hX, e]
  have := Real.exp_pos (-(999 / 1000 * g.depth))
  nlinarith

theorem norm_log_div_lt_one_of_norm_le {ζ : ℂ} (h : ‖ζ‖ ≤ 1 / 10) :
    ‖log ((2 + ζ) / (2 - ζ))‖ < 1 ∧ exp (log ((2 + ζ) / (2 - ζ))) = (2 + ζ) / (2 - ζ) := by
  have hn : (1 : ℝ) ≤ ‖2 - ζ‖ := by
    have := norm_sub_norm_le (2 : ℂ) ζ
    norm_num at this; linarith
  have h2 : 2 - ζ ≠ 0 := by intro e; rw [e, norm_zero] at hn; norm_num at hn
  have h2' : 2 + ζ ≠ 0 := by
    intro e
    have : ζ = -2 := by linear_combination e
    rw [this] at h; norm_num at h
  refine ⟨?_, Complex.exp_log (div_ne_zero h2' h2)⟩
  have e : (2 + ζ) / (2 - ζ) = 1 + 2 * ζ / (2 - ζ) := by field_simp; ring
  have hu : ‖2 * ζ / (2 - ζ)‖ ≤ 1 / 5 := by
    rw [norm_div, norm_mul, div_le_iff₀ (by linarith)]
    norm_num; nlinarith
  rw [e]
  have := Complex.norm_log_one_add_half_le_self (hu.trans (by norm_num))
  linarith

end MonopoleEquations.ScaledLogNormIdentities
