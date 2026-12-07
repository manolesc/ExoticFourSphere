import MonopoleEquations.QuotientGluingModel.ChartGluingInjectivity
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.ChartInjectivity
open MonopoleEquations.BubbleGluing FourManifoldQuotient.LogNormEstimates

variable (g : GluingData)

theorem hundred_le_heightUnit (hP : g.CutoffProfileProperties) : 100 ≤ g.heightUnit := by unfold GluingData.heightUnit; linarith [hP.depth_ge]

theorem scaledLogNorm_conj (z : ℂ) : g.scaledLogNorm (conj z) = g.scaledLogNorm z := by simp [GluingData.scaledLogNorm, logNorm]
theorem scaledLogNorm_neg (z : ℂ) : g.scaledLogNorm (-z) = g.scaledLogNorm z := by simp [GluingData.scaledLogNorm, logNorm]
theorem scaledLogNorm_zero : g.scaledLogNorm 0 = 0 := by simp [GluingData.scaledLogNorm, logNorm]
theorem scaledLogNorm_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : g.scaledLogNorm (a * b) = g.scaledLogNorm a + g.scaledLogNorm b := by
  simp only [GluingData.scaledLogNorm, logNorm_mul ha hb, add_div]
theorem scaledLogNorm_inv (a : ℂ) : g.scaledLogNorm a⁻¹ = -g.scaledLogNorm a := by simp [GluingData.scaledLogNorm, logNorm, neg_div]

theorem expNegDepth_pos : 0 < g.expNegDepth := Real.exp_pos _
theorem ofReal_expNegDepth_ne_zero : (g.expNegDepth : ℂ) ≠ 0 := by exact_mod_cast (expNegDepth_pos g).ne'

theorem logNorm_expNegDepth : logNorm (g.expNegDepth : ℂ) = -g.depth := by
  rw [logNorm, GluingData.expNegDepth, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.log_exp]

theorem scaledLogNorm_expNegDepth (hP : g.CutoffProfileProperties) : g.scaledLogNorm (g.expNegDepth : ℂ) = -1000 := by
  have : g.depth ≠ 0 := by linarith [hP.depth_ge]
  rw [GluingData.scaledLogNorm, logNorm_expNegDepth, GluingData.heightUnit]; field_simp

theorem logNorm_lt_mul_of_scaledLogNorm_lt (hP : g.CutoffProfileProperties) {z : ℂ} {c : ℝ} (h : g.scaledLogNorm z < c) (hc : c ≤ 0) : logNorm z < c * 100 := by
  have h1 := hundred_le_heightUnit g hP
  have h2 : logNorm z < c * g.heightUnit := by
    rw [GluingData.scaledLogNorm, div_lt_iff₀ (by linarith)] at h; exact h
  nlinarith

theorem mul_le_logNorm_of_lt_scaledLogNorm (hP : g.CutoffProfileProperties) {z : ℂ} {c : ℝ} (h : c < g.scaledLogNorm z) (hc : 0 ≤ c) : c * 100 ≤ logNorm z := by
  have h1 := hundred_le_heightUnit g hP
  have h2 : c * g.heightUnit < logNorm z := by
    rw [GluingData.scaledLogNorm, lt_div_iff₀ (by linarith)] at h; exact h
  nlinarith

theorem ne_zero_and_norm_lt_of_logNorm_lt {z : ℂ} (h : logNorm z < -10) : z ≠ 0 ∧ ‖z‖ < 1 / 11 := by
  have hz : z ≠ 0 := by rintro rfl; simp [logNorm] at h; linarith
  refine ⟨hz, ?_⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : ‖z‖ < Real.exp (-10) := (Real.log_lt_iff_lt_exp hn).1 h
  have h2 : Real.exp (-10) ≤ 1 / 11 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num; linarith [Real.add_one_le_exp (10 : ℝ)]
  linarith

theorem three_lt_norm_of_two_lt_logNorm {z : ℂ} (h : 2 < logNorm z) : 3 < ‖z‖ := by
  have hz : z ≠ 0 := by rintro rfl; simp [logNorm] at h; linarith
  have hn := norm_pos_iff.2 hz
  have := (Real.lt_log_iff_exp_lt hn).1 h
  linarith [Real.add_one_le_exp (2 : ℝ)]

theorem logNorm_localCoordAtOne_nonneg_of_three_le_norm {w : ℂ} (h : 3 ≤ ‖w‖) : 0 ≤ logNorm (localCoordAtOne w) := by
  have h2 : ‖w‖ - 1 ≤ ‖w - 1‖ := by simpa using norm_sub_norm_le w 1
  have h3 : ‖w‖ - 1 ≤ ‖w + 1‖ := by simpa using norm_sub_norm_le w (-1)
  have h1 : ‖w + 1‖ ≤ ‖w‖ + 1 := by simpa using norm_add_le w 1
  have hw1 : 0 < ‖w + 1‖ := by linarith
  have : 1 ≤ ‖localCoordAtOne w‖ := by
    unfold localCoordAtOne
    rw [norm_div, norm_mul, le_div_iff₀ hw1]
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this]; linarith
  exact Real.log_nonneg this

theorem abs_logNorm_lt_one_of_norm_sub_one_lt {w : ℂ} (h : ‖w - 1‖ < 1 / 4) : |logNorm w| < 1 := by
  obtain ⟨h1, h2⟩ := one_sub_lt_norm_and_norm_lt_one_add h
  have hp : 0 < ‖w‖ := by linarith
  have a1 := Real.log_le_sub_one_of_pos hp
  have a2 := Real.one_sub_inv_le_log_of_pos hp
  have : ‖w‖⁻¹ < 4 / 3 := by
    rw [inv_lt_comm₀ hp (by norm_num)]; norm_num; linarith
  unfold logNorm; rw [abs_lt]; constructor <;> linarith

theorem norm_log_lt_one_of_norm_sub_one_lt {w : ℂ} (h : ‖w - 1‖ < 1 / 4) : ‖Complex.log w‖ < 1 := by
  have := Complex.norm_log_one_add_half_le_self (z := w - 1) (by linarith)
  rw [show 1 + (w - 1) = w by ring] at this
  linarith

theorem areaTwist_areaCoord_eq_zero_of_abs_lt_one {s : ℝ} (h : |s| < 1) : g.twists.areaTwist (g.areaCoord s) = 0 :=
  g.twists.areaTwist_eq_zero _ (g.abs_areaCoord_le_of_abs_le_one s h.le)

theorem add_one_ne_zero_of_localCoordAtOne_ne_zero {w : ℂ} (h : localCoordAtOne w ≠ 0) : w + 1 ≠ 0 := by
  intro e; apply h; simp [localCoordAtOne, e]

theorem localCoordAtOne_inj {w w' : ℂ} (h : localCoordAtOne w = localCoordAtOne w') (hw : w + 1 ≠ 0) (hw' : w' + 1 ≠ 0) : w = w' := by
  unfold localCoordAtOne at h; rw [div_eq_div_iff hw hw'] at h; linear_combination h / 4

theorem localCoordAtOne_horizontalNegBaseCoord {ζ : ℂ} (h0 : ζ ≠ 0) (h1 : 2 * conj ζ + (g.expNegDepth : ℂ) ^ 2 ≠ 0) :
    localCoordAtOne (g.horizontalNegBaseCoord ζ) = -(g.expNegDepth : ℂ) ^ 2 / conj ζ := by
  have hc : conj ζ ≠ 0 := by simpa using h0
  have e1 : g.horizontalNegBaseCoord ζ - 1 = -2 * (g.expNegDepth : ℂ) ^ 2 / (2 * conj ζ + (g.expNegDepth : ℂ) ^ 2) := by
    unfold GluingData.horizontalNegBaseCoord; field_simp; ring
  have e2 : g.horizontalNegBaseCoord ζ + 1 = 4 * conj ζ / (2 * conj ζ + (g.expNegDepth : ℂ) ^ 2) := by
    unfold GluingData.horizontalNegBaseCoord; field_simp; ring
  unfold localCoordAtOne; rw [e1, e2]; field_simp; ring

theorem two_mul_conj_add_sq_ne_zero_of_baseCoord_ne_zero {ζ : ℂ} (h : g.horizontalNegBaseCoord ζ ≠ 0) : 2 * conj ζ + (g.expNegDepth : ℂ) ^ 2 ≠ 0 := by
  intro e; apply h; unfold GluingData.horizontalNegBaseCoord; rw [e, div_zero]

theorem horizontalNegBaseCoord_zero : g.horizontalNegBaseCoord 0 = -1 := by
  have := ofReal_expNegDepth_ne_zero g
  unfold GluingData.horizontalNegBaseCoord; simp; field_simp

theorem horizontalNegBaseCoord_inj {ζ ζ' : ℂ} (h : g.horizontalNegBaseCoord ζ = g.horizontalNegBaseCoord ζ') (h0 : g.horizontalNegBaseCoord ζ ≠ 0) : ζ = ζ' := by
  have d1 := two_mul_conj_add_sq_ne_zero_of_baseCoord_ne_zero g h0
  have d2 := two_mul_conj_add_sq_ne_zero_of_baseCoord_ne_zero g (h ▸ h0)
  unfold GluingData.horizontalNegBaseCoord at h; rw [div_eq_div_iff d1 d2] at h
  have hq : (4 : ℂ) * (g.expNegDepth : ℂ) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (ofReal_expNegDepth_ne_zero g))
  have : conj ζ = conj ζ' := by
    have e : 4 * (g.expNegDepth : ℂ) ^ 2 * (conj ζ - conj ζ') = 0 := by linear_combination h
    rcases mul_eq_zero.1 e with h' | h'
    · exact absurd h' hq
    · exact sub_eq_zero.1 h'
  simpa using congrArg conj this

theorem exp_sub_torusLattice (z : ℂ) (j k : ℤ) : exp (z - g.torusLattice j k) = exp (z - j * g.depth) := by
  unfold GluingData.torusLattice
  rw [show z - ((j : ℂ) * g.depth + k * (2 * π * I)) = (z - j * g.depth) - k * (2 * π * I) by ring,
    Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

theorem areaCoord_add_int_mul_depth (x : ℝ) (n : ℤ) : g.areaCoord (x + n * g.depth) = g.areaCoord x + n := by
  refine Int.induction_on n (by simp) (fun i ih => ?_) (fun i ih => ?_)
  · have := g.areaCoord_add_depth (x + ((i : ℤ) : ℝ) * g.depth)
    push_cast at ih this ⊢
    rw [show x + ((i : ℝ) + 1) * g.depth = x + i * g.depth + g.depth by ring, this, ih]; ring
  · have := g.areaCoord_add_depth (x + ((-(i : ℤ) - 1 : ℤ) : ℝ) * g.depth)
    push_cast at ih this ⊢
    rw [show x + (-(i : ℝ) - 1) * g.depth + g.depth = x + -(i : ℝ) * g.depth by ring, ih] at this
    linear_combination -this

theorem areaTwist_add_int (x : ℝ) (n : ℤ) : g.twists.areaTwist (x + n) = g.twists.areaTwist x + n := by
  refine Int.induction_on n (by simp) (fun i ih => ?_) (fun i ih => ?_)
  · have := g.twists.areaTwist_add_one (x + ((i : ℤ) : ℝ)); push_cast at ih this ⊢
    rw [← add_assoc, this, ih]; ring
  · have := g.twists.areaTwist_add_one (x + ((-(i : ℤ) - 1 : ℤ) : ℝ)); push_cast at ih this ⊢
    rw [show x + (-(i : ℝ) - 1) + 1 = x + -(i : ℝ) by ring, ih] at this
    linear_combination -this

theorem angularTwist_add_int_mul_two_pi (θ : ℝ) (n : ℤ) : g.twists.angularTwist (θ + n * (2 * π)) = g.twists.angularTwist θ + n := by
  refine Int.induction_on n (by simp) (fun i ih => ?_) (fun i ih => ?_)
  · have := g.twists.angularTwist_add_two_pi (θ + ((i : ℤ) : ℝ) * (2 * π)); push_cast at ih this ⊢
    rw [show θ + ((i : ℝ) + 1) * (2 * π) = θ + i * (2 * π) + 2 * π by ring, this, ih]; ring
  · have := g.twists.angularTwist_add_two_pi (θ + ((-(i : ℤ) - 1 : ℤ) : ℝ) * (2 * π)); push_cast at ih this ⊢
    rw [show θ + (-(i : ℝ) - 1) * (2 * π) + 2 * π = θ + -(i : ℝ) * (2 * π) by ring, ih] at this
    linear_combination -this

theorem exp_pi_mul_add_int_mul_I (β : ℝ) (n : ℤ) :
    exp (π * ((β + n : ℝ) : ℂ) * I) = (-1) ^ n * exp (π * (β : ℂ) * I) := by
  rw [show (π : ℂ) * ((β + n : ℝ) : ℂ) * I = π * (β : ℂ) * I + n * (π * I) by push_cast; ring,
    Complex.exp_add, mul_comm, Complex.exp_int_mul, Complex.exp_pi_mul_I]

end MonopoleEquations.ChartInjectivity
