import MonopoleEquations.QuotientGluingModel.TransitionMapNormBounds
import Mathlib.Analysis.Complex.ExponentialBounds
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeighborTubeCompatibility
open MonopoleEquations.BubbleGluing

structure StandingAssumptions (g : GluingData) : Prop where
  cutoff_profile : g.CutoffProfileProperties
  from_normalized : g.FromNormalizedProperties
  tube_atlas : TubeAtlas g.params
  basic_cutoff : BasicCutoffProperties

variable {g : GluingData}

lemma exp_five_lt : Real.exp 5 < 200 := by
  have h : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  have := Real.exp_one_lt_d9
  calc Real.exp 1 ^ 5 < (2.7182818286 : ℝ) ^ 5 :=
        pow_lt_pow_left₀ this (Real.exp_pos 1).le (by norm_num)
    _ < 200 := by norm_num

lemma lt_exp_neg_five : (1 : ℝ) / 200 < Real.exp (-5) := by
  rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 5) exp_five_lt

namespace StandingAssumptions
variable (E : StandingAssumptions g)
include E
lemma depth_pos : 0 < g.depth := by linarith [E.cutoff_profile.depth_ge]
lemma cutoffRadius_pos : 0 < g.params.cutoffRadius := E.cutoff_profile.tubeRadius_bounds.2.1
lemma cutoffRadius_lt : g.params.cutoffRadius < 1 / 1000 := E.cutoff_profile.tubeRadius_bounds.2.2.1
lemma tubeRadius_pos : 0 < tubeRadius g.params := Real.exp_pos _
lemma tubeRadius_lt_cutoffRadius_pow_four : tubeRadius g.params < g.params.cutoffRadius ^ 4 / 1000 := E.cutoff_profile.tubeRadius_bounds.1
lemma exp_neg_depth_div_lt_tubeRadius : Real.exp (-g.depth / 1000) < tubeRadius g.params := E.cutoff_profile.tubeRadius_bounds.2.2.2
lemma tubeRadius_lt_inv_ten_pow_twelve : tubeRadius g.params < 1 / 10 ^ 12 := by
  have h1 := E.tubeRadius_lt_cutoffRadius_pow_four; have h2 := E.cutoffRadius_pos; have h3 := E.cutoffRadius_lt
  have : g.params.cutoffRadius ^ 4 < (1 / 1000) ^ 4 := pow_lt_pow_left₀ h3 h2.le (by norm_num)
  linarith
lemma exp_neg_depth_div_lt_cutoffRadius : Real.exp (-g.depth / 4000) < g.params.cutoffRadius := by
  have h1 := E.tubeRadius_lt_cutoffRadius_pow_four; have h2 := E.cutoffRadius_pos; have h4 := E.exp_neg_depth_div_lt_tubeRadius
  have h5 : Real.exp (-g.depth / 4000) ^ 4 = Real.exp (-g.depth / 1000) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h6 : g.params.cutoffRadius ^ 4 / 1000 ≤ g.params.cutoffRadius ^ 4 := by
    have := pow_pos h2 4; linarith
  exact lt_of_pow_lt_pow_left₀ 4 h2.le (by rw [h5]; linarith)
lemma scaledLogNorm_eq (z : ℂ) : g.scaledLogNorm z = 1000 * logNorm z / g.depth := by
  unfold GluingData.scaledLogNorm GluingData.heightUnit; have := E.depth_pos; field_simp
end StandingAssumptions

lemma logNorm_expNegDepth : logNorm (g.expNegDepth : ℂ) = -g.depth := by unfold GluingData.expNegDepth; exact logNorm_ofReal_exp _
lemma logNorm_expNegTwoThirdsDepth : logNorm (g.expNegTwoThirdsDepth : ℂ) = -2 * g.depth / 3 := by unfold GluingData.expNegTwoThirdsDepth; exact logNorm_ofReal_exp _
lemma expNegDepth_ne_zero : (g.expNegDepth : ℂ) ≠ 0 := by unfold GluingData.expNegDepth; exact_mod_cast (Real.exp_pos _).ne'
lemma expNegTwoThirdsDepth_ne_zero : (g.expNegTwoThirdsDepth : ℂ) ≠ 0 := by unfold GluingData.expNegTwoThirdsDepth; exact_mod_cast (Real.exp_pos _).ne'
lemma ofReal_exp_ne_zero (x : ℝ) : ((Real.exp x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
lemma logNorm_mul_ofReal_exp {z : ℂ} (hz : z ≠ 0) (x : ℝ) : logNorm (z * ((Real.exp x : ℝ) : ℂ)) = logNorm z + x := by
  rw [logNorm_mul hz (ofReal_exp_ne_zero x), logNorm_ofReal_exp]
lemma norm_exp_neg_mul_I (x : ℝ) : ‖exp (-(x : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_exp]; simp
lemma exp_neg_mul_I_ne_zero (x : ℝ) : exp (-(x : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _

namespace StandingAssumptions
variable (E : StandingAssumptions g)
include E
lemma smoothRamp_neg_logNorm {z : ℂ} (hz : z ≠ 0) (h : ‖z‖ < 1 / 200) : smoothRampFromFour (-logNorm z) = -logNorm z := by
  apply E.cutoff_profile.smoothRamp_eq_self_of_le
  have := logNorm_lt_of_norm_lt_exp hz (lt_trans h lt_exp_neg_five); linarith
lemma smoothRamp_neg_logNorm_eq_zero_of_one_le_norm {z : ℂ} (h : 1 ≤ ‖z‖) : smoothRampFromFour (-logNorm z) = 0 := by
  apply E.cutoff_profile.smoothRamp_eq_zero_of_le; have := logNorm_nonneg_of_one_le_norm h; linarith
lemma neckProfiles_eq_of_norm_transitionAtInfinity_lt {f : ℂ} (h0 : transitionAtInfinity f ≠ 0) (h : ‖transitionAtInfinity f‖ < 1 / 200) : neckProfileAtZero f = 0 ∧ neckProfileAtInfinity f = logNorm (transitionAtInfinity f) / 4 := by
  have hf := norm_bounds_of_three_le_norm (three_le_norm_of_norm_transitionAtInfinity_lt h0 (by linarith))
  unfold neckProfileAtZero neckProfileAtInfinity
  rw [E.smoothRamp_neg_logNorm_eq_zero_of_one_le_norm hf.1, E.smoothRamp_neg_logNorm_eq_zero_of_one_le_norm hf.2.1, E.smoothRamp_neg_logNorm h0 h]; constructor <;> ring
lemma neckProfiles_eq_of_norm_transitionAtZero_lt {f : ℂ} (h0 : transitionAtZero f ≠ 0) (h : ‖transitionAtZero f‖ < 1 / 200) : neckProfileAtZero f = logNorm (transitionAtZero f) / 4 ∧ neckProfileAtInfinity f = 0 := by
  have hf := norm_bounds_of_norm_le_quarter (le_trans (norm_le_of_norm_transitionAtZero_lt h0 (by linarith)) (by norm_num))
  unfold neckProfileAtZero neckProfileAtInfinity
  rw [E.smoothRamp_neg_logNorm_eq_zero_of_one_le_norm hf.1, E.smoothRamp_neg_logNorm_eq_zero_of_one_le_norm hf.2.1, E.smoothRamp_neg_logNorm h0 h]; constructor <;> ring
lemma localCoordAtOne_ne_zero_of_norm_sub_one_lt {f : ℂ} (hf : f ≠ 1) (h : ‖f - 1‖ < 1 / 1000) : localCoordAtOne f ≠ 0 := by
  unfold localCoordAtOne
  have h1 : f - 1 ≠ 0 := sub_ne_zero.mpr hf
  have h2 : f + 1 ≠ 0 := by
    intro e; rw [show f - 1 = -2 by linear_combination e] at h; norm_num at h
  exact div_ne_zero (mul_ne_zero two_ne_zero h1) h2
lemma neckProfiles_eq_of_norm_sub_one_lt {f : ℂ} (hf : f ≠ 1) (h : ‖f - 1‖ < g.params.cutoffRadius) :
    neckProfileAtZero f = -logNorm (localCoordAtOne f) / 4 ∧ neckProfileAtInfinity f = -logNorm (localCoordAtOne f) / 4 := by
  have hc := E.cutoffRadius_lt
  have h' : ‖f - 1‖ < 1 / 1000 := by linarith
  have hn := norm_bounds_of_norm_sub_one_lt h'
  have hX : ‖localCoordAtOne f‖ < 1 / 200 := by linarith [hn.1]
  unfold neckProfileAtZero neckProfileAtInfinity
  rw [E.smoothRamp_neg_logNorm_eq_zero_of_one_le_norm hn.2.1, E.smoothRamp_neg_logNorm_eq_zero_of_one_le_norm hn.2.2, E.smoothRamp_neg_logNorm (E.localCoordAtOne_ne_zero_of_norm_sub_one_lt hf h') hX]; constructor <;> ring
end StandingAssumptions

lemma fromNormalized_vertical (p : ComplexTwoSpace) : g.fromNormalized .vertical p = (p.1 * (Real.exp (-g.depth / 2 - neckProfileAtZero p.2) : ℝ), p.2) := rfl
lemma fromNormalized_verticalDeck (p : ComplexTwoSpace) : g.fromNormalized .verticalDeck p = (p.1 * (Real.exp (-g.depth / 2 - neckProfileAtZero p.2) : ℝ), p.2) := rfl
lemma fromNormalized_verticalInv (p : ComplexTwoSpace) : g.fromNormalized .verticalInv p = (p.1 * (Real.exp (-g.depth / 2 - neckProfileAtZero p.2) : ℝ), p.2) := rfl
lemma fromNormalized_verticalInvDeck (p : ComplexTwoSpace) : g.fromNormalized .verticalInvDeck p = (p.1 * (Real.exp (-g.depth / 2 - neckProfileAtInfinity p.2) : ℝ), p.2) := rfl
lemma fromNormalized_horizontal (p : ComplexTwoSpace) : g.fromNormalized .horizontal p = (p.1 * g.expNegDepth, p.2) := rfl
lemma fromNormalized_horizontalNegDeck (p : ComplexTwoSpace) : g.fromNormalized .horizontalNegDeck p = (p.1 * g.expNegDepth, p.2) := rfl
lemma fromNormalized_horizontalDeck (p : ComplexTwoSpace) : g.fromNormalized .horizontalDeck p = (p.1 * g.expNegDepth ^ 3 / cutoffOneSubAtThreePoints p.2, p.2) := rfl

lemma logNorm_mul_exp_neckProfileAtZero {p : ComplexTwoSpace} (hp : p.1 ≠ 0) : logNorm (p.1 * ((Real.exp (-g.depth / 2 - neckProfileAtZero p.2) : ℝ) : ℂ)) =
    logNorm p.1 - g.depth / 2 - neckProfileAtZero p.2 := by rw [logNorm_mul_ofReal_exp hp]; ring
lemma logNorm_mul_exp_neckProfileAtInfinity {p : ComplexTwoSpace} (hp : p.1 ≠ 0) : logNorm (p.1 * ((Real.exp (-g.depth / 2 - neckProfileAtInfinity p.2) : ℝ) : ℂ)) =
    logNorm p.1 - g.depth / 2 - neckProfileAtInfinity p.2 := by rw [logNorm_mul_ofReal_exp hp]; ring
lemma logNorm_mul_expNegDepth {p : ComplexTwoSpace} (hp : p.1 ≠ 0) : logNorm (p.1 * (g.expNegDepth : ℂ)) = logNorm p.1 - g.depth := by
  rw [logNorm_mul hp expNegDepth_ne_zero, logNorm_expNegDepth]; ring
lemma logNorm_mul_expNegDepth_pow_three_div_cutoffOneSub (E : StandingAssumptions g) {p : ComplexTwoSpace} (hp : p.1 ≠ 0) (h0 : p.2 ≠ 0) (h1 : p.2 ≠ 1) :
    logNorm (p.1 * (g.expNegDepth : ℂ) ^ 3 / cutoffOneSubAtThreePoints p.2) = logNorm p.1 - 3 * g.depth - logNorm (cutoffOneSubAtThreePoints p.2) := by
  rw [logNorm_div (mul_ne_zero hp (pow_ne_zero 3 expNegDepth_ne_zero)) (E.cutoff_profile.cutoffOneSub_ne_zero _ h0 h1), logNorm_mul hp (pow_ne_zero 3 expNegDepth_ne_zero)]
  unfold logNorm; rw [norm_pow, Real.log_pow]; rw [show Real.log ‖(g.expNegDepth : ℂ)‖ = -g.depth from logNorm_expNegDepth]
  push_cast; ring
lemma logNorm_fst_fromNormalized_horizontalNeg_and_norm_snd (E : StandingAssumptions g) {p : ComplexTwoSpace} (hp : p.1 ≠ 0) (h0 : p.2 ≠ 0) (h1 : p.2 ≠ 1) :
    logNorm (g.fromNormalized .horizontalNeg p).1 = logNorm p.1 - g.depth + logNorm (cutoffOneSubAtThreePoints p.2⁻¹) ∧ ‖(g.fromNormalized .horizontalNeg p).2‖ = ‖p.2‖ ∧
    ((g.fromNormalized .horizontalNeg p).2 ≠ 0) := by
  have hpp : cutoffOneSubAtThreePoints p.2⁻¹ ≠ 0 := E.cutoff_profile.cutoffOneSub_ne_zero _ (inv_ne_zero h0) (by intro e; exact h1 (inv_eq_one.mp e))
  refine ⟨?_, ?_, ?_⟩
  · show logNorm (p.1 * g.expNegDepth * cutoffOneSubAtThreePoints p.2⁻¹ * exp (-(g.twists.radialTwist (logNorm p.2) / 2 : ℝ) * I)) = _
    rw [logNorm_mul (mul_ne_zero (mul_ne_zero hp expNegDepth_ne_zero) hpp) (exp_neg_mul_I_ne_zero _), logNorm_mul (mul_ne_zero hp expNegDepth_ne_zero) hpp,
      logNorm_mul hp expNegDepth_ne_zero, logNorm_expNegDepth]
    unfold logNorm; rw [norm_exp_neg_mul_I, Real.log_one]; ring
  · show ‖p.2 * exp (-(g.twists.radialTwist (logNorm p.2) : ℝ) * I)‖ = _
    rw [norm_mul, norm_exp_neg_mul_I, mul_one]
  · exact mul_ne_zero h0 (exp_neg_mul_I_ne_zero _)

end MonopoleEquations.NeighborTubeCompatibility
