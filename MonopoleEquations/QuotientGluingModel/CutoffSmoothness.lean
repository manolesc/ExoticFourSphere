import MonopoleEquations.QuotientGluingModel.CutoffOneSubFormulas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
open scoped ContDiff Topology ComplexConjugate
open Set Complex FourManifoldQuotient FourManifoldQuotient.CutoffNearOne Filter
noncomputable section
namespace MonopoleEquations.CutoffProfile
open MonopoleEquations.BubbleGluing

lemma contDiffAt_cutoffOneSub (w : ℂ) (hw : w ≠ 0) : ContDiffAt ℝ ∞ cutoffOneSubAtThreePoints w := by
  have e : cutoffOneSubAtThreePoints = fun v => normalizationNumerator v / normalizationDenominator v := funext cutoffOneSub_eq_div
  rw [e]
  have hn : ‖w‖ ^ 2 ≠ 0 := by positivity
  have hs : ContDiffAt ℝ ∞ (fun v : ℂ => ‖v‖ ^ 2) w := (contDiff_norm_sq ℝ).contDiffAt
  have hA : ContDiffAt ℝ ∞ cutoffVanishingAtInfinity w := by
    unfold cutoffVanishingAtInfinity
    exact contDiffAt_const.sub (contDiff_smoothCutoff.contDiffAt.comp w
      (contDiffAt_const.div (contDiffAt_const.mul hs) (by unfold cutoffRadius; positivity)))
  have hB : ContDiffAt ℝ ∞ cutoffVanishingAtZero w := by
    unfold cutoffVanishingAtZero
    exact contDiffAt_const.sub (contDiff_smoothCutoff.contDiffAt.comp w (hs.div_const _))
  have hC : ContDiffAt ℝ ∞ cutoffSupportedNearOne w := by
    unfold cutoffSupportedNearOne
    exact contDiff_smoothCutoff.contDiffAt.comp w
      ((((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt).div_const _)
  have hN : ContDiffAt ℝ ∞ normalizationNumerator w := (contDiffAt_ofReal_comp hA).sub ((contDiffAt_ofReal_comp hB).mul contDiffAt_id)
  have hD : ContDiffAt ℝ ∞ normalizationDenominator w :=
    contDiffAt_const.sub ((((contDiffAt_ofReal_comp hC).mul (contDiffAt_const.sub contDiffAt_id))).div_const _)
  exact hN.mul (hD.inv (normalizationDenominator_ne_zero w))

lemma contDiff_smoothRamp : ContDiff ℝ ∞ smoothRampFromFour := by
  unfold smoothRampFromFour
  exact contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

lemma smoothRamp_eq_zero_of_le (s : ℝ) (h : s ≤ 4) : smoothRampFromFour s = 0 := by
  unfold smoothRampFromFour; rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

lemma smoothRamp_eq_self_of_le (s : ℝ) (h : 5 ≤ s) : smoothRampFromFour s = s := by
  unfold smoothRampFromFour; rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

lemma smoothRamp_nonneg_and_le_max (s : ℝ) : 0 ≤ smoothRampFromFour s ∧ smoothRampFromFour s ≤ max s 0 := by
  rcases le_or_gt s 4 with h | h
  · rw [smoothRamp_eq_zero_of_le s h]; exact ⟨le_rfl, le_max_right _ _⟩
  · have a := Real.smoothTransition.nonneg (s - 4)
    have b := Real.smoothTransition.le_one (s - 4)
    unfold smoothRampFromFour
    refine ⟨by nlinarith, le_trans ?_ (le_max_left _ _)⟩
    nlinarith

lemma logNorm_nonneg (z : ℂ) (h : z = 0 ∨ 1 ≤ ‖z‖) : 0 ≤ logNorm z := by
  unfold logNorm
  rcases h with h | h
  · simp [h]
  · exact Real.log_nonneg h

lemma contDiffAt_smoothRamp_neg_logNorm_comp (F : ℂ → ℂ) (f : ℂ)
    (h : (F f ≠ 0 ∧ ContDiffAt ℝ ∞ F f) ∨ ∀ᶠ v in 𝓝 f, 0 ≤ logNorm (F v)) :
    ContDiffAt ℝ ∞ (fun v => smoothRampFromFour (-logNorm (F v))) f := by
  rcases h with ⟨h0, hF⟩ | h
  · have hn : ContDiffAt ℝ ∞ (fun v => ‖F v‖) f := hF.norm ℝ h0
    have hl : ContDiffAt ℝ ∞ (fun v => logNorm (F v)) f := by
      show ContDiffAt ℝ ∞ (fun v => Real.log ‖F v‖) f
      exact (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 h0)).comp f hn
    exact contDiff_smoothRamp.contDiffAt.comp f hl.neg
  · have : (fun v => smoothRampFromFour (-logNorm (F v))) =ᶠ[𝓝 f] fun _ => 0 := by
      filter_upwards [h] with v hv
      exact smoothRamp_eq_zero_of_le _ (by linarith)
    exact contDiffAt_const.congr_of_eventuallyEq this

lemma contDiffAt_smoothRamp_neg_logNorm_localCoordAtOne (f : ℂ) (hf1 : f ≠ 1) : ContDiffAt ℝ ∞ (fun v => smoothRampFromFour (-logNorm (localCoordAtOne v))) f := by
  apply contDiffAt_smoothRamp_neg_logNorm_comp
  by_cases h : f + 1 = 0
  · right
    filter_upwards [Metric.ball_mem_nhds f (show (0 : ℝ) < 1 / 2 by norm_num)] with v hv
    apply logNorm_nonneg
    rcases eq_or_ne (v + 1) 0 with h' | h'
    · left; simp [localCoordAtOne, h']
    · right
      have hf : f = -1 := by linear_combination h
      rw [Metric.mem_ball, dist_eq_norm, hf, sub_neg_eq_add] at hv
      have := one_sub_norm_le_norm_sub_one (v + 1)
      rw [show v + 1 - 1 = v - 1 + 1 by ring] at this
      have hv1 : 3 / 2 ≤ ‖v - 1‖ := by
        have := norm_sub_norm_le (2 : ℂ) (v + 1)
        rw [show (2 : ℂ) - (v + 1) = -(v - 1) by ring, norm_neg] at this
        norm_num at this; linarith
      rw [localCoordAtOne, norm_div, norm_mul, le_div_iff₀ (norm_pos_iff.2 h')]
      simp only [Complex.norm_ofNat]; nlinarith
  · left
    refine ⟨?_, contDiffAt_localCoordAtOne f h⟩
    unfold localCoordAtOne
    exact div_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.2 hf1)) h

lemma contDiffAt_smoothRamp_neg_logNorm_transitionAtZero (f : ℂ) (hf0 : f ≠ 0) : ContDiffAt ℝ ∞ (fun v => smoothRampFromFour (-logNorm (transitionAtZero v))) f := by
  apply contDiffAt_smoothRamp_neg_logNorm_comp
  by_cases h : 2 - f = 0
  · right
    have hf : f = 2 := by linear_combination -h
    filter_upwards [Metric.ball_mem_nhds f (show (0 : ℝ) < 1 / 2 by norm_num)] with v hv
    apply logNorm_nonneg
    rcases eq_or_ne (2 - v) 0 with h' | h'
    · left; simp [transitionAtZero, h']
    · right
      rw [Metric.mem_ball, dist_eq_norm, hf] at hv
      have hv1 : 3 / 2 ≤ ‖v‖ := by
        have := norm_sub_norm_le (2 : ℂ) (2 - v)
        rw [show (2 : ℂ) - (2 - v) = v by ring, norm_sub_rev (2 : ℂ) v] at this
        norm_num at this; linarith
      have h2 : ‖2 - v‖ < 1 / 2 := by rw [norm_sub_rev]; exact hv
      rw [transitionAtZero, norm_div, norm_mul, le_div_iff₀ (norm_pos_iff.2 h')]
      simp only [Complex.norm_ofNat]; nlinarith
  · left
    refine ⟨div_ne_zero (mul_ne_zero two_ne_zero hf0) h, ?_⟩
    have : ContDiffAt ℂ ∞ transitionAtZero f := by
      unfold transitionAtZero
      exact (contDiffAt_const.mul contDiffAt_id).div (contDiffAt_const.sub contDiffAt_id) h
    exact this.restrict_scalars ℝ

lemma contDiffAt_smoothRamp_neg_logNorm_transitionAtInfinity (f : ℂ) : ContDiffAt ℝ ∞ (fun v => smoothRampFromFour (-logNorm (transitionAtInfinity v))) f := by
  apply contDiffAt_smoothRamp_neg_logNorm_comp
  by_cases h : 2 * f - 1 = 0
  · right
    filter_upwards [Metric.ball_mem_nhds f (show (0 : ℝ) < 1 / 4 by norm_num)] with v hv
    apply logNorm_nonneg
    rcases eq_or_ne (2 * v - 1) 0 with h' | h'
    · left; simp [transitionAtInfinity, h']
    · right
      rw [Metric.mem_ball, dist_eq_norm] at hv
      have e : 2 * v - 1 = 2 * (v - f) := by linear_combination h
      have h2 : ‖2 * v - 1‖ < 1 / 2 := by
        rw [e, norm_mul]; simp only [Complex.norm_ofNat]; linarith
      rw [transitionAtInfinity, norm_div, le_div_iff₀ (norm_pos_iff.2 h')]
      simp only [Complex.norm_ofNat]; linarith
  · left
    refine ⟨div_ne_zero two_ne_zero h, ?_⟩
    have : ContDiffAt ℂ ∞ transitionAtInfinity f := by
      unfold transitionAtInfinity
      exact contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id |>.sub contDiffAt_const) h
    exact this.restrict_scalars ℝ

lemma contDiffAt_neckProfiles (f : ℂ) (hf0 : f ≠ 0) (hf1 : f ≠ 1) :
    ContDiffAt ℝ ∞ neckProfileAtZero f ∧ ContDiffAt ℝ ∞ neckProfileAtInfinity f := by
  constructor
  · unfold neckProfileAtZero; exact ((contDiffAt_smoothRamp_neg_logNorm_localCoordAtOne f hf1).sub (contDiffAt_smoothRamp_neg_logNorm_transitionAtZero f hf0)).div_const _
  · unfold neckProfileAtInfinity; exact ((contDiffAt_smoothRamp_neg_logNorm_localCoordAtOne f hf1).sub (contDiffAt_smoothRamp_neg_logNorm_transitionAtInfinity f)).div_const _

end MonopoleEquations.CutoffProfile
