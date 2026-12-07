import MonopoleEquations.CollarDepthCharts.BubbleGluingConstructions
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LogNormDepthFunction
open MonopoleEquations.BubbleGluing

lemma contDiff_smoothRamp (a : ℝ) : ContDiff ℝ ∞ (smoothRamp a) := by
  show ContDiff ℝ ∞ (fun s : ℝ => s * Real.smoothTransition (s - a))
  exact contDiff_id.mul ((Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_id.sub contDiff_const))

lemma smoothRamp_of_le {a s : ℝ} (h : s ≤ a) : smoothRamp a s = 0 := by
  simp [smoothRamp, Real.smoothTransition.zero_of_nonpos (by linarith : s - a ≤ 0)]

lemma smoothRamp_of_add_one_le {a s : ℝ} (h : a + 1 ≤ s) : smoothRamp a s = s := by
  simp [smoothRamp, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ s - a)]

lemma smoothRamp_nonneg {a s : ℝ} (ha : 0 ≤ a) : 0 ≤ smoothRamp a s := by
  by_cases h : s ≤ a
  · rw [smoothRamp_of_le h]
  · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)

lemma sub_sub_one_le_smoothRamp {a s : ℝ} (ha : 0 ≤ a) : s - a - 1 ≤ smoothRamp a s := by
  by_cases h : a + 1 ≤ s
  · rw [smoothRamp_of_add_one_le h]; linarith
  · have := smoothRamp_nonneg (s := s) ha; linarith

lemma smoothRamp_le_smoothRamp_of_le {a b s : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : smoothRamp b s ≤ smoothRamp a s := by
  by_cases hs : s ≤ a
  · rw [smoothRamp_of_le hs, smoothRamp_of_le (hs.trans hab)]
  · exact mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by linarith)) (by linarith)

lemma contDiffAt_logNorm {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ logNorm z := by
  show ContDiffAt ℝ ∞ (fun z : ℂ => Real.log ‖z‖) z
  exact (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hz)).comp z (contDiffAt_norm ℝ hz)

lemma contDiffAt_smoothRamp_comp {f : ℂ → ℝ} {a : ℝ} {y : ℂ} (h : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (fun w => smoothRamp a (f w)) y := (contDiff_smoothRamp a).contDiffAt.comp y h

lemma contDiffAt_smoothRamp_comp_of_eventually_le {f : ℂ → ℝ} {a : ℝ} {y : ℂ} (h : ∀ᶠ z in 𝓝 y, f z ≤ a) :
    ContDiffAt ℝ ∞ (fun w => smoothRamp a (f w)) y :=
  (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (h.mono fun _ hz => smoothRamp_of_le hz)

lemma logNorm_div_nonneg {a b : ℂ} (h : ‖b‖ ≤ ‖a‖) : 0 ≤ logNorm (a / b) := by
  unfold logNorm; rw [norm_div]
  rcases eq_or_lt_of_le (norm_nonneg b) with h0 | h0
  · rw [← h0, div_zero, Real.log_zero]
  · exact Real.log_nonneg ((one_le_div h0).2 h)

lemma contDiffAt_transitionAtZero {y : ℂ} (h : y ≠ 2) : ContDiffAt ℝ ∞ transitionAtZero y := by
  have : ContDiffAt ℂ ∞ (fun f : ℂ => 2 * f / (2 - f)) y :=
    (contDiffAt_const.mul contDiffAt_id).div (contDiffAt_const.sub contDiffAt_id) (sub_ne_zero.2 (Ne.symm h))
  exact this.restrict_scalars ℝ

lemma contDiffAt_transitionAtInfinity {y : ℂ} (h : 2 * y - 1 ≠ 0) : ContDiffAt ℝ ∞ transitionAtInfinity y := by
  have : ContDiffAt ℂ ∞ (fun f : ℂ => 2 / (2 * f - 1)) y :=
    contDiffAt_const.div ((contDiffAt_const.mul contDiffAt_id).sub contDiffAt_const) h
  exact this.restrict_scalars ℝ

lemma contDiffAt_localCoordAtOne {y : ℂ} (h : y + 1 ≠ 0) : ContDiffAt ℝ ∞ localCoordAtOne y := by
  have : ContDiffAt ℂ ∞ (fun w : ℂ => 2 * (w - 1) / (w + 1)) y :=
    (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)).div (contDiffAt_id.add contDiffAt_const) h
  exact this.restrict_scalars ℝ

def RampCompSmoothAwayZeroOne (f : ℂ → ℝ) : Prop :=
  ∀ a : ℝ, 0 ≤ a → ∀ y : ℂ, y ≠ 0 → y ≠ 1 → ContDiffAt ℝ ∞ (fun w => smoothRamp a (f w)) y

lemma norm_two : ‖(2 : ℂ)‖ = 2 := by simp

lemma rampCompSmoothAwayZeroOne_neg_logNorm_transitionAtZero : RampCompSmoothAwayZeroOne (fun w => -logNorm (transitionAtZero w)) := by
  intro a ha y h0 h1
  by_cases h2 : y = 2
  · subst h2
    apply contDiffAt_smoothRamp_comp_of_eventually_le
    filter_upwards [ball_mem_nhds (2 : ℂ) one_pos] with z hz
    rw [mem_ball, dist_eq_norm] at hz
    have h3 := norm_sub_norm_le (2 : ℂ) z
    have h4 : ‖(2 : ℂ) - z‖ ≤ ‖2 * z‖ := by
      rw [norm_sub_rev, norm_mul, norm_two]; rw [norm_sub_rev, norm_two] at h3; linarith
    have := logNorm_div_nonneg h4
    show -logNorm (2 * z / (2 - z)) ≤ a
    linarith
  · apply contDiffAt_smoothRamp_comp
    have hne : transitionAtZero y ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero h0) (sub_ne_zero.2 (Ne.symm h2))
    exact ((contDiffAt_logNorm hne).comp y (contDiffAt_transitionAtZero h2)).neg

lemma rampCompSmoothAwayZeroOne_neg_logNorm_transitionAtInfinity : RampCompSmoothAwayZeroOne (fun w => -logNorm (transitionAtInfinity w)) := by
  intro a ha y h0 h1
  by_cases h2 : 2 * y - 1 = 0
  · apply contDiffAt_smoothRamp_comp_of_eventually_le
    have hy : y = 1 / 2 := by linear_combination h2 / 2
    subst hy
    filter_upwards [ball_mem_nhds ((1 : ℂ) / 2) one_pos] with z hz
    rw [mem_ball, dist_eq_norm] at hz
    have h4 : ‖2 * z - 1‖ ≤ ‖(2 : ℂ)‖ := by
      rw [norm_two, show 2 * z - 1 = 2 * (z - 1 / 2) by ring, norm_mul, norm_two]; linarith
    have := logNorm_div_nonneg h4
    show -logNorm (2 / (2 * z - 1)) ≤ a
    linarith
  · apply contDiffAt_smoothRamp_comp
    have hne : transitionAtInfinity y ≠ 0 := div_ne_zero two_ne_zero h2
    exact ((contDiffAt_logNorm hne).comp y (contDiffAt_transitionAtInfinity h2)).neg

lemma rampCompSmoothAwayZeroOne_neg_logNorm_localCoordAtOne : RampCompSmoothAwayZeroOne (fun w => -logNorm (localCoordAtOne w)) := by
  intro a ha y h0 h1
  by_cases h2 : y + 1 = 0
  · apply contDiffAt_smoothRamp_comp_of_eventually_le
    have hy : y = -1 := by linear_combination h2
    subst hy
    filter_upwards [ball_mem_nhds (-1 : ℂ) one_pos] with z hz
    rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at hz
    have h3 : ‖(2 : ℂ)‖ ≤ ‖z - 1‖ + ‖z + 1‖ := by
      have := norm_sub_le (z + 1) (z - 1)
      rw [show z + 1 - (z - 1) = 2 by ring] at this; linarith
    have h4 : ‖z + 1‖ ≤ ‖2 * (z - 1)‖ := by rw [norm_mul, norm_two]; rw [norm_two] at h3; linarith
    have := logNorm_div_nonneg h4
    show -logNorm (2 * (z - 1) / (z + 1)) ≤ a
    linarith
  · apply contDiffAt_smoothRamp_comp
    have hne : localCoordAtOne y ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.2 h1)) h2
    exact ((contDiffAt_logNorm hne).comp y (contDiffAt_localCoordAtOne h2)).neg

lemma rampCompSmoothAwayZeroOne_neg_two_mul_logNorm : RampCompSmoothAwayZeroOne (fun w => -2 * logNorm w) := fun _ _ _ h0 _ => contDiffAt_smoothRamp_comp (contDiffAt_const.mul (contDiffAt_logNorm h0))
lemma rampCompSmoothAwayZeroOne_two_mul_logNorm : RampCompSmoothAwayZeroOne (fun w => 2 * logNorm w) := fun _ _ _ h0 _ => contDiffAt_smoothRamp_comp (contDiffAt_const.mul (contDiffAt_logNorm h0))

lemma rampCompSmoothAwayZeroOne_endDepth (D : TubeFace) (j : Fin 3) : RampCompSmoothAwayZeroOne (endDepth D j) := by
  cases D <;> fin_cases j <;>
    first | exact rampCompSmoothAwayZeroOne_neg_logNorm_transitionAtZero | exact rampCompSmoothAwayZeroOne_neg_logNorm_transitionAtInfinity | exact rampCompSmoothAwayZeroOne_neg_logNorm_localCoordAtOne | exact rampCompSmoothAwayZeroOne_neg_two_mul_logNorm | exact rampCompSmoothAwayZeroOne_two_mul_logNorm

end MonopoleEquations.LogNormDepthFunction
