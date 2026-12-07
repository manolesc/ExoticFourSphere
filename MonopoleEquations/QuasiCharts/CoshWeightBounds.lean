import MonopoleEquations.QuasiCharts.TubeModelDefs
open scoped ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace CoshWeights
open TubeModelGeometry

theorem radialCutoff_eq_one_of_norm_le {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : radialCutoff z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem radialCutoff_eq_zero_of_one_le_norm {z : ℂ} (h : 1 ≤ ‖z‖) : radialCutoff z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem radialCutoff_nonneg (z : ℂ) : 0 ≤ radialCutoff z := Real.smoothTransition.nonneg _

theorem radialCutoff_le_one (z : ℂ) : radialCutoff z ≤ 1 := Real.smoothTransition.le_one _

theorem radialCutoff_neg (z : ℂ) : radialCutoff (-z) = radialCutoff z := by simp [radialCutoff]

theorem eventually_norm_lt {z : ℂ} {r : ℝ} (h : ‖z‖ < r) : ∀ᶠ w in 𝓝 z, ‖w‖ < r :=
  (continuous_norm.tendsto z).eventually (gt_mem_nhds h)

theorem eventually_lt_norm {z : ℂ} {r : ℝ} (h : r < ‖z‖) : ∀ᶠ w in 𝓝 z, r < ‖w‖ :=
  (continuous_norm.tendsto z).eventually (lt_mem_nhds h)

theorem contDiff_radialCutoff : ContDiff ℝ ∞ radialCutoff := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have h : radialCutoff =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
      filter_upwards [eventually_norm_lt (z := (0 : ℂ)) (r := 1 / 2) (by norm_num)] with w hw
      exact radialCutoff_eq_one_of_norm_le hw.le
    exact contDiffAt_const.congr_of_eventuallyEq h
  · have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℝ hz
    have h2 : ContDiffAt ℝ ∞ (fun w : ℂ => 2 - 2 * ‖w‖) z :=
      contDiffAt_const.sub (contDiffAt_const.mul h1)
    exact (Real.smoothTransition.contDiff (n := ⊤)).contDiffAt.comp z h2

theorem contDiff_coshReWeight : ContDiff ℝ ∞ coshReWeight := by
  unfold coshReWeight
  exact contDiff_const.add ((contDiff_const.sub contDiff_radialCutoff).mul
    ((Real.contDiff_cosh.comp Complex.reCLM.contDiff).sub contDiff_const))

theorem contDiff_coshImWeight : ContDiff ℝ ∞ coshImWeight := by
  unfold coshImWeight
  exact contDiff_const.add ((contDiff_const.sub contDiff_radialCutoff).mul
    ((Real.contDiff_cosh.comp Complex.imCLM.contDiff).sub contDiff_const))

theorem contDiffAt_log_norm {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (fun w : ℂ => Real.log ‖w‖) z :=
  (contDiffAt_norm ℝ hz).log (norm_ne_zero_iff.mpr hz)

theorem contDiffAt_logConformalFactor {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ logConformalFactor z :=
  (contDiffAt_const.mul contDiff_radialCutoff.contDiffAt).mul (contDiffAt_log_norm hz)

theorem contDiffOn_logConformalFactor : ContDiffOn ℝ ∞ logConformalFactor {0}ᶜ := fun z hz =>
  (contDiffAt_logConformalFactor (Set.mem_compl_singleton_iff.mp hz)).contDiffWithinAt

theorem cosh_one_lt_two : Real.cosh 1 < 2 := by
  rw [Real.cosh_eq]
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp (-1) < 1 := by
    simpa using Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num)
  linarith

theorem cosh_le_two_of_abs_le_one {x : ℝ} (h : |x| ≤ 1) : Real.cosh x ≤ 2 := by
  have : Real.cosh x ≤ Real.cosh 1 := Real.cosh_le_cosh.mpr (by simpa using h)
  linarith [cosh_one_lt_two]

theorem one_le_coshReWeight (z : ℂ) : 1 ≤ coshReWeight z := by
  have := radialCutoff_le_one z; have := Real.one_le_cosh z.re
  unfold coshReWeight; nlinarith

theorem one_le_coshImWeight (z : ℂ) : 1 ≤ coshImWeight z := by
  have := radialCutoff_le_one z; have := Real.one_le_cosh z.im
  unfold coshImWeight; nlinarith

theorem coshReWeight_le_cosh_re (z : ℂ) : coshReWeight z ≤ Real.cosh z.re := by
  have := radialCutoff_nonneg z; have := Real.one_le_cosh z.re
  unfold coshReWeight; nlinarith

theorem coshImWeight_le_cosh_im (z : ℂ) : coshImWeight z ≤ Real.cosh z.im := by
  have := radialCutoff_nonneg z; have := Real.one_le_cosh z.im
  unfold coshImWeight; nlinarith

theorem coshReWeight_eq_cosh_re_of_one_le_norm {z : ℂ} (h : 1 ≤ ‖z‖) : coshReWeight z = Real.cosh z.re := by simp [coshReWeight, radialCutoff_eq_zero_of_one_le_norm h]
theorem coshImWeight_eq_cosh_im_of_one_le_norm {z : ℂ} (h : 1 ≤ ‖z‖) : coshImWeight z = Real.cosh z.im := by simp [coshImWeight, radialCutoff_eq_zero_of_one_le_norm h]
theorem logConformalFactor_eq_zero_of_one_le_norm {z : ℂ} (h : 1 ≤ ‖z‖) : logConformalFactor z = 0 := by simp [logConformalFactor, radialCutoff_eq_zero_of_one_le_norm h]

theorem cosh_re_le_two_mul_coshReWeight (z : ℂ) : Real.cosh z.re ≤ 2 * coshReWeight z := by
  rcases le_or_gt 1 ‖z‖ with h | h
  · rw [coshReWeight_eq_cosh_re_of_one_le_norm h]; linarith [Real.one_le_cosh z.re]
  · have : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans h.le
    linarith [cosh_le_two_of_abs_le_one this, one_le_coshReWeight z]

theorem cosh_im_le_two_mul_coshImWeight (z : ℂ) : Real.cosh z.im ≤ 2 * coshImWeight z := by
  rcases le_or_gt 1 ‖z‖ with h | h
  · rw [coshImWeight_eq_cosh_im_of_one_le_norm h]; linarith [Real.one_le_cosh z.im]
  · have : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans h.le
    linarith [cosh_le_two_of_abs_le_one this, one_le_coshImWeight z]

theorem logConformalFactor_nonneg (z : ℂ) : 0 ≤ logConformalFactor z := by
  rcases le_or_gt 1 ‖z‖ with h | h
  · rw [logConformalFactor_eq_zero_of_one_le_norm h]
  · have hl : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg z) h.le
    have := radialCutoff_nonneg z
    unfold logConformalFactor; nlinarith

end CoshWeights
end MonopoleEquations
