import MonopoleEquations.QuasiCharts.TubeModelDefs
open scoped ContDiff Topology RealInnerProductSpace
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace RadialModelCoordinate
open TubeModelGeometry

def logRadiusOfNormSq (s : ℝ) : ℝ := (1 - smoothStep ((64 * s - 1) / 3)) * Real.log (8 * s)
def radiusOfNormSq (s : ℝ) : ℝ := Real.exp (logRadiusOfNormSq s)
def logRadiusOfNormSqDeriv (s : ℝ) : ℝ :=
  -(deriv smoothStep ((64 * s - 1) / 3) * (64 / 3)) * Real.log (8 * s) + (1 - smoothStep ((64 * s - 1) / 3)) * s⁻¹

theorem radialFactor_eq_radiusOfNormSq (z : ℂ) : radialFactor z = radiusOfNormSq (‖z‖ ^ 2) := rfl

theorem smoothStep_of_nonpos {x : ℝ} (h : x ≤ 0) : smoothStep x = 0 := Real.smoothTransition.zero_of_nonpos h
theorem smoothStep_of_one_le {x : ℝ} (h : 1 ≤ x) : smoothStep x = 1 := Real.smoothTransition.one_of_one_le h
theorem contDiff_smoothStep : ContDiff ℝ ∞ smoothStep := Real.smoothTransition.contDiff

theorem hasDerivAt_logRadiusOfNormSq {s : ℝ} (hs : 0 < s) : HasDerivAt logRadiusOfNormSq (logRadiusOfNormSqDeriv s) s := by
  have h1 : HasDerivAt (fun s : ℝ => (64 * s - 1) / 3) (64 / 3) s := by
    have := (((hasDerivAt_id s).const_mul (64 : ℝ)).sub_const 1).div_const 3
    simpa using this
  have h2 : HasDerivAt (fun s => smoothStep ((64 * s - 1) / 3)) (deriv smoothStep ((64 * s - 1) / 3) * (64 / 3)) s :=
    ((contDiff_smoothStep.differentiable (by simp)).differentiableAt.hasDerivAt).comp s h1
  have h3 : HasDerivAt (fun s : ℝ => Real.log (8 * s)) s⁻¹ s := by
    have h0 : HasDerivAt (fun s : ℝ => 8 * s) 8 s := by simpa using (hasDerivAt_id s).const_mul (8 : ℝ)
    have := h0.log (by positivity)
    exact this.congr_deriv (by field_simp)
  have := (h2.const_sub 1).mul h3
  exact this.congr_deriv (by unfold logRadiusOfNormSqDeriv; ring)

theorem deriv_smoothStep_nonneg (x : ℝ) : 0 ≤ deriv smoothStep x := Real.smoothTransition.monotone.deriv_nonneg

theorem deriv_smoothStep_of_one_lt {x : ℝ} (hx : 1 < x) : deriv smoothStep x = 0 := by
  have : smoothStep =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [lt_mem_nhds hx] with y hy using Real.smoothTransition.one_of_one_le hy.le
  rw [this.deriv_eq]; simp

theorem logRadiusOfNormSqDeriv_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ logRadiusOfNormSqDeriv s := by
  unfold logRadiusOfNormSqDeriv
  have h1 : 0 ≤ 1 - smoothStep ((64 * s - 1) / 3) := sub_nonneg.2 (Real.smoothTransition.le_one _)
  have h2 : 0 ≤ (1 - smoothStep ((64 * s - 1) / 3)) * s⁻¹ := mul_nonneg h1 (inv_nonneg.2 hs.le)
  have h3 : deriv smoothStep ((64 * s - 1) / 3) * Real.log (8 * s) ≤ 0 := by
    rcases le_or_gt s (1 / 16) with h | h
    · exact mul_nonpos_of_nonneg_of_nonpos (deriv_smoothStep_nonneg _) (Real.log_nonpos (by positivity) (by linarith))
    · rw [deriv_smoothStep_of_one_lt (by linarith)]; simp
  nlinarith

theorem logRadiusOfNormSq_nonpos {s : ℝ} (hs : 0 < s) : logRadiusOfNormSq s ≤ 0 := by
  unfold logRadiusOfNormSq
  rcases le_or_gt s (1 / 16) with h | h
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (Real.smoothTransition.le_one _))
      (Real.log_nonpos (by positivity) (by linarith))
  · rw [smoothStep_of_one_le (by linarith)]; simp

theorem radiusOfNormSq_pos (s : ℝ) : 0 < radiusOfNormSq s := Real.exp_pos _

theorem radiusOfNormSq_le_one {s : ℝ} (hs : 0 < s) : radiusOfNormSq s ≤ 1 := Real.exp_le_one_iff.2 (logRadiusOfNormSq_nonpos hs)

theorem radiusOfNormSq_eq_eight_mul {s : ℝ} (hs : 0 < s) (h : s ≤ 1 / 64) : radiusOfNormSq s = 8 * s := by
  unfold radiusOfNormSq logRadiusOfNormSq
  rw [smoothStep_of_nonpos (by linarith), sub_zero, one_mul,
    Real.exp_log (by positivity)]

theorem radiusOfNormSq_eq_one {s : ℝ} (h : 1 / 16 ≤ s) : radiusOfNormSq s = 1 := by
  unfold radiusOfNormSq logRadiusOfNormSq
  rw [smoothStep_of_one_le (by linarith)]; simp

theorem hasDerivAt_radiusOfNormSq {s : ℝ} (hs : 0 < s) : HasDerivAt radiusOfNormSq (radiusOfNormSq s * logRadiusOfNormSqDeriv s) s :=
  (hasDerivAt_logRadiusOfNormSq hs).exp

theorem contDiffAt_radiusOfNormSq {s : ℝ} (hs : 0 < s) : ContDiffAt ℝ ∞ radiusOfNormSq s := by
  unfold radiusOfNormSq logRadiusOfNormSq
  apply ContDiffAt.exp
  apply ContDiffAt.mul
  · exact contDiffAt_const.sub (contDiff_smoothStep.contDiffAt.comp s (by fun_prop))
  · exact ContDiffAt.log (by fun_prop) (by positivity)

theorem monotoneOn_radiusOfNormSq : MonotoneOn radiusOfNormSq (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · exact fun s hs => (hasDerivAt_radiusOfNormSq hs).continuousAt.continuousWithinAt
  · rw [interior_Ioi]; exact fun s hs => (hasDerivAt_radiusOfNormSq hs).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]; intro s hs
    rw [(hasDerivAt_radiusOfNormSq hs).deriv]; exact mul_nonneg (radiusOfNormSq_pos s).le (logRadiusOfNormSqDeriv_nonneg hs)

end RadialModelCoordinate
end MonopoleEquations
