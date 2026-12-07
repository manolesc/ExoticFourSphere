import MonopoleEquations.ControlledCharts.LogEndBasePoint
import MonopoleEquations.CuspNeckDensities.TraceSecondDerivGradNormSq
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LogEndCoordinateBounds
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

theorem sumSecondPartials_eq_traceSecondDeriv (u : ℂ → ℝ) (z : ℂ) : Laplacian.laplacian u z = traceSecondDeriv u z := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]; rfl

theorem isSmoothNear_comp {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {g : F → G} {f : E → F} {x : E}
    (hg : IsSmoothNear g (f x)) (hf : IsSmoothNear f x) : IsSmoothNear (g ∘ f) x := by
  have hc : ContinuousAt f x := hf.self_of_nhds.continuousAt
  filter_upwards [hf, hc.tendsto.eventually_mem (s := {y | ContDiffAt ℝ ∞ g y}) hg] with y hy1 hy2
  exact ContDiffAt.comp y hy2 hy1

theorem isSmoothNear_of_analyticAt {h : ℂ → ℂ} {z : ℂ} (hA : AnalyticAt ℂ h z) : IsSmoothNear h z := by
  filter_upwards [hA.eventually_analyticAt] with y hy
  exact hy.contDiffAt.restrict_scalars ℝ

theorem isSmoothNear_of_contDiff {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) (x : E) : IsSmoothNear f x :=
  Eventually.of_forall fun y => hf.contDiffAt

theorem contDiff_smoothStep : ContDiff ℝ ∞ smoothStep := Real.smoothTransition.contDiff (n := ⊤)

theorem derivs_smoothStep_eq_zero_of_not_mem_Icc {x : ℝ} (hx : x ∉ Icc (0 : ℝ) 1) : deriv smoothStep x = 0 ∧ deriv (deriv smoothStep) x = 0 := by
  have h0 : ∀ y : ℝ, y < 0 → deriv smoothStep y = 0 := by
    intro y hy
    have : smoothStep =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hy] with z hz using Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
    rw [this.deriv_eq]; simp
  have h1 : ∀ y : ℝ, 1 < y → deriv smoothStep y = 0 := by
    intro y hy
    have : smoothStep =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds hy] with z hz using Real.smoothTransition.one_of_one_le (le_of_lt hz)
    rw [this.deriv_eq]; simp
  simp only [mem_Icc, not_and_or, not_le] at hx
  rcases hx with hx | hx
  · refine ⟨h0 x hx, ?_⟩
    have : deriv smoothStep =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx] with z hz using h0 z hz
    rw [this.deriv_eq]; simp
  · refine ⟨h1 x hx, ?_⟩
    have : deriv smoothStep =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hx] with z hz using h1 z hz
    rw [this.deriv_eq]; simp

theorem exists_bound_abs_derivs_smoothStep : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv smoothStep x| ≤ C ∧ |deriv (deriv smoothStep) x| ≤ C := by
  have hc1 : Continuous (deriv smoothStep) := contDiff_smoothStep.continuous_deriv (by simp)
  have hc2 : Continuous (deriv (deriv smoothStep)) :=
    (contDiff_smoothStep.iterate_deriv 1).continuous_deriv (by simp)
  set g : ℝ → ℝ := fun x => |deriv smoothStep x| + |deriv (deriv smoothStep) x|
  have hg : Continuous g := (continuous_abs.comp hc1).add (continuous_abs.comp hc2)
  have hs : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun x hx => ?_
    simp [g, (derivs_smoothStep_eq_zero_of_not_mem_Icc hx).1, (derivs_smoothStep_eq_zero_of_not_mem_Icc hx).2]
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hs
  refine ⟨C, le_trans (norm_nonneg _) (hC 0), fun x => ?_⟩
  have := hC x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
  constructor <;> linarith [abs_nonneg (deriv smoothStep x), abs_nonneg (deriv (deriv smoothStep) x)]

theorem smoothRamp_eq_zero_of_le {a y : ℝ} (h : y ≤ a) : smoothRamp a y = 0 := by
  simp [smoothRamp, Real.smoothTransition.zero_of_nonpos (by linarith : y - a ≤ 0)]
theorem smoothRamp_eq_self_of_add_one_le {a y : ℝ} (h : a + 1 ≤ y) : smoothRamp a y = y := by
  simp [smoothRamp, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ y - a)]
theorem smoothRamp_nonneg {a y : ℝ} (ha : 0 ≤ a) : 0 ≤ smoothRamp a y := by
  by_cases h : y ≤ a
  · rw [smoothRamp_eq_zero_of_le h]
  · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)
theorem smoothRamp_lt_of_lt {a y s : ℝ} (hs : 0 < s) (hy : y < s) : smoothRamp a y < s := by
  unfold smoothRamp
  by_cases h : y ≤ 0
  · nlinarith [Real.smoothTransition.nonneg (y - a)]
  · nlinarith [Real.smoothTransition.le_one (y - a), Real.smoothTransition.nonneg (y - a)]
theorem smoothRamp_le_self {a y : ℝ} (hy : 0 ≤ y) : smoothRamp a y ≤ y := by
  unfold smoothRamp; nlinarith [Real.smoothTransition.le_one (y - a), Real.smoothTransition.nonneg (y - a)]

def logRatioTermAtZero (A y : ℝ) : ℝ := -2 * Real.log ((A + y) / A)

theorem logRatioTermAtZero_zero {A : ℝ} (hA : A ≠ 0) : logRatioTermAtZero A 0 = 0 := by simp [logRatioTermAtZero, hA]

theorem hasDerivAt_logRatioTermAtZero {A y : ℝ} (hA : 0 < A) (hy : 0 < A + y) : HasDerivAt (logRatioTermAtZero A) (-2 / (A + y)) y := by
  have h1 : HasDerivAt (fun y => (A + y) / A) (1 / A) y := ((hasDerivAt_id y).const_add A).div_const A
  have h2 := (h1.log (by positivity)).const_mul (-2)
  have hA' := hA.ne'; have hy' := hy.ne'
  have e : -2 / (A + y) = -2 * (1 / A / ((A + y) / A)) := by field_simp
  rw [e]; exact h2

theorem deriv_logRatioTermAtZero {A y : ℝ} (hA : 0 < A) (hy : 0 < A + y) : deriv (logRatioTermAtZero A) y = -2 / (A + y) :=
  (hasDerivAt_logRatioTermAtZero hA hy).deriv

theorem deriv_deriv_logRatioTermAtZero {A y : ℝ} (hA : 0 < A) (hy : 0 < A + y) : deriv (deriv (logRatioTermAtZero A)) y = 2 / (A + y) ^ 2 := by
  have e : deriv (logRatioTermAtZero A) =ᶠ[𝓝 y] fun y => -2 * (A + y)⁻¹ := by
    filter_upwards [Ioi_mem_nhds (show -A < y by linarith)] with z hz
    rw [deriv_logRatioTermAtZero hA (by simp at hz; linarith)]; ring
  rw [e.deriv_eq]
  have h : HasDerivAt (fun y => -2 * (A + y)⁻¹) (-2 * (-1 / (A + y) ^ 2)) y :=
    (((hasDerivAt_id' y).const_add A).inv (by positivity)).const_mul (-2)
  rw [h.deriv]; have hy' := hy.ne'; field_simp

theorem isSmoothNear_logRatioTermAtZero {A y : ℝ} (hA : 0 < A) (hy : 0 < A + y) : IsSmoothNear (logRatioTermAtZero A) y := by
  filter_upwards [Ioi_mem_nhds (show -A < y by linarith)] with z hz
  simp only [mem_Ioi] at hz
  exact contDiffAt_const.mul (((contDiffAt_const.add contDiffAt_id).div_const A).log
    (by simp; constructor <;> [linarith; exact hA.ne']))

end MonopoleEquations.LogEndCoordinateBounds
