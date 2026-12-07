import MonopoleEquations.CuspNeckDensities.ModulusChangeSpecification
import MonopoleEquations.ControlledCharts.ControlledChartEstimates
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.InitialDensityTraceSecondDeriv
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma contDiffAt_of_isSmoothNear {f : E → F} {x : E} (h : IsSmoothNear f x) : ContDiffAt ℝ ∞ f x := h.self_of_nhds
lemma eventually_isSmoothNear {f : E → F} {x : E} (h : IsSmoothNear f x) : ∀ᶠ y in 𝓝 x, IsSmoothNear f y := h.eventually_nhds
lemma isSmoothNear_of_contDiff {f : E → F} (h : ContDiff ℝ ∞ f) (x : E) : IsSmoothNear f x :=
  Eventually.of_forall fun _ => h.contDiffAt
lemma isSmoothNear_comp {g : F → G} {f : E → F} {x : E} (hg : IsSmoothNear g (f x)) (hf : IsSmoothNear f x) :
    IsSmoothNear (fun y => g (f y)) x := by
  have hc : Tendsto f (𝓝 x) (𝓝 (f x)) := (contDiffAt_of_isSmoothNear hf).continuousAt
  filter_upwards [hf, hc.eventually hg] with y h1 h3
  exact h3.comp y h1
lemma isSmoothNear_add {f g : E → F} {x : E} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) : IsSmoothNear (fun y => f y + g y) x := by
  filter_upwards [hf, hg] with y h1 h2; exact h1.add h2
lemma isSmoothNear_sub {f g : E → F} {x : E} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) : IsSmoothNear (fun y => f y - g y) x := by
  filter_upwards [hf, hg] with y h1 h2; exact h1.sub h2
lemma isSmoothNear_neg {f : E → F} {x : E} (hf : IsSmoothNear f x) : IsSmoothNear (fun y => -f y) x := by
  filter_upwards [hf] with y h1; exact h1.neg
lemma isSmoothNear_mul {f g : E → ℝ} {x : E} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) : IsSmoothNear (fun y => f y * g y) x := by
  filter_upwards [hf, hg] with y h1 h2; exact h1.mul h2
lemma isSmoothNear_const (c : F) (x : E) : IsSmoothNear (fun _ : E => c) x := isSmoothNear_of_contDiff contDiff_const x
lemma isSmoothNear_congr {f g : E → F} {x : E} (hf : IsSmoothNear f x) (h : f =ᶠ[𝓝 x] g) : IsSmoothNear g x := by
  filter_upwards [hf.eventually_nhds, h.eventuallyEq_nhds] with y h1 h2
  exact (contDiffAt_of_isSmoothNear h1).congr_of_eventuallyEq h2.symm
lemma isSmoothNear_prodMk {f : E → F} {g : E → G} {x : E} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) :
    IsSmoothNear (fun y => (f y, g y)) x := by
  filter_upwards [hf, hg] with y h1 h2; exact h1.prodMk h2
lemma isSmoothNear_of_isOpen {f : E → F} {U : Set E} (hU : IsOpen U) (h : ∀ y ∈ U, ContDiffAt ℝ ∞ f y) {x : E} (hx : x ∈ U) :
    IsSmoothNear f x := by
  filter_upwards [hU.mem_nhds hx] with y hy; exact h y hy
end

lemma contDiffAt_logNorm {w : ℂ} (hw : w ≠ 0) : ContDiffAt ℝ ∞ (fun y : ℂ => logNorm y) w := by
  have h1 : ContDiffAt ℝ ∞ (fun y : ℂ => ‖y‖) w := contDiffAt_norm ℝ hw
  exact (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hw)).comp w h1
lemma isSmoothNear_logNorm {w : ℂ} (hw : w ≠ 0) : IsSmoothNear (fun y : ℂ => logNorm y) w :=
  isSmoothNear_of_isOpen isOpen_ne (fun y hy => contDiffAt_logNorm hy) hw
lemma isSmoothNear_logNorm_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : E → ℂ} {x : E} (hh : IsSmoothNear h x)
    (hx : h x ≠ 0) : IsSmoothNear (fun y => logNorm (h y)) x := isSmoothNear_comp (isSmoothNear_logNorm hx) hh
lemma isSmoothNear_of_analyticAt {h : ℂ → ℂ} {x : ℂ} (hh : AnalyticAt ℂ h x) : IsSmoothNear h x := by
  filter_upwards [hh.eventually_analyticAt] with y hy
  exact (hy.contDiffAt (n := ∞)).restrict_scalars ℝ

lemma contDiff_smoothStep : ContDiff ℝ ∞ smoothStep := Real.smoothTransition.contDiff
lemma contDiff_smoothRamp (a : ℝ) : ContDiff ℝ ∞ (fun x => smoothRamp a x) := by
  unfold smoothRamp; exact contDiff_id.mul (contDiff_smoothStep.comp (contDiff_id.sub contDiff_const))
lemma smoothRamp_eq_zero_of_le {a x : ℝ} (h : x ≤ a) : smoothRamp a x = 0 := by
  have := Real.smoothTransition.zero_of_nonpos (show x - a ≤ 0 by linarith); simp [smoothRamp, smoothStep, this]
lemma smoothRamp_nonneg {a x : ℝ} (ha : 0 ≤ a) : 0 ≤ smoothRamp a x := by
  by_cases h : x ≤ a
  · rw [smoothRamp_eq_zero_of_le h]
  · unfold smoothRamp; exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)
lemma smoothRamp_eq_self_of_add_one_le {a x : ℝ} (h : a + 1 ≤ x) : smoothRamp a x = x := by
  have := Real.smoothTransition.one_of_one_le (show 1 ≤ x - a by linarith); simp [smoothRamp, smoothStep, this]

lemma analyticAt_localCoordAtOne {y : ℂ} (hy : y ≠ -1) : AnalyticAt ℂ localCoordAtOne y := by
  unfold localCoordAtOne
  refine (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).div (analyticAt_id.add analyticAt_const) ?_
  intro h; apply hy; simpa [add_eq_zero_iff_eq_neg] using h
lemma hasDerivAt_localCoordAtOne {y : ℂ} (hy : y ≠ -1) : HasDerivAt localCoordAtOne (4 / (y + 1) ^ 2) y := by
  have h1 : y + 1 ≠ 0 := by intro h; apply hy; linear_combination h
  have := (((hasDerivAt_id' y).sub_const 1).const_mul 2).div ((hasDerivAt_id' y).add_const 1) h1
  show HasDerivAt (fun w : ℂ => 2 * (w - 1) / (w + 1)) _ y
  exact this.congr_deriv (by field_simp; ring)

lemma contDiffAt_pantsLogDensity {y : ℂ} (h0 : y ≠ 0) (h1 : y ≠ 1) : ContDiffAt ℝ ∞ pantsLogDensity y := by
  unfold pantsLogDensity
  have hn : ContDiff ℝ ∞ (fun y : ℂ => (1 + ‖y‖ ^ 2 + ‖y - 1‖ ^ 2) / 2) := by
    have a := contDiff_norm_sq ℝ (E := ℂ) (n := ∞)
    exact ((contDiff_const.add a).add (a.comp (contDiff_id.sub contDiff_const))).div_const _
  have hpos : (1 + ‖y‖ ^ 2 + ‖y - 1‖ ^ 2) / 2 ≠ 0 := by positivity
  refine ((Real.contDiffAt_log.2 hpos).comp y hn.contDiffAt).sub (contDiffAt_const.mul ?_)
  have hm : y * (y - 1) ≠ 0 := mul_ne_zero h0 (sub_ne_zero.2 h1)
  have : ContDiffAt ℝ ∞ (fun y : ℂ => y * (y - 1)) y :=
    (contDiff_id.mul (contDiff_id.sub contDiff_const)).contDiffAt
  exact ContDiffAt.comp (g := fun z : ℂ => logNorm z) (f := fun y : ℂ => y * (y - 1)) y (contDiffAt_logNorm hm) this
lemma isSmoothNear_pantsLogDensity {y : ℂ} (h0 : y ≠ 0) (h1 : y ≠ 1) : IsSmoothNear pantsLogDensity y :=
  isSmoothNear_of_isOpen (isOpen_ne.inter isOpen_ne) (fun z hz => contDiffAt_pantsLogDensity hz.1 hz.2) ⟨h0, h1⟩

end MonopoleEquations.InitialDensityTraceSecondDeriv
