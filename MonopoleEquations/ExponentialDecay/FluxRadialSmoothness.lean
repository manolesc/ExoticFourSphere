import MonopoleEquations.RadialAndCylinderGauges.DbarEstimatesAndGauges
import MonopoleEquations.ExponentialDecay.FluxAnnularCutoff
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace FluxCutoffIntegration
open PlanarFieldEquations

theorem puncturedPlane_mem_nhds {z : ℂ} (hz : z ≠ 0) : puncturedPlane ∈ 𝓝 z := isOpen_compl_singleton.mem_nhds hz

theorem eventually_norm_lt_nhds_zero {a : ℝ} (ha : 0 < a) : ∀ᶠ x in 𝓝 (0 : ℂ), ‖x‖ < a := by
  have := ball_mem_nhds (0 : ℂ) ha
  filter_upwards [this] with x hx
  simpa using hx

theorem continuous_of_continuousOn_of_eq_zero_near_zero {E : Type*} [NormedAddCommGroup E] {h : ℂ → E} {a : ℝ} (ha : 0 < a)
    (hc : ContinuousOn h puncturedPlane) (h0 : ∀ z : ℂ, ‖z‖ < a → h z = 0) : Continuous h := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have : h =ᶠ[𝓝 0] fun _ => (0 : E) := by
      filter_upwards [eventually_norm_lt_nhds_zero ha] with x hx using h0 x hx
    rw [continuousAt_congr this]; exact continuousAt_const
  · exact hc.continuousAt (puncturedPlane_mem_nhds hz)

theorem contDiff_of_contDiffOn_of_eq_zero_near_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : ℂ → E} {a : ℝ}
    {n : WithTop ℕ∞} (ha : 0 < a)
    (hc : ContDiffOn ℝ n h puncturedPlane) (h0 : ∀ z : ℂ, ‖z‖ < a → h z = 0) : ContDiff ℝ n h := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have : h =ᶠ[𝓝 0] fun _ => (0 : E) := by
      filter_upwards [eventually_norm_lt_nhds_zero ha] with x hx using h0 x hx
    exact contDiffAt_const.congr_of_eventuallyEq this
  · exact hc.contDiffAt (puncturedPlane_mem_nhds hz)

theorem fderiv_zero_of_eq_zero_near_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : ℂ → E} {a : ℝ}
    (ha : 0 < a) (h0 : ∀ z : ℂ, ‖z‖ < a → h z = 0) : fderiv ℝ h 0 = 0 := by
  have : h =ᶠ[𝓝 0] fun _ => (0 : E) := by
    filter_upwards [eventually_norm_lt_nhds_zero ha] with x hx using h0 x hx
  rw [this.fderiv_eq]; simp

theorem hasFDerivAt_norm {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun x : ℂ => ‖x‖) ((1 / (2 * √(‖z‖ ^ 2))) • (2 • innerSL ℝ z)) z := by
  have h := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.sqrt (by positivity)
  have e : (fun x : ℂ => √(‖x‖ ^ 2)) = fun x => ‖x‖ := by
    funext x; exact Real.sqrt_sq (norm_nonneg x)
  rwa [e] at h

theorem fderiv_comp_norm_apply {f : ℝ → ℝ} (hf : Differentiable ℝ f) {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    fderiv ℝ (fun x : ℂ => f ‖x‖) z v = deriv f ‖z‖ * inner ℝ z v / ‖z‖ := by
  have h := (hf ‖z‖).hasDerivAt.comp_hasFDerivAt z (hasFDerivAt_norm hz)
  rw [show (fun x : ℂ => f ‖x‖) = f ∘ fun x => ‖x‖ from rfl, h.fderiv]
  have hn : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
  simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
  rw [Real.sqrt_sq hn.le]
  field_simp
  norm_num

theorem derivAlongReal_comp_norm {f : ℝ → ℝ} (hf : Differentiable ℝ f) {a : ℝ} (ha : 0 < a) (h0 : ∀ r, 0 ≤ r → r < a → f r = 0)
    (z : ℂ) : derivAlongReal (fun x : ℂ => f ‖x‖) z = deriv f ‖z‖ * z.re / ‖z‖ := by
  by_cases hz : z = 0
  · subst hz
    rw [derivAlongReal, fderiv_zero_of_eq_zero_near_zero ha (fun x hx => h0 _ (norm_nonneg _) hx)]; simp
  · rw [derivAlongReal, fderiv_comp_norm_apply hf hz]; simp [Complex.inner]

theorem derivAlongImag_comp_norm {f : ℝ → ℝ} (hf : Differentiable ℝ f) {a : ℝ} (ha : 0 < a) (h0 : ∀ r, 0 ≤ r → r < a → f r = 0)
    (z : ℂ) : derivAlongImag (fun x : ℂ => f ‖x‖) z = deriv f ‖z‖ * z.im / ‖z‖ := by
  by_cases hz : z = 0
  · subst hz
    rw [derivAlongImag, fderiv_zero_of_eq_zero_near_zero ha (fun x hx => h0 _ (norm_nonneg _) hx)]; simp
  · rw [derivAlongImag, fderiv_comp_norm_apply hf hz]; simp [Complex.inner]

theorem contDiff_comp_norm_of_eq_zero_near_zero {f : ℝ → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) {a : ℝ} (ha : 0 < a)
    (h0 : ∀ r, 0 ≤ r → r < a → f r = 0) : ContDiff ℝ n (fun x : ℂ => f ‖x‖) := by
  apply contDiff_of_contDiffOn_of_eq_zero_near_zero ha _ (fun z hz => h0 _ (norm_nonneg _) hz)
  intro z hz
  exact (hf.contDiffAt.comp z (contDiffAt_norm ℝ hz)).contDiffWithinAt

end FluxCutoffIntegration
end MonopoleEquations
