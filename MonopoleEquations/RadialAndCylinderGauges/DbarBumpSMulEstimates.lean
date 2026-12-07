import MonopoleEquations.RadialAndCylinderGauges.DbarEstimatesAndGauges
open scoped RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace DbarLocalEstimates
open PlanarFieldEquations

theorem norm_apply_of_isOrthogonalComplexStructure {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : E →L[ℝ] E} (hJ : IsOrthogonalComplexStructure J)
    (v : E) : ‖J v‖ = ‖v‖ := by
  have h := hJ.2 v (J v)
  rw [hJ.1 v, inner_neg_right, neg_neg] at h
  have h2 : ‖J v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

theorem opNorm_le_norm_apply_one_add_norm_apply_I {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : ℂ →L[ℝ] E) :
    ‖L‖ ≤ ‖L 1‖ + ‖L Complex.I‖ := by
  refine L.opNorm_le_bound (by positivity) fun w => ?_
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by apply Complex.ext <;> simp
  calc ‖L w‖ = ‖w.re • L 1 + w.im • L Complex.I‖ := by
        rw [← map_smul, ← map_smul, ← map_add, ← hw]
    _ ≤ |w.re| * ‖L 1‖ + |w.im| * ‖L Complex.I‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖w‖ * ‖L 1‖ + ‖w‖ * ‖L Complex.I‖ := by
        gcongr
        · exact Complex.abs_re_le_norm w
        · exact Complex.abs_im_le_norm w
    _ = _ := by ring

theorem iteratedFDerivNorm_one_sq_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E) (z : ℂ) :
    iteratedFDerivNorm 1 f z ^ 2 ≤ 2 * (‖derivAlongReal f z‖ ^ 2 + ‖derivAlongImag f z‖ ^ 2) := by
  have h := opNorm_le_norm_apply_one_add_norm_apply_I (fderiv ℝ f z)
  have h0 : 0 ≤ ‖fderiv ℝ f z‖ := norm_nonneg _
  have ha := norm_nonneg (fderiv ℝ f z 1)
  have hb := norm_nonneg (fderiv ℝ f z Complex.I)
  simp only [iteratedFDerivNorm, norm_iteratedFDeriv_one, derivAlongReal, derivAlongImag]
  nlinarith [mul_le_mul h h h0 (by positivity), sq_nonneg (‖fderiv ℝ f z 1‖ - ‖fderiv ℝ f z Complex.I‖)]

theorem sq_le_two_mul_sq_add_two_mul_sq_of_le_add (x a b : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : x ≤ a + b) :
    x ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [mul_le_mul h h hx (by linarith), sq_nonneg (a - b)]

theorem pow_four_le_eight_mul_pow_four_add_of_le_add (x a b : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : x ≤ a + b) :
    x ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by
  have h1 := sq_le_two_mul_sq_add_two_mul_sq_of_le_add x a b hx ha hb h
  have h2 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  nlinarith [pow_le_pow_left₀ (sq_nonneg x) h1 2]

theorem hasCompactSupport_of_eq_zero_of_lt_dist {A : Type} [NormedAddCommGroup A] (g : ℂ → A) (z₀ : ℂ) (r : ℝ)
    (h : ∀ z, r < dist z z₀ → g z = 0) : HasCompactSupport g :=
  HasCompactSupport.intro (isCompact_closedBall z₀ r) fun z hz =>
    h z (by simpa [mem_closedBall, not_le] using hz)

theorem integrable_of_eq_zero_of_lt_dist (φ : ℂ → ℝ) (hc : Continuous φ) (z₀ : ℂ) (r : ℝ)
    (h : ∀ z, r < dist z z₀ → φ z = 0) : Integrable φ :=
  hc.integrable_of_hasCompactSupport (hasCompactSupport_of_eq_zero_of_lt_dist φ z₀ r h)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def bumpSMul (χ : ContDiffBump (0 : ℂ)) (z₀ : ℂ) (f : ℂ → E) (z : ℂ) : E := χ (z - z₀) • f z

theorem bumpSMul_eventuallyEq_zero_of_rOut_lt_dist (χ : ContDiffBump (0 : ℂ)) (z₀ : ℂ) (f : ℂ → E) {z : ℂ} (hz : χ.rOut < dist z z₀) :
    bumpSMul χ z₀ f =ᶠ[𝓝 z] 0 := by
  have ho : IsOpen {w : ℂ | χ.rOut < dist w z₀} :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  filter_upwards [ho.mem_nhds hz] with w hw
  simp only [bumpSMul, Pi.zero_apply]
  rw [χ.zero_of_le_dist, zero_smul]
  rw [dist_zero_right, ← dist_eq_norm]
  exact le_of_lt hw

theorem bumpSMul_eventuallyEq_of_dist_lt_rIn (χ : ContDiffBump (0 : ℂ)) (z₀ : ℂ) (f : ℂ → E) {z : ℂ} (hz : dist z z₀ < χ.rIn) :
    bumpSMul χ z₀ f =ᶠ[𝓝 z] f := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball.2 hz)] with w hw
  simp only [bumpSMul]
  rw [χ.one_of_mem_closedBall, one_smul]
  rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
  exact (mem_ball.1 hw).le

theorem fderiv_bumpSMul_eq_zero_of_rOut_lt_dist (χ : ContDiffBump (0 : ℂ)) (z₀ : ℂ) (f : ℂ → E) {z : ℂ}
    (hz : χ.rOut < dist z z₀) : fderiv ℝ (bumpSMul χ z₀ f) z = 0 := by
  rw [(bumpSMul_eventuallyEq_zero_of_rOut_lt_dist χ z₀ f hz).fderiv_eq]
  exact fderiv_const_apply 0

theorem contDiff_bumpSMul (χ : ContDiffBump (0 : ℂ)) (z₀ : ℂ) (f : ℂ → E) {ρ' : ℝ} (hr : χ.rOut < ρ')
    (hf : ContDiffOn ℝ ∞ f (ball z₀ ρ')) : ContDiff ℝ ∞ (bumpSMul χ z₀ f) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : dist z z₀ < ρ'
  · have h1 : ContDiffAt ℝ ∞ f z := hf.contDiffAt (isOpen_ball.mem_nhds (mem_ball.2 hz))
    have h2 : ContDiffAt ℝ ∞ (fun w : ℂ => χ (w - z₀)) z :=
      (χ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
    exact h2.smul h1
  · exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      (bumpSMul_eventuallyEq_zero_of_rOut_lt_dist χ z₀ f (by linarith [not_lt.1 hz]))

theorem fderiv_bumpSMul_apply (χ : ContDiffBump (0 : ℂ)) (z₀ : ℂ) (f : ℂ → E) {ρ' : ℝ}
    (hf : ContDiffOn ℝ ∞ f (ball z₀ ρ')) {z : ℂ} (hz : dist z z₀ < ρ') (v : ℂ) :
    fderiv ℝ (bumpSMul χ z₀ f) z v = fderiv ℝ χ (z - z₀) v • f z + χ (z - z₀) • fderiv ℝ f z v := by
  have h1 : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (isOpen_ball.mem_nhds (mem_ball.2 hz))).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun w : ℂ => χ (w - z₀)) z :=
    ((χ.contDiff (n := 1)).comp (contDiff_id.sub contDiff_const)).differentiable (by simp) z
  have h3 : fderiv ℝ (fun w : ℂ => χ (w - z₀)) z = fderiv ℝ χ (z - z₀) :=
    fderiv_comp_sub (f := fun x => χ x) z₀
  show fderiv ℝ (fun w => χ (w - z₀) • f w) z v = _
  have h4 : HasFDerivAt (fun w => χ (w - z₀) • f w) _ z := h2.hasFDerivAt.smul h1.hasFDerivAt
  rw [h4.fderiv, h3]
  simp [add_comm]

theorem norm_bumpSMul_le_indicator (χ : ContDiffBump (0 : ℂ)) (z₀ : ℂ) (f : ℂ → E) {ρ' : ℝ} (hr : χ.rOut < ρ') (z : ℂ) :
    ‖bumpSMul χ z₀ f z‖ ≤ (ball z₀ ρ').indicator (fun z => ‖f z‖) z := by
  by_cases hz : dist z z₀ < ρ'
  · rw [Set.indicator_of_mem (mem_ball.2 hz)]
    simp only [bumpSMul, norm_smul, Real.norm_of_nonneg (χ.nonneg)]
    exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
  · rw [Set.indicator_of_notMem (fun h => hz (mem_ball.1 h)),
      (bumpSMul_eventuallyEq_zero_of_rOut_lt_dist χ z₀ f (by linarith [not_lt.1 hz])).eq_of_nhds]
    simp
end
