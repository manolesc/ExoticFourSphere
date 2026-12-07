import MonopoleEquations.CuspNeckDensities.CothRegionCoordinateIdentities
import MonopoleEquations.CuspNeckDensities.IteratedFDerivNormBounds
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ThickCothRegionCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem isSmoothNear_add {f g : A → ℝ} {x : A} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) : IsSmoothNear (fun y => f y + g y) x := by
  filter_upwards [hf, hg] with y a b; exact a.add b
theorem isSmoothNear_sub {f g : A → ℝ} {x : A} (hf : IsSmoothNear f x) (hg : IsSmoothNear g x) : IsSmoothNear (fun y => f y - g y) x := by
  filter_upwards [hf, hg] with y a b; exact a.sub b

theorem contDiff_smoothRamp (a : ℝ) : ContDiff ℝ ∞ (smoothRamp a) := by
  unfold smoothRamp
  exact contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

theorem smoothRamp_eq_zero_of_le {a s : ℝ} (h : s ≤ a) : smoothRamp a s = 0 := by
  have h0 : smoothStep (s - a) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  unfold smoothRamp; rw [h0]; simp

theorem smoothRamp_nonneg_and_le {a s M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) (h : s ≤ M) : 0 ≤ smoothRamp a s ∧ smoothRamp a s ≤ M := by
  rcases le_or_gt s a with h1 | h1
  · rw [smoothRamp_eq_zero_of_le h1]; exact ⟨le_rfl, hM⟩
  · unfold smoothRamp
    have h2 := Real.smoothTransition.nonneg (s - a)
    have h3 := Real.smoothTransition.le_one (s - a)
    have h4 : 0 < s := by linarith
    exact ⟨by positivity, by nlinarith⟩

theorem logNorm_exp (x : ℂ) : logNorm (exp x) = x.re := by
  unfold logNorm; rw [Complex.norm_exp, Real.log_exp]

def neighbourDepthExp (c : ConstantChoice) (j : Fin 3) (x : ℂ) : ℝ := c.neighbourDepth .horizontalDeck j (exp x)

theorem neighbourDepthExp_zero (c : ConstantChoice) (x : ℂ) : neighbourDepthExp c 0 x = smoothRamp c.initialDepth (-2 * x.re) := by
  simp [neighbourDepthExp, ConstantChoice.neighbourDepth, endDepth, isVertical, logNorm_exp]
theorem neighbourDepthExp_one (c : ConstantChoice) (x : ℂ) : neighbourDepthExp c 1 x = smoothRamp c.initialDepth (2 * x.re) := by
  simp [neighbourDepthExp, ConstantChoice.neighbourDepth, endDepth, isVertical, logNorm_exp]
theorem neighbourDepthExp_two (c : ConstantChoice) (x : ℂ) : neighbourDepthExp c 2 x = smoothRamp c.initialDepth (-logNorm (localCoordAtOne (exp x))) := by
  simp [neighbourDepthExp, ConstantChoice.neighbourDepth, endDepth, isVertical]

theorem neighbourDepthExp_nonneg_and_le (c : ConstantChoice) (hs : 0 ≤ c.initialDepth) {a : ℝ} (ha : 0 ≤ a) {x : ℂ} (hx : x ∈ openCothBoundRegion a) (j : Fin 3) :
    0 ≤ neighbourDepthExp c j x ∧ neighbourDepthExp c j x ≤ 2 * (a + 1) := by
  have h := abs_lt.1 hx.1
  fin_cases j
  · exact neighbourDepthExp_zero c x ▸ smoothRamp_nonneg_and_le hs (by linarith) (by linarith)
  · exact neighbourDepthExp_one c x ▸ smoothRamp_nonneg_and_le hs (by linarith) (by linarith)
  · exact neighbourDepthExp_two c x ▸ smoothRamp_nonneg_and_le hs (by linarith) (by linarith [neg_lt_logNorm_localCoordAtOne_of_mem ha hx])

theorem isSmoothNear_neighbourDepthExp (c : ConstantChoice) (hs : 0 ≤ c.initialDepth) {a : ℝ} {x : ℂ} (hx : x ∈ openCothBoundRegion a) (j : Fin 3) : IsSmoothNear (neighbourDepthExp c j) x := by
  fin_cases j
  · have : neighbourDepthExp c 0 = fun x => smoothRamp c.initialDepth (-2 * x.re) := funext (neighbourDepthExp_zero c)
    show IsSmoothNear (neighbourDepthExp c 0) x
    rw [this]
    exact isSmoothNear_of_contDiff ((contDiff_smoothRamp _).comp (contDiff_const.mul Complex.reCLM.contDiff)) x
  · have : neighbourDepthExp c 1 = fun x => smoothRamp c.initialDepth (2 * x.re) := funext (neighbourDepthExp_one c)
    show IsSmoothNear (neighbourDepthExp c 1) x
    rw [this]
    exact isSmoothNear_of_contDiff ((contDiff_smoothRamp _).comp (contDiff_const.mul Complex.reCLM.contDiff)) x
  · have : neighbourDepthExp c 2 = fun x => smoothRamp c.initialDepth (-logNorm (localCoordAtOne (exp x))) := funext (neighbourDepthExp_two c)
    show IsSmoothNear (neighbourDepthExp c 2) x
    rw [this]
    by_cases h : exp x = -1
    · have ho : IsOpen {y : ℂ | ‖exp y + 1‖ < 2 * ‖exp y - 1‖} := isOpen_lt (by fun_prop) (by fun_prop)
      have hm : x ∈ {y : ℂ | ‖exp y + 1‖ < 2 * ‖exp y - 1‖} := by
        show ‖exp x + 1‖ < 2 * ‖exp x - 1‖
        rw [h]; norm_num
      refine (isSmoothNear_and_norm_iteratedFDeriv_le_of_eventuallyEq_const (c := (0 : ℝ)) ?_).1
      filter_upwards [ho.mem_nhds hm] with y hy
      apply smoothRamp_eq_zero_of_le
      have : 0 ≤ logNorm (localCoordAtOne (exp y)) := by
        unfold logNorm
        rcases (norm_nonneg (exp y + 1)).eq_or_lt with h0 | h0
        · rw [norm_localCoordAtOne, ← h0]; simp
        · apply Real.log_nonneg
          rw [norm_localCoordAtOne, le_div_iff₀ h0]
          have : ‖exp y + 1‖ < 2 * ‖exp y - 1‖ := hy
          linarith
      linarith
    · have ho : IsOpen {y : ℂ | exp y + 1 ≠ 0 ∧ exp y - 1 ≠ 0} :=
        (isOpen_ne_fun (by fun_prop) continuous_const).inter (isOpen_ne_fun (by fun_prop) continuous_const)
      have hm : x ∈ {y : ℂ | exp y + 1 ≠ 0 ∧ exp y - 1 ≠ 0} :=
        ⟨fun e => h (by linear_combination e), sub_ne_zero.2 (exp_ne_one_of_mem_openCothBoundRegion hx)⟩
      filter_upwards [ho.mem_nhds hm] with y hy
      have h1 : ContDiffAt ℝ ∞ (fun y : ℂ => localCoordAtOne (exp y)) y := by
        show ContDiffAt ℝ ∞ (fun y : ℂ => 2 * (exp y - 1) / (exp y + 1)) y
        simp only [div_eq_mul_inv]
        have he : ContDiffAt ℝ ∞ (fun y : ℂ => exp y) y := Complex.contDiff_exp.contDiffAt
        exact (contDiffAt_const.mul (he.sub contDiffAt_const)).mul ((he.add contDiffAt_const).inv hy.1)
      have hne : localCoordAtOne (exp y) ≠ 0 := by
        unfold localCoordAtOne; exact div_ne_zero (mul_ne_zero two_ne_zero hy.2) hy.1
      have h2 : ContDiffAt ℝ ∞ (fun y : ℂ => logNorm (localCoordAtOne (exp y))) y := by
        unfold logNorm
        exact (h1.norm ℝ hne).log (norm_ne_zero_iff.2 hne)
      exact (contDiff_smoothRamp c.initialDepth).contDiffAt.comp y h2.neg

theorem basePotential_exp_eq_add_sum_sub (c : ConstantChoice) (σ σ' : ℝ) (x : ℂ) : c.basePotential σ .horizontalDeck (exp x) = c.basePotential σ' .horizontalDeck (exp x) +
    ∑ j, (selfInteractionTerm c.lengthOffset σ (neighbourDepthExp c j x) - selfInteractionTerm c.lengthOffset σ' (neighbourDepthExp c j x) + (farInteractionTerm c.lengthOffset σ (neighbourDepthExp c j x) - farInteractionTerm c.lengthOffset σ' (neighbourDepthExp c j x))) := by
  unfold ConstantChoice.basePotential neighbourDepthExp
  simp only [Fin.sum_univ_three, cornerInTriangle]
  simp
  ring

end MonopoleEquations.ThickCothRegionCharts
