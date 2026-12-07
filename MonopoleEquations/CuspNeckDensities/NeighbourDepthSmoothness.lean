import MonopoleEquations.CuspNeckDensities.PantsLogDensitySmoothness
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.InitialDensityTraceSecondDeriv
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

lemma isSmoothNear_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type} [Fintype ι] {f : ι → E → ℝ} {x : E}
    (h : ∀ j, IsSmoothNear (f j) x) : IsSmoothNear (fun y => ∑ j, f j y) x := by
  filter_upwards [eventually_all.2 h] with y hy
  exact ContDiffAt.sum fun i _ => hy i

lemma isSmoothNear_comp_snd {g : ℂ → ℝ} {p : (ℝ × ℝ) × ℂ} (hg : IsSmoothNear g p.2) : IsSmoothNear (fun q : (ℝ × ℝ) × ℂ => g q.2) p :=
  isSmoothNear_comp hg (isSmoothNear_of_contDiff contDiff_snd p)

lemma localCoordAtOne_ne_zero {w : ℂ} (h1 : w ≠ 1) (h2 : w ≠ -1) : localCoordAtOne w ≠ 0 := by
  unfold localCoordAtOne
  refine div_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.2 h1)) ?_
  intro h; apply h2; linear_combination h

lemma neg_logNorm_localCoordAtOne_nonpos {y : ℂ} (hy : ‖y + 1‖ < 1) : -logNorm (localCoordAtOne y) ≤ 0 := by
  unfold logNorm localCoordAtOne
  by_cases h : y + 1 = 0
  · simp [h]
  have hp : 0 < ‖y + 1‖ := norm_pos_iff.2 h
  have h2 : 1 < ‖y - 1‖ := by
    have : ‖(2 : ℂ)‖ ≤ ‖y - 1‖ + ‖y + 1‖ := by
      calc ‖(2 : ℂ)‖ = ‖(y + 1) - (y - 1)‖ := by ring_nf
        _ ≤ ‖y + 1‖ + ‖y - 1‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    simp at this; linarith
  have : 1 ≤ ‖2 * (y - 1) / (y + 1)‖ := by
    rw [norm_div, norm_mul, le_div_iff₀ hp]; simp; linarith
  linarith [Real.log_nonneg this]

section
variable (c : ConstantChoice) (D : TubeFace) (hD : isVertical D = false)
include hD

lemma neighbourDepth_zero : c.neighbourDepth D 0 = fun w => smoothRamp c.initialDepth (-2 * logNorm w) := by funext w; simp [ConstantChoice.neighbourDepth, endDepth, hD]
lemma neighbourDepth_one : c.neighbourDepth D 1 = fun w => smoothRamp c.initialDepth (2 * logNorm w) := by funext w; simp [ConstantChoice.neighbourDepth, endDepth, hD]
lemma neighbourDepth_two : c.neighbourDepth D 2 = fun w => smoothRamp c.initialDepth (-logNorm (localCoordAtOne w)) := by funext w; simp [ConstantChoice.neighbourDepth, endDepth, hD]
lemma pantsEndLogDensity_zero : pantsEndLogDensity D 0 = fun w => pantsLogDensity w - 2 * logNorm (1 / w) := by
  have hb : endCoordinate D 0 = fun w => w := by funext w; simp [endCoordinate, hD]
  funext w; simp only [pantsEndLogDensity, hb, deriv_id'']
lemma pantsEndLogDensity_one : pantsEndLogDensity D 1 = fun w => pantsLogDensity w - 2 * logNorm (-(w ^ 2)⁻¹ / w⁻¹) := by
  have hb : endCoordinate D 1 = fun w => w⁻¹ := by funext w; simp [endCoordinate, hD]
  funext w; simp only [pantsEndLogDensity, hb, deriv_inv]
lemma pantsEndLogDensity_two_eventuallyEq {w : ℂ} (hw : w ≠ -1) : pantsEndLogDensity D 2 =ᶠ[𝓝 w] fun y => pantsLogDensity y - 2 * logNorm (4 / (y + 1) ^ 2 / localCoordAtOne y) := by
  filter_upwards [isOpen_ne.mem_nhds hw] with y hy
  have hb : endCoordinate D 2 = localCoordAtOne := by funext w; simp [endCoordinate, hD]
  simp only [pantsEndLogDensity, hb, (hasDerivAt_localCoordAtOne hy).deriv]

lemma neighbourDepth_two_eq_zero_of_norm_add_one_lt (hs : 0 ≤ c.initialDepth) {y : ℂ} (hy : ‖y + 1‖ < 1) : c.neighbourDepth D 2 y = 0 := by
  rw [neighbourDepth_two c D hD]; exact smoothRamp_eq_zero_of_le (by linarith [neg_logNorm_localCoordAtOne_nonpos hy])

lemma isSmoothNear_neighbourDepth (hs : 0 ≤ c.initialDepth) (j : Fin 3) {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) : IsSmoothNear (c.neighbourDepth D j) w := by
  fin_cases j
  · show IsSmoothNear (c.neighbourDepth D 0) w
    rw [neighbourDepth_zero c D hD]
    exact isSmoothNear_comp (isSmoothNear_of_contDiff (contDiff_smoothRamp _) _) (isSmoothNear_comp (isSmoothNear_of_contDiff (contDiff_const.mul contDiff_id) _) (isSmoothNear_logNorm h0))
  · show IsSmoothNear (c.neighbourDepth D 1) w
    rw [neighbourDepth_one c D hD]
    exact isSmoothNear_comp (isSmoothNear_of_contDiff (contDiff_smoothRamp _) _) (isSmoothNear_comp (isSmoothNear_of_contDiff (contDiff_const.mul contDiff_id) _) (isSmoothNear_logNorm h0))
  · by_cases hn : ‖w + 1‖ < 1
    · refine isSmoothNear_congr (isSmoothNear_const 0 w) ?_
      have : IsOpen {y : ℂ | ‖y + 1‖ < 1} := isOpen_lt (by fun_prop) continuous_const
      filter_upwards [this.mem_nhds hn] with y hy
      exact (neighbourDepth_two_eq_zero_of_norm_add_one_lt c D hD hs hy).symm
    · have hw : w ≠ -1 := by rintro rfl; simp at hn
      show IsSmoothNear (c.neighbourDepth D 2) w
      rw [neighbourDepth_two c D hD]
      exact isSmoothNear_comp (isSmoothNear_of_contDiff (contDiff_smoothRamp _) _) (isSmoothNear_neg (isSmoothNear_logNorm_comp (isSmoothNear_of_analyticAt (analyticAt_localCoordAtOne hw)) (localCoordAtOne_ne_zero h1 hw)))

lemma isSmoothNear_smoothStep_mul_pantsEndLogDensity (hs : 0 ≤ c.initialDepth) (hs3 : 0 ≤ c.terminalDepth) (j : Fin 3) {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) :
    IsSmoothNear (fun y => smoothStep (c.neighbourDepth D j y - c.terminalDepth) * pantsEndLogDensity D j y) w := by
  have hl : ∀ j, IsSmoothNear (fun y => smoothStep (c.neighbourDepth D j y - c.terminalDepth)) w := fun j =>
    isSmoothNear_comp (isSmoothNear_of_contDiff contDiff_smoothStep _) (isSmoothNear_sub (isSmoothNear_neighbourDepth c D hD hs j h0 h1) (isSmoothNear_const _ w))
  fin_cases j
  · show IsSmoothNear (fun y => smoothStep (c.neighbourDepth D 0 y - c.terminalDepth) * pantsEndLogDensity D 0 y) w
    refine isSmoothNear_mul (hl 0) ?_
    rw [pantsEndLogDensity_zero D hD]
    exact isSmoothNear_sub (isSmoothNear_pantsLogDensity h0 h1) (isSmoothNear_comp (isSmoothNear_of_contDiff (contDiff_const.mul contDiff_id) _)
      (isSmoothNear_logNorm_comp (isSmoothNear_of_analyticAt (analyticAt_const.div analyticAt_id h0)) (by simpa using h0)))
  · show IsSmoothNear (fun y => smoothStep (c.neighbourDepth D 1 y - c.terminalDepth) * pantsEndLogDensity D 1 y) w
    refine isSmoothNear_mul (hl 1) ?_
    rw [pantsEndLogDensity_one D hD]
    have han : AnalyticAt ℂ (fun w : ℂ => -(w ^ 2)⁻¹ / w⁻¹) w :=
      ((analyticAt_id.pow 2).inv (pow_ne_zero 2 h0)).neg.div (analyticAt_id.inv h0) (inv_ne_zero h0)
    exact isSmoothNear_sub (isSmoothNear_pantsLogDensity h0 h1) (isSmoothNear_comp (isSmoothNear_of_contDiff (contDiff_const.mul contDiff_id) _)
      (isSmoothNear_logNorm_comp (isSmoothNear_of_analyticAt han) (div_ne_zero (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 h0))) (inv_ne_zero h0))))
  · by_cases hn : ‖w + 1‖ < 1
    · refine isSmoothNear_congr (isSmoothNear_const 0 w) ?_
      have : IsOpen {y : ℂ | ‖y + 1‖ < 1} := isOpen_lt (by fun_prop) continuous_const
      filter_upwards [this.mem_nhds hn] with y hy
      show (0 : ℝ) = smoothStep (c.neighbourDepth D 2 y - c.terminalDepth) * pantsEndLogDensity D 2 y
      rw [neighbourDepth_two_eq_zero_of_norm_add_one_lt c D hD hs hy]
      have : smoothStep (0 - c.terminalDepth) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [this, zero_mul]
    · have hw : w ≠ -1 := by rintro rfl; simp at hn
      show IsSmoothNear (fun y => smoothStep (c.neighbourDepth D 2 y - c.terminalDepth) * pantsEndLogDensity D 2 y) w
      refine isSmoothNear_mul (hl 2) (isSmoothNear_congr ?_ (pantsEndLogDensity_two_eventuallyEq D hD hw).symm)
      have hw1 : w + 1 ≠ 0 := by intro h; apply hw; linear_combination h
      have han : AnalyticAt ℂ (fun y : ℂ => 4 / (y + 1) ^ 2 / localCoordAtOne y) w :=
        (analyticAt_const.div ((analyticAt_id.add analyticAt_const).pow 2) (pow_ne_zero 2 hw1)).div
          (analyticAt_localCoordAtOne hw) (localCoordAtOne_ne_zero h1 hw)
      exact isSmoothNear_sub (isSmoothNear_pantsLogDensity h0 h1) (isSmoothNear_comp (isSmoothNear_of_contDiff (contDiff_const.mul contDiff_id) _)
        (isSmoothNear_logNorm_comp (isSmoothNear_of_analyticAt han) (div_ne_zero (div_ne_zero (by norm_num) (pow_ne_zero 2 hw1)) (localCoordAtOne_ne_zero h1 hw))))
end

end MonopoleEquations.InitialDensityTraceSecondDeriv
