import MonopoleEquations.CollarDepthCharts.TimeOfRadius
import MonopoleEquations.CollarDepthCharts.SmoothStepDerivativeBounds
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.SmoothRampCap
open MonopoleEquations.BubbleGluing

theorem exists_abs_iteratedDeriv_smoothStep_log_le : ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ L : ℝ, 3 ≤ L → ∀ t₀, 0 < t₀ → ∀ t ∈ Icc (1 / 2 : ℝ) 2, ∀ j, 1 ≤ j →
    j ≤ 15 → |iteratedDeriv j (fun t => smoothStep (2 * Real.log (t₀ * t / L ^ 3) / Real.log L)) t| ≤
      K₀ / Real.log L := by
  obtain ⟨M, hM0, hM⟩ := exists_uniform_bound_iteratedDeriv_smoothStep
  refine ⟨max 1 (2 * fifteenthOrderBoundConstant M), le_max_left _ _, fun L hL t₀ ht₀ t ht j hj1 hj => ?_⟩
  have ht0 : 0 < t := by linarith [ht.1]
  have hlog1 : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hl0 : 0 < Real.log L := by linarith
  set c := 2 / Real.log L with hc
  set b := 2 * (Real.log t₀ - Real.log (L ^ 3)) / Real.log L with hb
  have hc0 : 0 ≤ c := by positivity
  have hc2 : c ≤ 2 := by rw [hc, div_le_iff₀ hl0]; nlinarith
  have he : (fun t => smoothStep (2 * Real.log (t₀ * t / L ^ 3) / Real.log L)) =ᶠ[𝓝 t]
      fun t => smoothStep (c * Real.log t + b) := by
    filter_upwards [Ioi_mem_nhds ht0] with y hy
    rw [Real.log_div (mul_pos ht₀ hy).ne' (pow_pos (by linarith) 3).ne', Real.log_mul ht₀.ne' hy.ne']
    congr 1
    rw [hc, hb]; ring
  rw [he.iteratedDeriv_eq]
  refine (abs_iteratedDeriv_smoothStep_comp_log_le hM0 hM b c hc0 hc2 t ht j hj1 hj).trans ?_
  rw [show fifteenthOrderBoundConstant M * c = 2 * fifteenthOrderBoundConstant M / Real.log L by rw [hc]; ring]
  exact div_le_div_of_nonneg_right (le_max_right _ _) hl0.le

end MonopoleEquations.SmoothRampCap

namespace MonopoleEquations.BubbleGluing

theorem cutoffFunctionProperties : CutoffFunctionProperties :=
  ⟨SmoothRampCap.contDiff_ramp, SmoothRampCap.ramp_properties, SmoothRampCap.softCap_properties, SmoothRampCap.timeOfRadius_spec, SmoothRampCap.exists_abs_iteratedDeriv_smoothStep_log_le⟩

instance instFactCutoffFunctionProperties : Fact CutoffFunctionProperties := ⟨cutoffFunctionProperties⟩

end MonopoleEquations.BubbleGluing
