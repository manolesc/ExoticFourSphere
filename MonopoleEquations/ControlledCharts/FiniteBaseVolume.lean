import MonopoleEquations.ControlledCharts.BasePotentialExpBoundNearZeroAndOne
import MonopoleEquations.ControlledCharts.BasePotentialExpBoundNearInfinity
import MonopoleEquations.ControlledCharts.LogWeightedLIntegralFiniteness
open scoped Topology Real ENNReal
open Set Metric Filter MeasureTheory FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace PotentialUpperBound
open BubbleGluing

theorem eventually_three_le_initialDepth : ∀ᶠ c : ConstantChoice in constantChoiceFilter, 3 ≤ c.initialDepth := by
  rw [eventually_constantChoiceFilter_iff]
  filter_upwards with k
  filter_upwards [eventually_ge_atTop 3] with s1 hs1
  exact .of_forall fun _ => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ => .of_forall fun _ => hs1

theorem measurable_inv_norm_sq_mul_log_sq (C : ℝ) : Measurable fun w : ℂ => ENNReal.ofReal (C * (1 / (‖w‖ ^ 2 * Real.log ‖w‖ ^ 2))) :=
  ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_const.div
    ((measurable_norm.pow_const 2).mul ((Real.measurable_log.comp measurable_norm).pow_const 2))))

theorem measurable_inv_norm_sub_one_sq_mul_log_sq (C : ℝ) :
    Measurable fun w : ℂ => ENNReal.ofReal (C * (1 / (‖w - 1‖ ^ 2 * Real.log ‖w - 1‖ ^ 2))) :=
  (measurable_inv_norm_sq_mul_log_sq C).comp (measurable_id.sub_const 1)

theorem finiteBaseVolume_of_properties (hD : DepthFunctionProperties) (hPS : PotentialsSmooth) (hPI : LIntegralProductFormulas) : FiniteBaseVolume := by
  filter_upwards [hD, hPS, eventually_three_le_initialDepth] with c hDc hPSc hs1
  intro D
  obtain ⟨-, hs0, hA, -, -, hS2, -, -, hs3, hDD⟩ := hDc
  obtain ⟨-, -, -, -, hE, -⟩ := hDD D
  have h : EndConstantConditions c D := ⟨hs1, by linarith, hA, by linarith, hE⟩
  have hT : 0 ≤ c.terminalDepth + 1 := by linarith
  have hρ0 : 0 < Real.exp (-(2 * (c.terminalDepth + 1) + 2)) := Real.exp_pos _
  have hρ1 := exp_neg_two_mul_add_two_le_one_third _ hT
  have hR3 := three_le_exp_two_mul_add_two _ hT
  set ρ := Real.exp (-(2 * (c.terminalDepth + 1) + 2)) with hρ
  set R := Real.exp (2 * (c.terminalDepth + 1) + 2) with hRdef
  set Cc : ℝ := 4 * 2 ^ 2 * c.lengthOffset ^ 2 with hCc
  have hCc0 : 0 ≤ Cc := by positivity
  set K := {w : ℂ | ρ ≤ ‖w‖ ∧ ρ ≤ ‖w - 1‖ ∧ ‖w‖ ≤ R} with hK
  have hKc : IsClosed K := (isClosed_le continuous_const continuous_norm).inter
    ((isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
      (isClosed_le continuous_norm continuous_const))
  have hKb : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKc
    (isBounded_closedBall.subset fun w hw => by rw [mem_closedBall, dist_zero_right]; exact hw.2.2)
  have hcont : ContinuousOn (fun w => Real.exp (c.basePotential 0 D w)) K := by
    intro w hw
    have hw0 : w ≠ 0 := fun e => by
      have := hw.1; rw [e, norm_zero] at this; linarith
    have hw1 : w ≠ 1 := fun e => by
      have := hw.2.1; rw [e, sub_self, norm_zero] at this; linarith
    have hs := hPSc.2.2.1 0 D w le_rfl hw0 hw1 (fun j => by simp)
    have h1 : ContinuousAt (fun z : ℝ × ℂ => c.basePotential z.1 D z.2) ((0:ℝ), w) := hs.self_of_nhds.continuousAt
    have h2 : ContinuousAt (fun w : ℂ => c.basePotential 0 D w) w :=
      h1.comp (f := fun w : ℂ => ((0:ℝ), w)) (continuous_const.prodMk continuous_id).continuousAt
    exact (Real.continuous_exp.continuousAt.comp h2).continuousWithinAt
  obtain ⟨M, hM⟩ := hKb.exists_bound_of_continuousOn hcont
  have hS : MeasurableSet {w : ℂ | R < ‖w‖} := measurableSet_lt measurable_const measurable_norm
  have hae : ∀ᵐ w : ℂ, w ∉ ({0, 1} : Set ℂ) :=
    measure_eq_zero_iff_ae_notMem.1 ((Set.toFinite _).measure_zero _)
  have hle : ∀ᵐ w : ℂ, ENNReal.ofReal (Real.exp (c.basePotential 0 D w)) ≤
      K.indicator (fun _ => ENNReal.ofReal M) w +
      (ball 0 ρ).indicator (fun w => ENNReal.ofReal (Cc * (1 / (‖w‖ ^ 2 * Real.log ‖w‖ ^ 2)))) w +
      (ball 1 ρ).indicator (fun w => ENNReal.ofReal (Cc * (1 / (‖w - 1‖ ^ 2 * Real.log ‖w - 1‖ ^ 2)))) w +
      {w : ℂ | R < ‖w‖}.indicator (fun w => ENNReal.ofReal (Cc * (1 / (‖w‖ ^ 2 * Real.log ‖w‖ ^ 2)))) w := by
    filter_upwards [hae] with w hw
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hw
    obtain ⟨hw0, hw1⟩ := hw
    obtain ⟨L1, L2, L3, L4⟩ := le_add_add_add_each (K.indicator (fun _ => ENNReal.ofReal M) w)
      ((ball 0 ρ).indicator (fun w => ENNReal.ofReal (Cc * (1 / (‖w‖ ^ 2 * Real.log ‖w‖ ^ 2)))) w)
      ((ball 1 ρ).indicator (fun w => ENNReal.ofReal (Cc * (1 / (‖w - 1‖ ^ 2 * Real.log ‖w - 1‖ ^ 2)))) w)
      ({w : ℂ | R < ‖w‖}.indicator (fun w => ENNReal.ofReal (Cc * (1 / (‖w‖ ^ 2 * Real.log ‖w‖ ^ 2)))) w)
    by_cases ha : ‖w‖ < ρ
    · refine le_trans ?_ L2
      rw [indicator_of_mem (mem_ball_zero_iff.2 ha)]
      exact ENNReal.ofReal_le_ofReal (exp_basePotential_zero_le_near_zero h w hw0 ha)
    by_cases hb : ‖w - 1‖ < ρ
    · refine le_trans ?_ L3
      rw [indicator_of_mem (by rw [mem_ball, dist_eq_norm]; exact hb)]
      exact ENNReal.ofReal_le_ofReal (exp_basePotential_zero_le_near_one h w hw1 hb)
    by_cases hc : R < ‖w‖
    · refine le_trans ?_ L4
      rw [indicator_of_mem (show w ∈ {w : ℂ | R < ‖w‖} from hc)]
      exact ENNReal.ofReal_le_ofReal (exp_basePotential_zero_le_near_infty h w hc)
    · refine le_trans ?_ L1
      have hwK : w ∈ K := ⟨not_lt.1 ha, not_lt.1 hb, not_lt.1 hc⟩
      rw [indicator_of_mem hwK]
      refine ENNReal.ofReal_le_ofReal ?_
      have := hM w hwK
      rwa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
  refine (lintegral_mono_ae hle).trans_lt ?_
  rw [lintegral_add_right _ ((measurable_inv_norm_sq_mul_log_sq Cc).indicator hS),
    lintegral_add_right _ ((measurable_inv_norm_sub_one_sq_mul_log_sq Cc).indicator measurableSet_ball),
    lintegral_add_right _ ((measurable_inv_norm_sq_mul_log_sq Cc).indicator measurableSet_ball)]
  refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [lintegral_indicator_const hKc.measurableSet]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKb.measure_lt_top
  · refine lintegral_indicator_const_mul_lt_top Cc hCc0 _ measurableSet_ball (fun w => 1 / (‖w‖ ^ 2 * Real.log ‖w‖ ^ 2)) ?_
    rw [hPI.lintegral_ball_cusp_density ρ hρ0 (by linarith)]; exact ENNReal.ofReal_lt_top
  · refine lintegral_indicator_const_mul_lt_top Cc hCc0 _ measurableSet_ball (fun w => 1 / (‖w - 1‖ ^ 2 * Real.log ‖w - 1‖ ^ 2)) ?_
    rw [lintegral_ball_one_eq_ball_zero, hPI.lintegral_ball_cusp_density ρ hρ0 (by linarith)]; exact ENNReal.ofReal_lt_top
  · exact lintegral_indicator_const_mul_lt_top Cc hCc0 _ hS (fun w => 1 / (‖w‖ ^ 2 * Real.log ‖w‖ ^ 2)) (lintegral_norm_gt_inv_sq_mul_log_sq_lt_top R (by linarith))

end PotentialUpperBound
end MonopoleEquations
