import MonopoleEquations.QuasiCharts.BoundedDerivativeCutoffs
open scoped ContDiff Topology
open Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace TubeModelGeometry
namespace BoundedDerivCutoff

theorem innerCutoff_outerCutoff_spec (z : ℂ) : innerCutoff (-z) = innerCutoff z ∧ outerCutoff (-z) = outerCutoff z ∧ 0 ≤ innerCutoff z ∧ innerCutoff z ≤ 1 ∧
    0 ≤ outerCutoff z ∧ outerCutoff z ≤ 1 ∧
    (‖z‖ ≤ 11 / 10 → innerCutoff z = 0) ∧ (19 / 10 ≤ ‖z‖ → innerCutoff z = 1) ∧
    (‖z‖ ≤ 16 / 5 → outerCutoff z = 0) ∧ (4 ≤ ‖z‖ → outerCutoff z = 1) := by
  have hn := norm_nonneg z
  refine ⟨by simp [innerCutoff], by simp [outerCutoff], Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _,
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · unfold innerCutoff
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
    nlinarith
  · unfold innerCutoff
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  · unfold outerCutoff
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
    nlinarith
  · unfold outerCutoff
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ (by norm_num)]
    nlinarith

theorem exists_eq_const_of_hasCompactSupport_deriv {T : ℝ → ℝ} (hT : ContDiff ℝ ∞ T) (hc : HasCompactSupport (deriv T)) :
    ∃ R : ℝ, ∀ r, R < r → T r = T R := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine ⟨|R| + 1, fun r hr => ?_⟩
  obtain ⟨c, hc1, hc2⟩ := exists_deriv_eq_slope T hr hT.continuous.continuousOn
    (hT.differentiable (by simp)).differentiableOn
  have hd : deriv T c = 0 := by
    by_contra hne
    have hm : c ∈ closedBall (0 : ℝ) R := hR (subset_tsupport _ hne)
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
    have := hc1.1
    have := le_abs_self c
    have := le_abs_self R
    linarith
  rw [hd, eq_comm, div_eq_zero_iff] at hc2
  rcases hc2 with h | h
  · linarith
  · linarith

theorem contDiff_comp_norm_of_eq_const_le_one {T : ℝ → ℝ} (hT : ContDiff ℝ ∞ T) (h1 : ∀ r, r ≤ 1 → T r = T 0) :
    ContDiff ℝ ∞ (fun z : ℂ => T ‖z‖) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have h : (fun z : ℂ => T ‖z‖) =ᶠ[𝓝 0] fun _ => T 0 := by
      filter_upwards [(continuous_norm.tendsto (0 : ℂ)).eventually
        (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp))] with w hw
      exact h1 _ hw.le
    exact contDiffAt_const.congr_of_eventuallyEq h
  · exact hT.contDiffAt.comp z (contDiffAt_norm ℝ hz)

theorem exists_hasBoundedDerivs_comp_norm (T : ℝ → ℝ) (hT : ContDiff ℝ ∞ T) (hc : HasCompactSupport (deriv T))
    (h1 : ∀ r, r ≤ 1 → T r = T 0) : ∃ K, HasBoundedDerivs K fun z : ℂ => T ‖z‖ := by
  obtain ⟨R, hR⟩ := exists_eq_const_of_hasCompactSupport_deriv hT hc
  exact exists_hasBoundedDerivs_of_hasCompactSupport_fderiv (contDiff_comp_norm_of_eq_const_le_one hT h1) (hasCompactSupport_fderiv_of_const_outside_ball (R := R) (c := T R) fun z hz => hR _ hz)

end BoundedDerivCutoff
end TubeModelGeometry
end MonopoleEquations
