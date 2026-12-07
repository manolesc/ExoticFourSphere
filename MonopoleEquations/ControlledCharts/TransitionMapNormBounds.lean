import MonopoleEquations.ControlledCharts.DepthFunctionChartProperties
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DepthFunctionDomination
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem norm_transitionAtZero_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : ‖transitionAtZero w‖ ≤ 4 / 3 * ‖w‖ := by
  have h2 : 3 / 2 ≤ ‖(2 : ℂ) - w‖ := by
    have := norm_sub_norm_le (2 : ℂ) w; norm_num at this; linarith
  have hp : 0 < ‖(2 : ℂ) - w‖ := by linarith
  simp only [transitionAtZero, norm_div, norm_mul]
  rw [div_le_iff₀ hp]; norm_num
  nlinarith [norm_nonneg w]

theorem transitionAtZero_ne_zero {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ ≤ 1 / 2) : transitionAtZero w ≠ 0 := by
  have h2 : (2 : ℂ) - w ≠ 0 := by
    intro e; have : w = 2 := by linear_combination -e
    rw [this] at hw; norm_num at hw
  simp [transitionAtZero, hw0, h2]

theorem norm_transitionAtInfinity_le_and_ne_zero {w : ℂ} {R : ℝ} (hR : 1 ≤ R) (hw : R < ‖w‖) : ‖transitionAtInfinity w‖ ≤ 2 / (2 * R - 1) ∧ transitionAtInfinity w ≠ 0 := by
  have h1 : 2 * ‖w‖ - 1 ≤ ‖2 * w - 1‖ := by
    have := norm_sub_norm_le (2 * w) 1; simp only [norm_mul, norm_one] at this; norm_num at this; linarith
  have hp : 0 < ‖2 * w - 1‖ := by linarith
  refine ⟨?_, ?_⟩
  · simp only [transitionAtInfinity, norm_div]; norm_num
    rw [div_le_div_iff₀ hp (by linarith)]; nlinarith
  · simp [transitionAtInfinity, norm_pos_iff.1 hp]

theorem norm_localCoordAtOne_le {w : ℂ} (hw : ‖w - 1‖ ≤ 1 / 2) : ‖localCoordAtOne w‖ ≤ 4 / 3 * ‖w - 1‖ := by
  have h2 : 3 / 2 ≤ ‖w + 1‖ := by
    have h := norm_add_le (w + 1) (1 - w)
    have e : w + 1 + (1 - w) = 2 := by ring
    rw [e] at h
    have h4 : ‖1 - w‖ = ‖w - 1‖ := norm_sub_rev _ _
    norm_num at h; linarith
  have hp : 0 < ‖w + 1‖ := by linarith
  simp only [localCoordAtOne, norm_div, norm_mul]
  rw [div_le_iff₀ hp]; norm_num
  nlinarith [norm_nonneg (w - 1)]

theorem localCoordAtOne_ne_zero {w : ℂ} (hw1 : w ≠ 1) (hw : ‖w - 1‖ ≤ 1 / 2) : localCoordAtOne w ≠ 0 := by
  have h1 : w - 1 ≠ 0 := sub_ne_zero.2 hw1
  have h2 : w + 1 ≠ 0 := by
    intro e; have : w - 1 = -2 := by linear_combination e
    rw [this] at hw; norm_num at hw
  simp [localCoordAtOne, h1, h2]

theorem exists_norm_bounds_of_endDepth_le (s : ℝ) (D : TubeFace) : ∃ ρ R : ℝ, 0 < ρ ∧ 1 ≤ R ∧ ∀ w : ℂ, w ≠ 0 → w ≠ 1 →
    (∀ j, endDepth D j w ≤ s) → ρ ≤ ‖w‖ ∧ ‖w‖ ≤ R ∧ ρ ≤ ‖w - 1‖ := by
  set t := |s| + 1 with ht
  set ε := Real.exp (-t)
  have hε : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.2 (by linarith [abs_nonneg s])
  have hst : s < t := by have := le_abs_self s; linarith
  have hst2 : s < 2 * t := by have := abs_nonneg s; linarith
  have h2e : 0 ≤ 2 / ε := by positivity
  refine ⟨ε / 4, 2 / ε + 1, by positivity, by linarith, ?_⟩
  intro w hw0 hw1 hb
  have hρ : ε / 4 ≤ 1 / 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · by_contra hlt; push Not at hlt
    cases hV : isVertical D
    · have h0 := hb 0; simp only [endDepth, hV] at h0; simp at h0
      have : t < -logNorm w := lt_neg_logNorm_of_norm_lt_exp hw0 (by linarith)
      linarith
    · have h0 := hb 0; simp only [endDepth, hV] at h0; simp at h0
      have hv := norm_transitionAtZero_le (w := w) (by linarith)
      have : t < -logNorm (transitionAtZero w) := lt_neg_logNorm_of_norm_lt_exp (transitionAtZero_ne_zero hw0 (by linarith)) (by linarith)
      linarith
  · by_contra hlt; push Not at hlt
    have hR : (1 : ℝ) ≤ 2 / ε + 1 := by linarith
    have hE : Real.exp t = ε⁻¹ := by simp [ε, Real.exp_neg]
    cases hV : isVertical D
    · have h0 := hb 1; simp only [endDepth, hV] at h0; simp at h0
      have h12 : 1 / ε ≤ 2 / ε := div_le_div_of_nonneg_right (by norm_num) hε.le
      have hq : Real.exp t < ‖w‖ := by rw [hE, inv_eq_one_div]; linarith
      have : t < logNorm w := lt_logNorm_of_exp_lt_norm hq
      linarith
    · have h0 := hb 1; simp only [endDepth, hV] at h0; simp at h0
      obtain ⟨hv, hv0⟩ := norm_transitionAtInfinity_le_and_ne_zero hR hlt
      have hq : 2 / (2 * (2 / ε + 1) - 1) < ε := by
        rw [div_lt_iff₀ (by linarith)]
        have : ε * (2 * (2 / ε + 1) - 1) = 4 + ε := by field_simp; ring
        linarith
      have : t < -logNorm (transitionAtInfinity w) := lt_neg_logNorm_of_norm_lt_exp hv0 (by linarith)
      linarith
  · by_contra hlt; push Not at hlt
    have hv := norm_localCoordAtOne_le (w := w) (by linarith)
    have : t < -logNorm (localCoordAtOne w) := lt_neg_logNorm_of_norm_lt_exp (localCoordAtOne_ne_zero hw1 (by linarith)) (by linarith)
    cases hV : isVertical D
    · have h0 := hb 2; simp only [endDepth, hV] at h0; simp at h0; linarith
    · have h0 := hb 2; simp only [endDepth, hV] at h0; simp at h0; linarith

theorem isCompact_setOf_norm_bounds (ρ R : ℝ) : IsCompact {w : ℂ | ρ ≤ ‖w‖ ∧ ‖w‖ ≤ R ∧ ρ ≤ ‖w - 1‖} := by
  refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset ?_ ?_
  · refine (isClosed_le continuous_const continuous_norm).inter
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))))
  · intro w hw; simpa using hw.2.1

end MonopoleEquations.DepthFunctionDomination
