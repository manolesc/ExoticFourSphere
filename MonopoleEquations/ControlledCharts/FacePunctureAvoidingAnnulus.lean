import MonopoleEquations.ControlledCharts.FaceDeepLocusBound
open scoped ContDiff Topology Real RealInnerProductSpace Manifold
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.FaceOverlapCorrection

def punctureAvoidingAnnulus (S : ℝ) : Set ℂ := {w | Real.exp (-S) / 4 ≤ ‖w‖ ∧ ‖w‖ ≤ 4 * Real.exp S ∧ Real.exp (-S) / 4 ≤ ‖w - 1‖}

theorem isCompact_punctureAvoidingAnnulus (S : ℝ) : IsCompact (punctureAvoidingAnnulus S) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · apply IsClosed.inter (isClosed_le continuous_const continuous_norm)
    apply IsClosed.inter (isClosed_le continuous_norm continuous_const)
    exact isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 4 * Real.exp S)).subset fun w hw => ?_
    simpa using hw.2.1

theorem ne_zero_and_ne_one_of_mem_punctureAvoidingAnnulus {S : ℝ} {w : ℂ} (h : w ∈ punctureAvoidingAnnulus S) : w ≠ 0 ∧ w ≠ 1 := by
  have he : 0 < Real.exp (-S) / 4 := by positivity
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · have := h.1; rw [h0, norm_zero] at this; linarith
  · have := h.2.2; rw [h1, sub_self, norm_zero] at this; linarith

theorem exp_neg_le_norm_of_neg_logNorm_le {z : ℂ} {S : ℝ} (hz : z ≠ 0) (h : -logNorm z ≤ S) : Real.exp (-S) ≤ ‖z‖ := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [← Real.exp_log hn]; exact Real.exp_le_exp.2 (by unfold logNorm at h; linarith)

theorem norm_le_exp_of_logNorm_le {z : ℂ} {S : ℝ} (hz : z ≠ 0) (h : logNorm z ≤ S) : ‖z‖ ≤ Real.exp S := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [← Real.exp_log hn]; exact Real.exp_le_exp.2 (by unfold logNorm at h; linarith)

theorem exp_neg_div_four_le_norm_sub_one_of_neg_logNorm_localCoordAtOne_le {S : ℝ} (hS : 0 ≤ S) {w : ℂ} (hw1 : w ≠ 1) (h : -logNorm (localCoordAtOne w) ≤ S) :
    Real.exp (-S) / 4 ≤ ‖w - 1‖ := by
  have he : Real.exp (-S) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have he0 : 0 < Real.exp (-S) := Real.exp_pos _
  by_cases hm : w = -1
  · rw [hm]; norm_num; linarith
  have hw1' : w - 1 ≠ 0 := sub_ne_zero.2 hw1
  have hp : w + 1 ≠ 0 := by intro h'; apply hm; linear_combination h'
  have hX : localCoordAtOne w ≠ 0 := by unfold localCoordAtOne; exact div_ne_zero (mul_ne_zero two_ne_zero hw1') hp
  have h2 := exp_neg_le_norm_of_neg_logNorm_le hX h
  have e : ‖localCoordAtOne w‖ = 2 * ‖w - 1‖ / ‖w + 1‖ := by unfold localCoordAtOne; rw [norm_div, norm_mul]; norm_num
  rw [e, le_div_iff₀ (norm_pos_iff.2 hp)] at h2
  by_contra hc; push Not at hc
  have t : ‖(w + 1) - (w - 1)‖ ≤ ‖w + 1‖ + ‖w - 1‖ := norm_sub_le _ _
  have : (w + 1) - (w - 1) = 2 := by ring
  rw [this] at t; norm_num at t
  nlinarith

theorem mem_punctureAvoidingAnnulus_of_endDepth_le {S : ℝ} (hS : 0 ≤ S) (D : TubeFace) {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    (h : ∀ j, endDepth D j w ≤ S) : w ∈ punctureAvoidingAnnulus S := by
  have he : Real.exp (-S) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have he1 : 1 ≤ Real.exp S := Real.one_le_exp_iff.2 hS
  have he0 : 0 < Real.exp (-S) := Real.exp_pos _
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  unfold endDepth at h0 h1 h2
  split_ifs at h0 h1 h2 with hV
  · simp at h0 h1 h2
    refine ⟨?_, ?_, exp_neg_div_four_le_norm_sub_one_of_neg_logNorm_localCoordAtOne_le hS hw1 h2⟩
    · by_cases h2w : w = 2
      · rw [h2w]; norm_num; linarith
      have hd : 2 - w ≠ 0 := by intro h'; apply h2w; linear_combination -h'
      have hv : transitionAtZero w ≠ 0 := by unfold transitionAtZero; exact div_ne_zero (mul_ne_zero two_ne_zero hw0) hd
      have := exp_neg_le_norm_of_neg_logNorm_le hv h0
      have e : ‖transitionAtZero w‖ = 2 * ‖w‖ / ‖2 - w‖ := by unfold transitionAtZero; rw [norm_div, norm_mul]; norm_num
      rw [e, le_div_iff₀ (norm_pos_iff.2 hd)] at this
      have t : ‖(2 : ℂ) - w‖ ≥ 2 - ‖w‖ := by
        have := norm_sub_norm_le (2 : ℂ) w; norm_num at this; linarith
      nlinarith [norm_nonneg w]
    · by_cases hh : 2 * w - 1 = 0
      · have : w = 1 / 2 := by linear_combination hh / 2
        rw [this]; norm_num; linarith
      have hv : transitionAtInfinity w ≠ 0 := by unfold transitionAtInfinity; exact div_ne_zero two_ne_zero hh
      have := exp_neg_le_norm_of_neg_logNorm_le hv h1
      have e : ‖transitionAtInfinity w‖ = 2 / ‖2 * w - 1‖ := by unfold transitionAtInfinity; rw [norm_div]; norm_num
      rw [e, le_div_iff₀ (norm_pos_iff.2 hh)] at this
      have t : 2 * ‖w‖ ≤ ‖2 * w - 1‖ + 1 := by
        have := norm_sub_norm_le (2 * w) 1; rw [norm_mul] at this; norm_num at this; linarith
      have : ‖2 * w - 1‖ ≤ 2 * Real.exp S := by
        rw [Real.exp_neg] at this
        have hp : 0 < Real.exp S := Real.exp_pos _
        field_simp at this; linarith
      linarith
  · simp at h0 h1 h2
    refine ⟨?_, ?_, exp_neg_div_four_le_norm_sub_one_of_neg_logNorm_localCoordAtOne_le hS hw1 h2⟩
    · have := exp_neg_le_norm_of_neg_logNorm_le hw0 (S := S / 2) (by linarith)
      have h3 : Real.exp (-S) ≤ Real.exp (-(S / 2)) := Real.exp_le_exp.2 (by linarith)
      linarith
    · have := norm_le_exp_of_logNorm_le hw0 (S := S / 2) (by linarith)
      have h3 : Real.exp (S / 2) ≤ Real.exp S := Real.exp_le_exp.2 (by linarith)
      linarith
end MonopoleEquations.FaceOverlapCorrection

namespace MonopoleEquations.FaceOverlapCorrection

theorem le_of_smoothRamp_le {a s S : ℝ} (h : smoothRamp a s ≤ S) (ha : a + 1 ≤ S) : s ≤ S := by
  by_cases hs : a + 1 ≤ s
  · have : smoothStep (s - a) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [smoothRamp, this, mul_one] at h; exact h
  · linarith

theorem smoothRamp_nonneg {a s : ℝ} (ha : 0 ≤ a) : 0 ≤ smoothRamp a s := by
  unfold smoothRamp
  by_cases hs : s ≤ a
  · have : smoothStep (s - a) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [this, mul_zero]
  · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)

theorem rampedDepthCorrection_nonpos {a : ℝ} (ha : 0 ≤ a) (D : TubeFace) (w : ℂ) : rampedDepthCorrection a D w ≤ 0 := by
  unfold rampedDepthCorrection; have := smoothRamp_nonneg (s := endDepth D (if isVertical D then 2 else 1) w) ha; linarith

theorem norm_fst_le_exp_neg_half_of_le_tubeLogWeight {a s3 : ℝ} (ha : 0 ≤ a) (hs3 : 0 ≤ s3) {D : TubeFace} {p : ComplexTwoSpace} (hp : p.1 ≠ 0)
    (h : s3 ≤ tubeLogWeight a D p) : ‖p.1‖ ≤ Real.exp (-(s3 / 2)) := by
  have hg := rampedDepthCorrection_nonpos ha D p.2
  obtain ⟨hm1, hm2⟩ : 1 ≤ faceMultiplicity D ∧ faceMultiplicity D ≤ 2 := by unfold faceMultiplicity; split_ifs <;> norm_num
  unfold tubeLogWeight at h
  have h1 : s3 / 2 ≤ -logNorm p.1 := by
    have h2 : s3 ≤ 2 * (-logNorm p.1) := by
      have : faceMultiplicity D * (-logNorm p.1 + rampedDepthCorrection a D p.2) ≤ faceMultiplicity D * (-logNorm p.1) := by nlinarith
      have h3 : 0 ≤ -logNorm p.1 := by nlinarith
      nlinarith
    linarith
  exact norm_le_exp_of_logNorm_le hp (by linarith)

theorem neighborFace_ne (D : TubeFace) (j : Fin 3) : neighborFace D j ≠ D := by
  revert D j; decide

theorem overlapCorrection_eventuallyEq_of_depthCutoff_eventually_zero (c : ConstantChoice) (D : TubeFace) (u : ComplexTwoSpace) (h : ∀ E, E ≠ D → ∀ᶠ u' in 𝓝 u, c.depthCutoff E u' = 0) :
    c.overlapCorrection =ᶠ[𝓝 u] fun u' => c.depthCutoff D u' * extendByZero c.parameters D (tubeLogDensityRatio c.parameters D) u' := by
  have hall : ∀ᶠ u' in 𝓝 u, ∀ E, E ≠ D → c.depthCutoff E u' = 0 := by
    rw [Filter.eventually_all]; intro E
    by_cases hE : E = D
    · exact Filter.Eventually.of_forall fun _ h' => absurd hE h'
    · filter_upwards [h E hE] with u' hu' using fun _ => hu'
  filter_upwards [hall] with u' hu'
  unfold ConstantChoice.overlapCorrection
  rw [Finset.sum_eq_single D (fun E _ hE => by rw [hu' E hE, zero_mul]) (by simp)]
  have : ∑ D', ∑ j, c.depthCutoff D' u' * c.depthCutoff (neighborFace D' j) u' *
      (extendByZero c.parameters (neighborFace D' j) (tubeLogDensityRatio c.parameters (neighborFace D' j)) u' - extendByZero c.parameters D' (fun p => pantsEndLogDensity D' j p.2) u') = 0 := by
    refine Finset.sum_eq_zero fun E _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hE : E = D
    · subst hE; rw [hu' (neighborFace E j) (neighborFace_ne E j)]; ring
    · rw [hu' E hE]; ring
  rw [this]; ring

theorem depthCutoff_eventually_zero_of_depth_lt (c : ConstantChoice) (E : TubeFace) {u : ComplexTwoSpace} (hc : ContinuousAt (c.depth E) u) (h : c.depth E u < c.terminalDepth) :
    ∀ᶠ u' in 𝓝 u, c.depthCutoff E u' = 0 := by
  filter_upwards [hc.eventually (gt_mem_nhds h)] with u' hu'
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

end MonopoleEquations.FaceOverlapCorrection
