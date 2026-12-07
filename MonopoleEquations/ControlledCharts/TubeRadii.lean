import MonopoleEquations.ControlledCharts.TubeChartBasicEstimates
open scoped ContDiff Topology Real RealInnerProductSpace Nat
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeChartEstimates
open MonopoleEquations MonopoleEquations.BubbleGluing

lemma smoothRamp_eq_self_of_add_one_le {a s : ℝ} (h : a + 1 ≤ s) : smoothRamp a s = s := by
  show s * Real.smoothTransition (s - a) = s
  rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

lemma smoothRamp_nonneg {a s : ℝ} (ha : 0 ≤ a) : 0 ≤ smoothRamp a s := by
  show 0 ≤ s * Real.smoothTransition (s - a)
  by_cases hs : s ≤ a
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)

lemma endDepth_zero (D : TubeFace) (w : ℂ) : endDepth D 0 w = if isVertical D then -logNorm (transitionAtZero w) else -2 * logNorm w := by
  unfold endDepth; split_ifs <;> rfl
lemma endDepth_one (D : TubeFace) (w : ℂ) : endDepth D 1 w = if isVertical D then -logNorm (transitionAtInfinity w) else 2 * logNorm w := by
  unfold endDepth; split_ifs <;> rfl
lemma endDepth_two (D : TubeFace) (w : ℂ) : endDepth D 2 w = -logNorm (localCoordAtOne w) := by
  unfold endDepth; split_ifs <;> rfl

def innerRadius (M : ℝ) : ℝ := Real.exp (-M) / 2
def outerRadius (M : ℝ) : ℝ := 2 * Real.exp M

lemma innerRadius_pos (M : ℝ) : 0 < innerRadius M := by unfold innerRadius; positivity
lemma innerRadius_le_half (M : ℝ) (hM : 0 ≤ M) : innerRadius M ≤ 1 / 2 := by
  unfold innerRadius; have := Real.exp_le_one_iff.2 (show -M ≤ 0 by linarith); linarith

lemma lt_neg_log_of_lt_exp_neg {x M : ℝ} (hx : 0 < x) (h : x < Real.exp (-M)) : M < -Real.log x := by
  have := Real.log_lt_log hx h; rw [Real.log_exp] at this; linarith

lemma norm_bounds_of_endDepth_lt (D : TubeFace) (M : ℝ) (hM : 0 ≤ M) (w : ℂ) (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    (h : ∀ j, endDepth D j w < M) : innerRadius M ≤ ‖w‖ ∧ ‖w‖ ≤ outerRadius M ∧ innerRadius M ≤ ‖w - 1‖ := by
  have hr := innerRadius_le_half M hM
  have hr0 := innerRadius_pos M
  have heM : 1 ≤ Real.exp M := Real.one_le_exp hM
  have hw : 0 < ‖w‖ := norm_pos_iff.2 hw0
  refine ⟨?_, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have h0 := h 0
    rw [endDepth_zero] at h0
    split_ifs at h0 with hv
    · have h2w : ‖(2 : ℂ) - w‖ ≥ 1 := by
        have := norm_sub_norm_le (2 : ℂ) w; simp at this; linarith
      have hv0 : ‖transitionAtZero w‖ ≤ 2 * ‖w‖ := by
        unfold transitionAtZero; rw [norm_div, norm_mul]; simp only [Complex.norm_ofNat]
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have hv0p : 0 < ‖transitionAtZero w‖ := by
        unfold transitionAtZero; rw [norm_div, norm_mul]; simp only [Complex.norm_ofNat]
        exact div_pos (by positivity) (by linarith)
      have : 2 * ‖w‖ < Real.exp (-M) := by unfold innerRadius at hlt; linarith
      have := lt_neg_log_of_lt_exp_neg hv0p (lt_of_le_of_lt hv0 this)
      unfold logNorm at h0; linarith
    · have : M < -Real.log ‖w‖ := lt_neg_log_of_lt_exp_neg hw (by unfold innerRadius at hlt; linarith [Real.exp_pos (-M)])
      unfold logNorm at h0
      have : 0 ≤ -Real.log ‖w‖ := by linarith
      linarith
  · by_contra hlt
    push Not at hlt
    have h1 := h 1
    rw [endDepth_one] at h1
    have hR : 2 * Real.exp M < ‖w‖ := hlt
    have hwbig : 2 ≤ ‖w‖ := by linarith
    split_ifs at h1 with hv
    · have h2w : ‖w‖ ≤ ‖2 * w - 1‖ := by
        have := norm_sub_norm_le (2 * w) 1; rw [norm_mul] at this; simp at this; linarith
      have hvi : ‖transitionAtInfinity w‖ ≤ 2 / ‖w‖ := by
        unfold transitionAtInfinity; rw [norm_div]; simp only [Complex.norm_ofNat]
        exact div_le_div_of_nonneg_left (by norm_num) hw h2w
      have hvip : 0 < ‖transitionAtInfinity w‖ := by
        unfold transitionAtInfinity; rw [norm_div]; simp only [Complex.norm_ofNat]
        exact div_pos (by norm_num) (by linarith)
      have : 2 / ‖w‖ < Real.exp (-M) := by
        rw [div_lt_iff₀ hw, Real.exp_neg]
        have h3 : Real.exp M * (2 / Real.exp M) = 2 := by field_simp
        have h4 : 2 < (Real.exp M)⁻¹ * ‖w‖ := by
          rw [inv_mul_eq_div, lt_div_iff₀ (Real.exp_pos M)]; nlinarith
        linarith
      have := lt_neg_log_of_lt_exp_neg hvip (lt_of_le_of_lt hvi this)
      unfold logNorm at h1; linarith
    · unfold logNorm at h1
      have : Real.log (Real.exp M) < Real.log ‖w‖ := Real.log_lt_log (Real.exp_pos M) (by linarith)
      rw [Real.log_exp] at this; linarith
  · by_contra hlt
    push Not at hlt
    have h2 := h 2
    rw [endDepth_two] at h2
    have hw1s : ‖w - 1‖ < 1 / 2 := by linarith
    have hwp : 1 ≤ ‖w + 1‖ := by
      have : w + 1 = 2 - (1 - w) := by ring
      rw [this]
      have h3 := norm_sub_norm_le (2 : ℂ) (1 - w); rw [norm_sub_rev 1 w] at h3; simp at h3; linarith
    have hw1p : 0 < ‖w - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hw1)
    have hX : ‖localCoordAtOne w‖ ≤ 2 * ‖w - 1‖ := by
      unfold localCoordAtOne; rw [norm_div, norm_mul]; simp only [Complex.norm_ofNat]
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hXp : 0 < ‖localCoordAtOne w‖ := by
      unfold localCoordAtOne; rw [norm_div, norm_mul]; simp only [Complex.norm_ofNat]
      exact div_pos (by positivity) (by linarith)
    have : 2 * ‖w - 1‖ < Real.exp (-M) := by unfold innerRadius at hlt; linarith
    have := lt_neg_log_of_lt_exp_neg hXp (lt_of_le_of_lt hX this)
    unfold logNorm at h2; linarith

def boundedNeighbourDepthBase (c : ConstantChoice) (S : ℝ) : Set ℂ := ⋃ D : TubeFace, {w | w ≠ 0 ∧ w ≠ 1 ∧ ∀ j, c.neighbourDepth D j w ≤ S}

lemma ne_zero_and_ne_one_of_mem_boundedNeighbourDepthBase (c : ConstantChoice) (S : ℝ) : ∀ w ∈ boundedNeighbourDepthBase c S, w ≠ 0 ∧ w ≠ 1 := by
  intro w hw; simp only [boundedNeighbourDepthBase, mem_iUnion, mem_setOf_eq] at hw
  obtain ⟨_, h0, h1, _⟩ := hw; exact ⟨h0, h1⟩

lemma isCompact_boundedNeighbourDepthBase (c : ConstantChoice) (S : ℝ) (hs1 : 0 ≤ c.initialDepth)
    (hsm : ∀ D : TubeFace, ∀ w : ℂ, w ≠ 0 → w ≠ 1 → ∀ j, IsSmoothNear (fun w => smoothRamp c.initialDepth (endDepth D j w)) w) :
    IsCompact (boundedNeighbourDepthBase c S) := by
  apply isCompact_iUnion
  intro D
  set M := max (S + 1) (c.initialDepth + 1) + 1
  have hM : 0 ≤ M := by have := le_max_right (S + 1) (c.initialDepth + 1); linarith
  set Bs : Set ℂ := {w | innerRadius M ≤ ‖w‖ ∧ ‖w‖ ≤ outerRadius M ∧ innerRadius M ≤ ‖w - 1‖}
  have hBc : IsCompact Bs := by
    apply (isCompact_closedBall (0 : ℂ) (outerRadius M)).of_isClosed_subset
    · apply IsClosed.inter (isClosed_le continuous_const continuous_norm)
      apply IsClosed.inter (isClosed_le continuous_norm continuous_const)
      exact isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
    · intro w hw; simp only [mem_closedBall, dist_zero_right]; exact hw.2.1
  have hB0 : ∀ w ∈ Bs, w ≠ 0 ∧ w ≠ 1 := by
    intro w hw
    have := innerRadius_pos M
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := hw.1; rw [h, norm_zero] at this; linarith
    · have := hw.2.2; rw [h, sub_self, norm_zero] at this; linarith
  have heq : {w | w ≠ 0 ∧ w ≠ 1 ∧ ∀ j, c.neighbourDepth D j w ≤ S} = ⋂ j, (Bs ∩ (fun w => c.neighbourDepth D j w) ⁻¹' Iic S) := by
    ext w
    simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_Iic]
    constructor
    · rintro ⟨h0, h1, hj⟩
      have hB : w ∈ Bs := by
        apply norm_bounds_of_endDepth_lt D M hM w h0 h1
        intro j
        by_contra hc
        push Not at hc
        have := hj j
        unfold ConstantChoice.neighbourDepth at this
        rw [smoothRamp_eq_self_of_add_one_le (by have := le_max_right (S + 1) (c.initialDepth + 1); linarith)] at this
        have := le_max_left (S + 1) (c.initialDepth + 1); linarith
      exact fun j => ⟨hB, hj j⟩
    · intro h
      exact ⟨(hB0 w (h 0).1).1, (hB0 w (h 0).1).2, fun j => (h j).2⟩
  rw [heq]
  apply hBc.of_isClosed_subset _ (fun w hw => (mem_iInter.1 hw 0).1)
  apply isClosed_iInter
  intro j
  have hco : ContinuousOn (fun w => c.neighbourDepth D j w) Bs := by
    intro w hw
    exact ((hsm D w (hB0 w hw).1 (hB0 w hw).2 j).self_of_nhds.continuousAt).continuousWithinAt
  exact hco.preimage_isClosed_of_isClosed hBc.isClosed isClosed_Iic

lemma one_le_faceMultiplicity_and_le_two (D : TubeFace) : 1 ≤ faceMultiplicity D ∧ faceMultiplicity D ≤ 2 := by
  unfold faceMultiplicity; split_ifs <;> norm_num

lemma norm_fst_le_exp_neg_tubeLogWeight (c : ConstantChoice) (D : TubeFace) (p : ComplexTwoSpace) (hs1 : 0 ≤ c.initialDepth) (hp : p.1 ≠ 0)
    (hr : 0 ≤ tubeLogWeight c.initialDepth D p) : ‖p.1‖ ≤ Real.exp (-(tubeLogWeight c.initialDepth D p / 2)) := by
  have hg : rampedDepthCorrection c.initialDepth D p.2 ≤ 0 := by
    unfold rampedDepthCorrection; have := smoothRamp_nonneg (a := c.initialDepth) (s := endDepth D (if isVertical D then 2 else 1) p.2) hs1; linarith
  obtain ⟨h1, h2⟩ := one_le_faceMultiplicity_and_le_two D
  have hraw : tubeLogWeight c.initialDepth D p = faceMultiplicity D * (-logNorm p.1 + rampedDepthCorrection c.initialDepth D p.2) := rfl
  have hx : tubeLogWeight c.initialDepth D p / 2 ≤ -logNorm p.1 := by
    have hin : 0 ≤ -logNorm p.1 + rampedDepthCorrection c.initialDepth D p.2 := by
      by_contra hneg; push Not at hneg
      have : faceMultiplicity D * (-logNorm p.1 + rampedDepthCorrection c.initialDepth D p.2) < 0 := mul_neg_of_pos_of_neg (by linarith) hneg
      linarith
    have : tubeLogWeight c.initialDepth D p ≤ 2 * (-logNorm p.1 + rampedDepthCorrection c.initialDepth D p.2) := by
      rw [hraw]; exact mul_le_mul_of_nonneg_right h2 hin
    linarith
  have hp' : 0 < ‖p.1‖ := norm_pos_iff.2 hp
  rw [← Real.exp_log hp']
  apply Real.exp_le_exp.2
  unfold logNorm at hx; linarith

end MonopoleEquations.TubeChartEstimates
