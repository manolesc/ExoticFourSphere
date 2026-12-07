import MonopoleEquations.CollarDepthCharts.BubbleGluingConstructions
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.TubeDepthCorners

structure ConstantBounds (k : Parameters) (s1 : ℝ) : Prop where
  cutoffRadius_pos : 0 < k.cutoffRadius
  cutoffRadius_lt : k.cutoffRadius < 1 / 1000
  tubeRadius_pos : 0 < tubeRadius k
  tubeRadius_lt : tubeRadius k < k.cutoffRadius ^ 4 / 1000
  three_le_depthThreshold : 3 ≤ depthThreshold k
  two_mul_depthThreshold_add_two_le : 2 * depthThreshold k + 2 ≤ s1
  exp_neg_half_le : Real.exp (-(s1 / 2)) ≤ tubeRadius k ^ 2 * k.cutoffRadius / 100

structure TubeChartFacts (c : ConstantChoice) : Prop where
  tubeAtlas_parameters : TubeAtlas c.parameters
  constantBounds : ConstantBounds c.parameters c.initialDepth
  isSmoothNear_rampedDepthCorrection : ∀ D : TubeFace, ∀ a, 1 ≤ a → ∀ w : ℂ, w ≠ 0 → w ≠ 1 → IsSmoothNear (rampedDepthCorrection a D) w
  mem_tubeDomain_of_le_tubeLogWeight : ∀ D : TubeFace, ∀ p : ComplexTwoSpace, p.1 ≠ 0 → p.2 ≠ 0 → p.2 ≠ 1 → c.initialDepth - 1 ≤ tubeLogWeight (depthThreshold c.parameters) D p →
    p ∈ tubeDomain c.parameters D ∧ relativeNormalSize c.parameters D p ≤ tubeRadius c.parameters / 2
  extendByZero_tubeChart : ∀ D : TubeFace, ∀ g : ComplexTwoSpace → ℝ, ∀ p ∈ tubeDomain c.parameters D, extendByZero c.parameters D g (tubeChart c.parameters D p) = g p

lemma three_le_depthThreshold {k : Parameters} (h0 : 0 < k.cutoffRadius) (h1 : k.cutoffRadius < 1 / 1000) : 3 ≤ depthThreshold k := by
  unfold depthThreshold
  have h2 : (2 : ℝ) ≤ Real.log (10 / k.cutoffRadius) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have e1 := Real.exp_one_lt_d9
    have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have e3 : (10000 : ℝ) ≤ 10 / k.cutoffRadius := by rw [le_div_iff₀ h0]; linarith
    have e4 := Real.exp_pos 1
    nlinarith
  linarith

theorem eventually_tubeChartFacts [Fact DepthFunctionProperties] : ∀ᶠ c in constantChoiceFilter, TubeChartFacts c := by
  have h0 := (Fact.out : DepthFunctionProperties)
  unfold DepthFunctionProperties at h0
  have hB : ∀ᶠ c in constantChoiceFilter, 0 < c.parameters.cutoffRadius → Real.exp (-(c.initialDepth / 2)) ≤ tubeRadius c.parameters ^ 2 * c.parameters.cutoffRadius / 100 := by
    rw [eventually_constantChoiceFilter_iff]
    refine Eventually.of_forall fun k => ?_
    by_cases hc : 0 < k.cutoffRadius
    · have hε : 0 < tubeRadius k ^ 2 * k.cutoffRadius / 100 := by unfold tubeRadius; positivity
      filter_upwards [Filter.eventually_ge_atTop (-2 * Real.log (tubeRadius k ^ 2 * k.cutoffRadius / 100))] with s1 hs
      refine Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
        Eventually.of_forall fun _ => Eventually.of_forall fun _ => fun _ => ?_
      calc Real.exp (-(s1 / 2)) ≤ Real.exp (Real.log (tubeRadius k ^ 2 * k.cutoffRadius / 100)) :=
            Real.exp_le_exp.2 (by linarith)
        _ = _ := Real.exp_log hε
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
        Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
        fun h => absurd h hc
  filter_upwards [h0, hB] with c h hb
  obtain ⟨hP, h2, -, -, -, -, -, -, -, hD⟩ := h
  have hS := hP.isSmall
  obtain ⟨hc0, hc1, -, hd⟩ := hS
  refine ⟨hP, ⟨hc0, hc1, Real.exp_pos _, by unfold tubeRadius; linarith, three_le_depthThreshold hc0 hc1, h2, hb hc0⟩,
    fun D a ha w h0 h1 => ((hD D).1 a ha w h0 h1).1, fun D => (hD D).2.1,
    fun D => (hD D).2.2.2.2.2⟩

lemma smoothStep_of_nonpos {x : ℝ} (h : x ≤ 0) : smoothStep x = 0 := Real.smoothTransition.zero_of_nonpos h
lemma smoothStep_of_one_le {x : ℝ} (h : 1 ≤ x) : smoothStep x = 1 := Real.smoothTransition.one_of_one_le h
lemma smoothRamp_of_le {a s : ℝ} (h : s ≤ a) : smoothRamp a s = 0 := by
  simp [smoothRamp, smoothStep_of_nonpos (by linarith : s - a ≤ 0)]
lemma smoothRamp_of_add_one_le {a s : ℝ} (h : a + 1 ≤ s) : smoothRamp a s = s := by
  simp [smoothRamp, smoothStep_of_one_le (by linarith : 1 ≤ s - a)]
lemma smoothRamp_nonneg {a s : ℝ} (ha : 0 ≤ a) : 0 ≤ smoothRamp a s := by
  rcases le_or_gt s a with h | h
  · rw [smoothRamp_of_le h]
  · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)
lemma smoothRamp_le_max {a s : ℝ} (ha : 0 ≤ a) : smoothRamp a s ≤ max s 0 := by
  rcases le_or_gt s a with h | h
  · rw [smoothRamp_of_le h]; exact le_max_right _ _
  · unfold smoothRamp
    calc s * smoothStep (s - a) ≤ s * 1 :=
          mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (by linarith)
      _ ≤ max s 0 := by rw [mul_one]; exact le_max_left _ _

def verticalTubeDepth (a : ℝ) (p : ComplexTwoSpace) : ℝ := -2 * logNorm p.1 - smoothRamp a (-logNorm (localCoordAtOne p.2))
def horizontalTubeDepth (a : ℝ) (p : ComplexTwoSpace) : ℝ := -logNorm p.1 - smoothRamp a (2 * logNorm p.2) / 2

lemma tubeLogWeight_of_isVertical {a : ℝ} {D : TubeFace} (hD : isVertical D = true) (p : ComplexTwoSpace) : tubeLogWeight a D p = verticalTubeDepth a p := by
  simp [tubeLogWeight, faceMultiplicity, rampedDepthCorrection, endDepth, hD, verticalTubeDepth]; ring
lemma tubeLogWeight_of_not_isVertical {a : ℝ} {D : TubeFace} (hD : isVertical D = false) (p : ComplexTwoSpace) : tubeLogWeight a D p = horizontalTubeDepth a p := by
  simp [tubeLogWeight, faceMultiplicity, rampedDepthCorrection, endDepth, hD, horizontalTubeDepth]; ring
lemma endDepth_of_isVertical {D : TubeFace} (hD : isVertical D = true) (w : ℂ) :
    endDepth D 0 w = -logNorm (transitionAtZero w) ∧ endDepth D 1 w = -logNorm (transitionAtInfinity w) ∧ endDepth D 2 w = -logNorm (localCoordAtOne w) := by
  simp [endDepth, hD]
lemma endDepth_of_not_isVertical {D : TubeFace} (hD : isVertical D = false) (w : ℂ) :
    endDepth D 0 w = -2 * logNorm w ∧ endDepth D 1 w = 2 * logNorm w ∧ endDepth D 2 w = -logNorm (localCoordAtOne w) := by
  simp [endDepth, hD]
lemma tubeDomain_of_isVertical {k : Parameters} {D : TubeFace} (hD : isVertical D = true) : tubeDomain k D = verticalTubeDomain k := by
  cases D <;> simp_all [isVertical, tubeDomain]
lemma tubeDomain_of_not_isVertical {k : Parameters} {D : TubeFace} (hD : isVertical D = false) : tubeDomain k D = horizontalTubeDomain k := by
  cases D <;> simp_all [isVertical, tubeDomain]
lemma relativeNormalSize_of_isVertical {k : Parameters} {D : TubeFace} (hD : isVertical D = true) (p : ComplexTwoSpace) :
    relativeNormalSize k D p = ‖p.1‖ / Real.sqrt (k.interpolatedNorm p.2) := by
  cases D <;> simp_all [isVertical, relativeNormalSize]
lemma relativeNormalSize_of_not_isVertical {k : Parameters} {D : TubeFace} (hD : isVertical D = false) (p : ComplexTwoSpace) :
    relativeNormalSize k D p = ‖p.1‖ * max 1 ‖p.2‖ := by
  cases D <;> simp_all [isVertical, relativeNormalSize]

lemma tubeLogWeight_sub_le_add_one_or_neg (D : TubeFace) (p : ComplexTwoSpace) {s0' s1 : ℝ} (h0 : 0 ≤ s0') :
    tubeLogWeight s1 D p - tubeLogWeight s0' D p ≤ s1 + 1 ∨ s1 < 0 := by
  rcases lt_or_ge s1 0 with h | h
  · exact Or.inr h
  left
  have key : ∀ b : ℝ, smoothRamp s0' b - smoothRamp s1 b ≤ s1 + 1 := by
    intro b
    have n0 := smoothRamp_nonneg (s := b) h0
    have n1 := smoothRamp_nonneg (s := b) h
    have l0 := smoothRamp_le_max (s := b) h0
    rcases le_or_gt (s1 + 1) b with hb | hb
    · rw [smoothRamp_of_add_one_le hb]
      have : smoothRamp s0' b ≤ b := le_trans l0 (max_le le_rfl (by linarith))
      linarith
    · have : smoothRamp s0' b ≤ s1 + 1 := le_trans l0 (max_le hb.le (by linarith))
      linarith
  rcases Bool.eq_false_or_eq_true (isVertical D) with hD | hD
  · rw [tubeLogWeight_of_isVertical hD, tubeLogWeight_of_isVertical hD]; unfold verticalTubeDepth; linarith [key (-logNorm (localCoordAtOne p.2))]
  · rw [tubeLogWeight_of_not_isVertical hD, tubeLogWeight_of_not_isVertical hD]; unfold horizontalTubeDepth; linarith [key (2 * logNorm p.2)]

section
variable {c : ConstantChoice}
lemma tubeDepth_eq_smoothStep_mul (D : TubeFace) (p : ComplexTwoSpace) : c.tubeDepth D p = smoothStep (tubeLogWeight (depthThreshold c.parameters) D p - c.initialDepth) * tubeLogWeight c.initialDepth D p := rfl
lemma tubeDepth_eq_tubeLogWeight_of_add_one_le {D : TubeFace} {p : ComplexTwoSpace} (h : c.initialDepth + 1 ≤ tubeLogWeight (depthThreshold c.parameters) D p) : c.tubeDepth D p = tubeLogWeight c.initialDepth D p := by
  rw [tubeDepth_eq_smoothStep_mul, smoothStep_of_one_le (by linarith), one_mul]
lemma tubeDepth_eq_zero_of_le {D : TubeFace} {p : ComplexTwoSpace} (h : tubeLogWeight (depthThreshold c.parameters) D p ≤ c.initialDepth) : c.tubeDepth D p = 0 := by
  rw [tubeDepth_eq_smoothStep_mul, smoothStep_of_nonpos (by linarith), zero_mul]
lemma tubeDepth_eq_smoothRamp {E : TubeFace} {p : ComplexTwoSpace} {b : ℝ} (h0 : tubeLogWeight (depthThreshold c.parameters) E p = b)
    (h1 : c.initialDepth < b → tubeLogWeight c.initialDepth E p = b) : c.tubeDepth E p = smoothRamp c.initialDepth b := by
  rcases le_or_gt b c.initialDepth with hb | hb
  · rw [tubeDepth_eq_zero_of_le (by rw [h0]; exact hb), smoothRamp_of_le hb]
  · rw [tubeDepth_eq_smoothStep_mul, h0, h1 hb]; unfold smoothRamp; ring

lemma tubeLogWeight_depthThreshold_le (G : TubeChartFacts c) (D : TubeFace) (p : ComplexTwoSpace) : tubeLogWeight (depthThreshold c.parameters) D p ≤ tubeLogWeight c.initialDepth D p := by
  have key : ∀ b : ℝ, smoothRamp c.initialDepth b ≤ smoothRamp (depthThreshold c.parameters) b := by
    intro b
    have hs := G.constantBounds.two_mul_depthThreshold_add_two_le; have h3 := G.constantBounds.three_le_depthThreshold
    rcases le_or_gt b c.initialDepth with hb | hb
    · rw [smoothRamp_of_le hb]; exact smoothRamp_nonneg (by linarith)
    · unfold smoothRamp
      exact mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by linarith)) (by linarith)
  rcases Bool.eq_false_or_eq_true (isVertical D) with hD | hD
  · rw [tubeLogWeight_of_isVertical hD, tubeLogWeight_of_isVertical hD]; unfold verticalTubeDepth; linarith [key (-logNorm (localCoordAtOne p.2))]
  · rw [tubeLogWeight_of_not_isVertical hD, tubeLogWeight_of_not_isVertical hD]; unfold horizontalTubeDepth; linarith [key (2 * logNorm p.2)]

lemma tubeDepth_nonneg (G : TubeChartFacts c) (D : TubeFace) (p : ComplexTwoSpace) : 0 ≤ c.tubeDepth D p := by
  rcases le_or_gt (tubeLogWeight (depthThreshold c.parameters) D p) c.initialDepth with h | h
  · rw [tubeDepth_eq_zero_of_le h]
  · rw [tubeDepth_eq_smoothStep_mul]
    have := tubeLogWeight_depthThreshold_le G D p; have := G.constantBounds.two_mul_depthThreshold_add_two_le; have := G.constantBounds.three_le_depthThreshold
    exact mul_nonneg (Real.smoothTransition.nonneg _) (by linarith)

lemma tubeDepth_le_max_zero (G : TubeChartFacts c) (D : TubeFace) (p : ComplexTwoSpace) : c.tubeDepth D p ≤ max 0 (tubeLogWeight c.initialDepth D p) := by
  rw [tubeDepth_eq_smoothStep_mul]
  rcases le_or_gt (tubeLogWeight c.initialDepth D p) 0 with h | h
  · have := tubeLogWeight_depthThreshold_le G D p; have := G.constantBounds.two_mul_depthThreshold_add_two_le; have := G.constantBounds.three_le_depthThreshold
    rw [smoothStep_of_nonpos (by linarith), zero_mul]; exact le_max_left _ _
  · calc smoothStep (tubeLogWeight (depthThreshold c.parameters) D p - c.initialDepth) * tubeLogWeight c.initialDepth D p ≤ 1 * tubeLogWeight c.initialDepth D p :=
          mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) h.le
      _ ≤ _ := by rw [one_mul]; exact le_max_right _ _
end

end MonopoleEquations.TubeDepthCorners
