import MonopoleEquations.ControlledCharts.DepthTubeDomainMembership
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LogNormDepthFunction
open MonopoleEquations.BubbleGluing

def initialDepthLowerBound (k : Parameters) : ℝ := max (2 * depthThreshold k + 2) (max (2 + depthThreshold k - 2 * Real.log (tubeRadius k / 2))
  (max (1 - 2 * Real.log (tubeRadius k / 2) - Real.log (k.cutoffRadius / 2)) (1 - Real.log (tubeRadius k / 2) + (depthThreshold k + 1) / 2)))

lemma contDiffAt_rampedDepthCorrection {a : ℝ} (ha : 0 ≤ a) (D : TubeFace) {y : ℂ} (h0 : y ≠ 0) (h1 : y ≠ 1) :
    ContDiffAt ℝ ∞ (rampedDepthCorrection a D) y := by
  show ContDiffAt ℝ ∞ (fun w => -smoothRamp a (endDepth D (if isVertical D then 2 else 1) w) / 2) y
  exact (rampCompSmoothAwayZeroOne_endDepth D _ a ha y h0 h1).neg.div_const 2

lemma faceMultiplicity_pos (D : TubeFace) : 0 < faceMultiplicity D := by unfold faceMultiplicity; split_ifs <;> norm_num

theorem depthFunction_properties_of_initialDepthLowerBound_le (c : ConstantChoice) (hk : TubeAtlas c.parameters) (hs : initialDepthLowerBound c.parameters ≤ c.initialDepth) (D : TubeFace) :
    (∀ a, 1 ≤ a → ∀ w : ℂ, w ≠ 0 → w ≠ 1 → IsSmoothNear (rampedDepthCorrection a D) w ∧ ∀ j, IsSmoothNear (fun w => smoothRamp a (endDepth D j w)) w) ∧
    (∀ p : ComplexTwoSpace, p.1 ≠ 0 → p.2 ≠ 0 → p.2 ≠ 1 → c.initialDepth - 1 ≤ tubeLogWeight (depthThreshold c.parameters) D p →
      p ∈ tubeDomain c.parameters D ∧ relativeNormalSize c.parameters D p ≤ tubeRadius c.parameters / 2) ∧
    (∀ p : ComplexTwoSpace, tubeLogWeight (depthThreshold c.parameters) D p ≤ tubeLogWeight c.initialDepth D p) ∧ IsOpen (c.deepLocus D) ∧
    (∀ w : ℂ, ∀ j j', j ≠ j' → depthThreshold c.parameters ≤ endDepth D j w → endDepth D j' w ≤ 2) ∧
    ∀ g : ComplexTwoSpace → ℝ, ∀ p ∈ tubeDomain c.parameters D, extendByZero c.parameters D g (tubeChart c.parameters D p) = g p := by
  obtain ⟨hc0, hc, -, -⟩ := hk.isSmall
  have hs0 := one_le_depthThreshold hc0 hc
  have b1 : 2 * depthThreshold c.parameters + 2 ≤ c.initialDepth := (le_max_left _ _).trans hs
  have b2 : 2 + depthThreshold c.parameters - 2 * Real.log (tubeRadius c.parameters / 2) ≤ c.initialDepth :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hs
  have b3 : 1 - 2 * Real.log (tubeRadius c.parameters / 2) - Real.log (c.parameters.cutoffRadius / 2) ≤ c.initialDepth :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hs
  have b4 : 1 - Real.log (tubeRadius c.parameters / 2) + (depthThreshold c.parameters + 1) / 2 ≤ c.initialDepth :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha w h0 h1
    have U : {y : ℂ | y ≠ 0} ∩ {y : ℂ | y ≠ 1} ∈ 𝓝 w := (isOpen_ne.inter isOpen_ne).mem_nhds ⟨h0, h1⟩
    refine ⟨?_, fun j => ?_⟩
    · filter_upwards [U] with y hy using contDiffAt_rampedDepthCorrection (by linarith) D hy.1 hy.2
    · filter_upwards [U] with y hy using rampCompSmoothAwayZeroOne_endDepth D j a (by linarith) y hy.1 hy.2
  · intro p h1 h2 h3 hr
    cases D
    all_goals first
      | exact mem_verticalTubeDomain_and_norm_div_le_of_depth hc0 hc b2 b3 p h1 h2 h3 hr
      | exact mem_horizontalTubeDomain_and_norm_mul_le_of_depth hc0 hc b4 p h1 h2 h3 hr
  · intro p
    unfold tubeLogWeight rampedDepthCorrection
    have := smoothRamp_le_smoothRamp_of_le (s := endDepth D (if isVertical D then 2 else 1) p.2) (by linarith : (0 : ℝ) ≤ depthThreshold c.parameters)
      (by linarith : depthThreshold c.parameters ≤ c.initialDepth)
    exact mul_le_mul_of_nonneg_left (by linarith) (faceMultiplicity_pos D).le
  · have hU : IsOpen ({p : ComplexTwoSpace | p.1 ≠ 0} ∩ ({p : ComplexTwoSpace | p.2 ≠ 0} ∩ {p : ComplexTwoSpace | p.2 ≠ 1})) :=
      (isOpen_ne.preimage continuous_fst).inter
        ((isOpen_ne.preimage continuous_snd).inter (isOpen_ne.preimage continuous_snd))
    have hcont : ContinuousOn (tubeLogWeight (depthThreshold c.parameters) D) ({p : ComplexTwoSpace | p.1 ≠ 0} ∩ ({p : ComplexTwoSpace | p.2 ≠ 0} ∩ {p : ComplexTwoSpace | p.2 ≠ 1})) := by
      intro p hp
      apply ContinuousAt.continuousWithinAt
      have e1 : ContinuousAt logNorm p.1 := (contDiffAt_logNorm hp.1).continuousAt
      have e2 : ContinuousAt (rampedDepthCorrection (depthThreshold c.parameters) D) p.2 := (contDiffAt_rampedDepthCorrection (by linarith) D hp.2.1 hp.2.2).continuousAt
      exact continuousAt_const.mul
        ((e1.comp continuous_fst.continuousAt).neg.add (e2.comp continuous_snd.continuousAt))
    have := hcont.isOpen_inter_preimage hU (isOpen_Ioi (a := c.initialDepth + 1))
    convert this using 1
    ext p; simp [ConstantChoice.deepLocus, and_assoc]
  · intro w j j' hj h
    unfold endDepth at h ⊢
    split_ifs at h ⊢
    · exact vertical_endDepth_le_two_of_depthThreshold_le hc0 hc w j j' hj h
    · exact horizontal_endDepth_le_two_of_depthThreshold_le hc0 hc w j j' hj h
  · intro g p hp
    have h : ∃ p' ∈ tubeDomain c.parameters D, tubeChart c.parameters D p' = tubeChart c.parameters D p := ⟨p, hp, rfl⟩
    unfold MonopoleEquations.BubbleGluing.extendByZero
    rw [dif_pos h]
    congr 1
    exact (hk.tubesAreOpenCharts D).2.2.1 h.choose_spec.1 hp h.choose_spec.2

end MonopoleEquations.LogNormDepthFunction

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.LogNormDepthFunction

theorem depthFunctionProperties [Fact EventuallyTubeAtlas] : DepthFunctionProperties := by
  unfold DepthFunctionProperties
  rw [eventually_constantChoiceFilter_iff]
  filter_upwards [(Fact.out : EventuallyTubeAtlas)] with k hk
  filter_upwards [eventually_ge_atTop (initialDepthLowerBound k)] with s1 hs1
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with A hA
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 10 ^ 6 by norm_num)] with r hr
  filter_upwards [eventually_ge_atTop (2 * s1 + 4)] with S2 hS2
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r1 hr1
  filter_upwards [eventually_ge_atTop (4 * S2)] with s3 hs3
  exact ⟨hk, (le_max_left _ _).trans hs1, hA, hr.1, hr.2, hS2, hr1.1, hr1.2, hs3,
    fun D => depthFunction_properties_of_initialDepthLowerBound_le ⟨k, s1, A, r, S2, r1, s3⟩ hk hs1 D⟩

instance instFactDepthFunctionPropertiesOfEventuallyTubeAtlas [Fact EventuallyTubeAtlas] : Fact DepthFunctionProperties := ⟨depthFunctionProperties⟩

end MonopoleEquations.BubbleGluing
