import MonopoleEquations.ControlledCharts.DepthSmoothness
open scoped Manifold ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.TubeDepthCorners

lemma exp_neg_depthThreshold_le {k : Parameters} (hc : 0 < k.cutoffRadius) : Real.exp (-(depthThreshold k)) ≤ k.cutoffRadius / 10 := by
  unfold depthThreshold
  rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have : 0 ≤ k.cutoffRadius / 10 := by positivity
  nlinarith

section
variable {c : ConstantChoice} (G : TubeChartFacts c)
include G

lemma relativeNormalSize_pos_and_neg_log_le_tubeLogWeight (D : TubeFace) {q : ComplexTwoSpace} (hq : q ∈ tubeDomain c.parameters D) :
    0 < relativeNormalSize c.parameters D q ∧ (relativeNormalSize c.parameters D q ≤ 1 → -Real.log (relativeNormalSize c.parameters D q) ≤ tubeLogWeight (depthThreshold c.parameters) D q) := by
  have N := G.constantBounds; have h03 := N.three_le_depthThreshold
  obtain ⟨h1, h2, h3⟩ := ne_zero_and_snd_ne_one_of_mem_tubeDomain hq
  have hn : 0 < ‖q.1‖ := norm_pos_iff.2 h1
  rcases Bool.eq_false_or_eq_true (isVertical D) with hD | hD
  · rw [relativeNormalSize_of_isVertical hD, tubeLogWeight_of_isVertical hD]
    rw [tubeDomain_of_isVertical hD] at hq
    have hLL : 0 < c.parameters.interpolatedNorm q.2 := by
      have h := hq.2.1
      have : 0 < Real.sqrt (c.parameters.interpolatedNorm q.2) := by
        by_contra hh; have := le_antisymm (not_lt.1 hh) (Real.sqrt_nonneg _)
        rw [this, mul_zero] at h; linarith
      exact Real.sqrt_pos.1 this
    have hpos : 0 < ‖q.1‖ / Real.sqrt (c.parameters.interpolatedNorm q.2) := div_pos hn (Real.sqrt_pos.2 hLL)
    refine ⟨hpos, fun hr1 => ?_⟩
    have hlog : Real.log (‖q.1‖ / Real.sqrt (c.parameters.interpolatedNorm q.2)) = logNorm q.1 - Real.log (c.parameters.interpolatedNorm q.2) / 2 := by
      rw [Real.log_div hn.ne' (Real.sqrt_pos.2 hLL).ne', Real.log_sqrt hLL.le]; rfl
    have hneg : Real.log (‖q.1‖ / Real.sqrt (c.parameters.interpolatedNorm q.2)) ≤ 0 := Real.log_nonpos hpos.le hr1
    have key : smoothRamp (depthThreshold c.parameters) (-logNorm (localCoordAtOne q.2)) ≤ -Real.log (c.parameters.interpolatedNorm q.2) := by
      rcases le_or_gt (-logNorm (localCoordAtOne q.2)) (depthThreshold c.parameters) with hb | hb
      · rw [smoothRamp_of_le hb]
        have := Real.log_nonpos hLL.le (interpolatedNorm_le_one N.cutoffRadius_pos N.cutoffRadius_lt q.2); linarith
      · have hX0 : localCoordAtOne q.2 ≠ 0 := ne_zero_of_lt_neg_logNorm (by linarith) hb
        have hXn : ‖localCoordAtOne q.2‖ < c.parameters.cutoffRadius / 10 := lt_of_lt_of_le (norm_lt_exp_neg_of_lt_neg_logNorm hb) (exp_neg_depthThreshold_le N.cutoffRadius_pos)
        have hw1 : ‖q.2 - 1‖ ≤ c.parameters.cutoffRadius := by
          have := norm_sub_one_le_of_norm_localCoordAtOne_le_one (by linarith [N.cutoffRadius_lt]) (add_one_ne_zero_of_localCoordAtOne_ne_zero hX0); linarith [N.cutoffRadius_pos]
        rw [interpolatedNorm_eq_norm_localCoordAtOne N.cutoffRadius_pos hw1]
        have := smoothRamp_le_max (a := depthThreshold c.parameters) (s := -logNorm (localCoordAtOne q.2)) (by linarith)
        rw [max_eq_left (by linarith)] at this
        unfold logNorm at this ⊢; linarith
    unfold verticalTubeDepth; linarith
  · rw [relativeNormalSize_of_not_isVertical hD, tubeLogWeight_of_not_isVertical hD]
    have hpos : 0 < ‖q.1‖ * max 1 ‖q.2‖ := mul_pos hn (lt_max_of_lt_left one_pos)
    refine ⟨hpos, fun _ => ?_⟩
    rw [Real.log_mul hn.ne' (lt_max_of_lt_left one_pos).ne']
    have ht := smoothRamp_le_max (a := depthThreshold c.parameters) (s := 2 * logNorm q.2) (by linarith)
    have hm : max (2 * logNorm q.2) 0 / 2 ≤ Real.log (max 1 ‖q.2‖) := by
      rcases le_total 1 ‖q.2‖ with h | h
      · rw [max_eq_right h]
        have : 0 ≤ logNorm q.2 := Real.log_nonneg h
        rw [max_eq_left (by linarith)]; unfold logNorm; linarith
      · rw [max_eq_left h, Real.log_one]
        have : logNorm q.2 ≤ 0 := Real.log_nonpos (norm_nonneg _) h
        rw [max_eq_right (by linarith)]; norm_num
    unfold horizontalTubeDepth logNorm at *; linarith
end

section
variable {c : ConstantChoice} (G : TubeChartFacts c)
include G

theorem isCompact_setOf_depth_le (S : ℝ) : IsCompact {u ∈ genericLocus | ∀ D, c.depth D u ≤ S} := by
  have N := G.constantBounds; have hd0 := N.tubeRadius_pos; have hdl := (tubeRadius_lt_thousandth_and_lt_cutoffRadius N).1; have h03 := N.three_le_depthThreshold; have h01 := N.two_mul_depthThreshold_add_two_le
  set M := max S (c.initialDepth + 1) + 1 with hM
  set m := min (tubeRadius c.parameters / 2) (Real.exp (-M)) with hmdef
  have hm0 : 0 < m := lt_min (by linarith) (Real.exp_pos _)
  have hm1 : m < tubeRadius c.parameters := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hm2 : m ≤ 1 := le_trans (min_le_left _ _) (by linarith)
  have hlogm : Real.log m ≤ -M := by
    have := Real.log_le_log hm0 (min_le_right (tubeRadius c.parameters / 2) (Real.exp (-M)))
    rwa [Real.log_exp] at this
  have hK := G.tubeAtlas_parameters.complementOfTubesIsCompact m hm0 hm1
  have hsub : {u ∈ genericLocus | ∀ D, c.depth D u ≤ S} =
      {u ∈ genericLocus | ∀ D : TubeFace, ∀ p ∈ tubeDomain c.parameters D, tubeChart c.parameters D p = u → m ≤ relativeNormalSize c.parameters D p} ∩
        (fun u (D : TubeFace) => c.depth D u) ⁻¹' {x | ∀ D, x D ≤ S} := by
    ext u
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨hu, hS⟩
      refine ⟨⟨hu, fun D p hp hpu => ?_⟩, hS⟩
      by_contra hlt
      have hlt' := not_le.1 hlt
      obtain ⟨hpos, hge⟩ := relativeNormalSize_pos_and_neg_log_le_tubeLogWeight G D hp
      have e1 := hge (by linarith)
      have e2 := Real.log_lt_log hpos hlt'
      have hS' := hS D
      rw [← hpu] at hS'
      unfold ConstantChoice.depth at hS'
      rw [G.extendByZero_tubeChart D _ p hp, tubeDepth_eq_tubeLogWeight_of_add_one_le (by linarith [le_max_right S (c.initialDepth + 1)])] at hS'
      have := tubeLogWeight_depthThreshold_le G D p
      linarith [le_max_left S (c.initialDepth + 1)]
    · rintro ⟨⟨hu, -⟩, hS⟩; exact ⟨hu, hS⟩
  rw [hsub]
  refine hK.of_isClosed_subset ?_ inter_subset_left
  apply ContinuousOn.preimage_isClosed_of_isClosed
  · exact continuousOn_pi.2 fun D u hu =>
      (isSmoothNear_depth G D hu.1).self_of_nhds.continuousAt.continuousWithinAt
  · exact hK.isClosed
  · have : {x : TubeFace → ℝ | ∀ D, x D ≤ S} = ⋂ D, {x | x D ≤ S} := by ext; simp
    rw [this]; exact isClosed_iInter fun D => isClosed_le (continuous_apply D) continuous_const
end
