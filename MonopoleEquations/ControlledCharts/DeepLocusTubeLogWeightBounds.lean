import MonopoleEquations.ControlledCharts.GluedFrameCarrying
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FoldingMapLogDeterminant
open MonopoleEquations MonopoleEquations.BubbleGluing

lemma smoothRamp_eq_zero_of_le {a s : ℝ} (h : s ≤ a) : smoothRamp a s = 0 := by
  simp [smoothRamp, Real.smoothTransition.zero_of_nonpos (by linarith : s - a ≤ 0)]

lemma smoothRamp_nonneg {a s : ℝ} (ha : 0 ≤ a) : 0 ≤ smoothRamp a s := by
  by_cases h : s ≤ a
  · rw [smoothRamp_eq_zero_of_le h]
  · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)

lemma lt_of_smoothRamp_pos {a s : ℝ} (h : 0 < smoothRamp a s) : a < s := by
  by_contra h'; rw [smoothRamp_eq_zero_of_le (not_lt.1 h')] at h; exact lt_irrefl _ h

lemma selfInteractionTerm_add_farInteractionTerm_symm (hP : ProfileFunctionProperties) {A L a b : ℝ} (hA : 0 < A) (hL : 0 ≤ L) (ha0 : 0 < A + a)
    (ha1 : (2 * L + 2 * A)⁻¹ * (A + a) < 1) (hb0 : 0 < A + b) (hb1 : (2 * L + 2 * A)⁻¹ * (A + b) < 1) :
    selfInteractionTerm A (2 * L + 2 * A)⁻¹ a + farInteractionTerm A (2 * L + 2 * A)⁻¹ b =
      selfInteractionTerm A (2 * L + 2 * A)⁻¹ (2 * L - b) + farInteractionTerm A (2 * L + 2 * A)⁻¹ (2 * L - a) := by
  set t := (2 * L + 2 * A)⁻¹ with ht_def
  have hM : 0 < 2 * L + 2 * A := by linarith
  have ht0 : 0 < t := inv_pos.2 hM
  have ht : t * (2 * L + 2 * A) = 1 := inv_mul_cancel₀ hM.ne'
  have htA : t * A < 1 := by nlinarith [mul_pos ht0 (by linarith : (0:ℝ) < 2 * L + A)]
  have e1 : t * (A + (2 * L - b)) = 1 - t * (A + b) := by linear_combination ht
  have e2 : 1 - t * (A + (2 * L - a)) = t * (A + a) := by linear_combination -ht
  have hb' : 0 < A + (2 * L - b) := by
    by_contra h; push_neg at h
    have : t * (2 * L + 2 * A) ≤ t * (A + b) := mul_le_mul_of_nonneg_left (by linarith) ht0.le
    linarith
  have hb'' : t * (A + (2 * L - b)) < 1 := by rw [e1]; linarith [mul_pos ht0 hb0]
  rw [hP.ownTerm_eq_sub_profile A t a hA ht0 htA ha0 ha1, hP.ownTerm_eq_sub_profile A t (2 * L - b) hA ht0 htA hb' hb'']
  simp only [farInteractionTerm]
  rw [e1, e2]; ring

lemma exists_triangularEndDepthSum_eq_ite {c : ConstantChoice} {D : TubeFace} (w : ℂ) (hs1 : 2 ≤ c.initialDepth) (hs0 : depthThreshold c.parameters ≤ c.initialDepth)
    (hone : ∀ (w : ℂ) (j j' : Fin 3), j ≠ j' → depthThreshold c.parameters ≤ endDepth D j w → endDepth D j' w ≤ 2) :
    ∃ j0, c.triangularEndDepthSum D w = if cornerInTriangle D j0 then c.neighbourDepth D j0 w else 0 := by
  by_cases h : ∃ j, c.initialDepth < endDepth D j w
  · obtain ⟨j0, hj0⟩ := h
    refine ⟨j0, ?_⟩
    unfold ConstantChoice.triangularEndDepthSum
    rw [Finset.sum_eq_single j0]
    · intro j _ hj
      have : endDepth D j w ≤ 2 := hone w j0 j (Ne.symm hj) (by linarith)
      simp [ConstantChoice.neighbourDepth, smoothRamp_eq_zero_of_le (by linarith : endDepth D j w ≤ c.initialDepth)]
    · simp
  · push_neg at h
    refine ⟨0, ?_⟩
    have h0 : ∀ j, c.neighbourDepth D j w = 0 := fun j => smoothRamp_eq_zero_of_le (h j)
    simp [ConstantChoice.triangularEndDepthSum, h0]

lemma triangularEndDepthSum_nonneg {c : ConstantChoice} {D : TubeFace} (w : ℂ) (hs1 : 0 ≤ c.initialDepth) : 0 ≤ c.triangularEndDepthSum D w := by
  unfold ConstantChoice.triangularEndDepthSum
  refine Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact smoothRamp_nonneg hs1
  · exact le_rfl

lemma tubeLogWeight_bounds_of_mem_deepLocus {c : ConstantChoice} {t : ℝ} {D : TubeFace} {p : ComplexTwoSpace} (hs1 : 2 ≤ c.initialDepth) (hA : 1 ≤ c.lengthOffset)
    (hs0 : 2 * depthThreshold c.parameters + 2 ≤ c.initialDepth) (hraw : tubeLogWeight (depthThreshold c.parameters) D p ≤ tubeLogWeight c.initialDepth D p)
    (hone : ∀ (w : ℂ) (j j' : Fin 3), j ≠ j' → depthThreshold c.parameters ≤ endDepth D j w → endDepth D j' w ≤ 2)
    (hlam : c.depth D (tubeChart c.parameters D p) = tubeLogWeight c.initialDepth D p) (hlamj : ∀ j, c.depth (neighborFace D j) (tubeChart c.parameters D p) = c.neighbourDepth D j p.2)
    (hp : p ∈ c.deepLocus D) (hreg : tubeChart c.parameters D p ∈ c.potentialDomain t) :
    0 < c.lengthOffset + tubeLogWeight c.initialDepth D p ∧ t * (c.lengthOffset + tubeLogWeight c.initialDepth D p) < 4 / 5 ∧ 0 < c.lengthOffset + (tubeLogWeight c.initialDepth D p + c.triangularEndDepthSum D p.2) ∧
      t * (c.lengthOffset + (tubeLogWeight c.initialDepth D p + c.triangularEndDepthSum D p.2)) < 4 / 5 := by
  have hd : c.initialDepth + 1 < tubeLogWeight (depthThreshold c.parameters) D p := hp.2.2.2
  have hlt := triangularEndDepthSum_nonneg (c := c) (D := D) p.2 (by linarith)
  obtain ⟨-, hR⟩ := hreg
  obtain ⟨h1, h2⟩ := hR D
  rw [hlam] at h1
  refine ⟨by linarith, h1, by linarith, ?_⟩
  have hs0' : depthThreshold c.parameters ≤ c.initialDepth := by linarith
  obtain ⟨j0, hj0⟩ := exists_triangularEndDepthSum_eq_ite (c := c) (D := D) p.2 hs1 hs0' hone
  rw [hj0]
  by_cases ht : cornerInTriangle D j0 = true
  · have := h2 j0 ht
    rw [hlam, hlamj j0] at this
    simp only [ht, if_true]
    linarith
  · simp only [ht]
    simpa using h1

end MonopoleEquations.FoldingMapLogDeterminant
