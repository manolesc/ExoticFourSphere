import MonopoleEquations.ControlledCharts.TubeAndCornerChartProperties
open scoped Topology
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ModelPotentialValues
open MonopoleEquations.BubbleGluing

lemma neighborFace_ne : ∀ (F : TubeFace) (j : Fin 3), neighborFace F j ≠ F := by decide

lemma neighborFace_injective : ∀ (F : TubeFace) (i j : Fin 3), neighborFace F i = neighborFace F j → i = j := by decide

theorem sum_apply_eq_add_of_eq_zero_off_pair {D E : TubeFace} (hD_ne : D ≠ E) (v : TubeFace → ℝ) (hv : ∀ F, F ≠ D → F ≠ E → v F = 0)
    (g : TubeFace → ℝ → ℝ) (hg : ∀ F, g F 0 = 0) : ∑ F, g F (v F) = g D (v D) + g E (v E) := by
  rw [← Finset.sum_pair (f := fun F => g F (v F)) hD_ne]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro F _ hF
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hF
  rw [hv F hF.1 hF.2, hg]

theorem sum_neighborFace_eq_add_of_eq_zero_off_pair {D E : TubeFace} {j0 j' : Fin 3} (hE : neighborFace D j0 = E) (hD : neighborFace E j' = D) (v : TubeFace → ℝ)
    (hv : ∀ F, F ≠ D → F ≠ E → v F = 0) (g : TubeFace → Fin 3 → ℝ → ℝ → ℝ)
    (hg1 : ∀ F j y, g F j 0 y = 0) (hg2 : ∀ F j x, g F j x 0 = 0) :
    ∑ F, ∑ j, g F j (v F) (v (neighborFace F j)) = g D j0 (v D) (v E) + g E j' (v E) (v D) := by
  have hD_ne : D ≠ E := fun h => neighborFace_ne D j0 (hE.trans h.symm)
  have e := sum_apply_eq_add_of_eq_zero_off_pair hD_ne v hv (fun F x => ∑ j, g F j x (v (neighborFace F j))) (fun F => by simp [hg1])
  rw [e]
  congr 1
  · rw [Finset.sum_eq_single j0]
    · rw [hE]
    · intro j _ hj
      rw [hv (neighborFace D j) (neighborFace_ne D j) (fun h => hj (neighborFace_injective D j j0 (h.trans hE.symm))), hg2]
    · simp
  · rw [Finset.sum_eq_single j']
    · rw [hD]
    · intro j _ hj
      rw [hv (neighborFace E j) (fun h => hj (neighborFace_injective E j j' (h.trans hD.symm))) (neighborFace_ne E j), hg2]
    · simp

lemma selfInteractionTerm_zero (A t : ℝ) : selfInteractionTerm A t 0 = 0 := by
  unfold selfInteractionTerm; rw [add_zero]; by_cases hA : A = 0 <;> simp [hA]

lemma farInteractionTerm_zero (A t : ℝ) : farInteractionTerm A t 0 = 0 := by unfold farInteractionTerm; simp

lemma smoothStep_eq_zero_of_nonpos {x : ℝ} (h : x ≤ 0) : smoothStep x = 0 := Real.smoothTransition.zero_of_nonpos h

lemma smoothStep_eq_one_of_one_le {x : ℝ} (h : 1 ≤ x) : smoothStep x = 1 := Real.smoothTransition.one_of_one_le h

theorem exists_neighbourDepth_eq_zero_of_ne (c : ConstantChoice) (D : TubeFace) (w : ℂ) (hs : depthThreshold c.parameters ≤ c.initialDepth) (h2 : 2 < c.initialDepth)
    (hdb : ∀ j j', j ≠ j' → depthThreshold c.parameters ≤ endDepth D j w → endDepth D j' w ≤ 2) :
    ∃ j0, ∀ j, j ≠ j0 → c.neighbourDepth D j w = 0 := by
  by_cases h : ∃ j, c.neighbourDepth D j w ≠ 0
  · obtain ⟨j0, hj0⟩ := h
    refine ⟨j0, fun j hj => ?_⟩
    have hb : c.initialDepth < endDepth D j0 w := by
      by_contra hc; push Not at hc
      apply hj0; unfold ConstantChoice.neighbourDepth smoothRamp; rw [smoothStep_eq_zero_of_nonpos (by linarith), mul_zero]
    have := hdb j0 j (Ne.symm hj) (by linarith)
    unfold ConstantChoice.neighbourDepth smoothRamp; rw [smoothStep_eq_zero_of_nonpos (by linarith), mul_zero]
  · push Not at h; exact ⟨0, fun j _ => h j⟩

theorem overlapCorrection_eq (c : ConstantChoice) {D E : TubeFace} {j0 j' : Fin 3} (hE : neighborFace D j0 = E) (hD : neighborFace E j' = D) (u : ComplexTwoSpace)
    (hv : ∀ F, F ≠ D → F ≠ E → c.depthCutoff F u = 0)
    (hc : c.depthCutoff E u = 0 ∨ (c.depthCutoff D u = 1 ∧ extendByZero c.parameters E (tubeLogDensityRatio c.parameters E) u + extendByZero c.parameters E (fun p => pantsEndLogDensity E j' p.2) u =
       extendByZero c.parameters D (tubeLogDensityRatio c.parameters D) u + extendByZero c.parameters D (fun p => pantsEndLogDensity D j0 p.2) u)) :
    c.overlapCorrection u = c.depthCutoff D u * extendByZero c.parameters D (tubeLogDensityRatio c.parameters D) u + c.depthCutoff E u * extendByZero c.parameters D (fun p => pantsEndLogDensity D j0 p.2) u := by
  have hD_ne : D ≠ E := fun h => neighborFace_ne D j0 (hE.trans h.symm)
  have e1 := sum_apply_eq_add_of_eq_zero_off_pair hD_ne (fun F => c.depthCutoff F u) hv (fun F x => x * extendByZero c.parameters F (tubeLogDensityRatio c.parameters F) u) (by simp)
  have e2 := sum_neighborFace_eq_add_of_eq_zero_off_pair hE hD (fun F => c.depthCutoff F u) hv
    (fun F j x y => x * y * (extendByZero c.parameters (neighborFace F j) (tubeLogDensityRatio c.parameters (neighborFace F j)) u - extendByZero c.parameters F (fun p => pantsEndLogDensity F j p.2) u))
    (by simp) (by simp)
  simp only [hE, hD] at e1 e2
  unfold ConstantChoice.overlapCorrection
  rw [e1, e2]
  rcases hc with h | ⟨h1, h2⟩
  · rw [h]; ring
  · rw [h1]; linear_combination (c.depthCutoff E u / 2) * h2

theorem sum_selfInteractionTerm_add_farPotential_eq (c : ConstantChoice) (t : ℝ) {D E : TubeFace} {j0 j' : Fin 3} (hE : neighborFace D j0 = E) (hD : neighborFace E j' = D)
    (ht : cornerInTriangle E j' = cornerInTriangle D j0) (u : ComplexTwoSpace) (hv : ∀ F, F ≠ D → F ≠ E → c.depth F u = 0) :
    ∑ F, selfInteractionTerm c.lengthOffset t (c.depth F u) + c.farPotential t u = selfInteractionTerm c.lengthOffset t (c.depth D u) + selfInteractionTerm c.lengthOffset t (c.depth E u) +
      farInteractionTerm c.lengthOffset t (c.depth D u) + farInteractionTerm c.lengthOffset t (c.depth E u) + (if cornerInTriangle D j0 then farInteractionTerm c.lengthOffset t (c.depth D u + c.depth E u) -
        farInteractionTerm c.lengthOffset t (c.depth D u) - farInteractionTerm c.lengthOffset t (c.depth E u) else 0) := by
  have hD_ne : D ≠ E := fun h => neighborFace_ne D j0 (hE.trans h.symm)
  have e1 := sum_apply_eq_add_of_eq_zero_off_pair hD_ne (fun F => c.depth F u) hv (fun _ x => selfInteractionTerm c.lengthOffset t x) (fun _ => selfInteractionTerm_zero _ _)
  have e2 := sum_apply_eq_add_of_eq_zero_off_pair hD_ne (fun F => c.depth F u) hv (fun _ x => farInteractionTerm c.lengthOffset t x) (fun _ => farInteractionTerm_zero _ _)
  have e3 := sum_neighborFace_eq_add_of_eq_zero_off_pair hE hD (fun F => c.depth F u) hv
    (fun F j x y => if cornerInTriangle F j then farInteractionTerm c.lengthOffset t (x + y) - farInteractionTerm c.lengthOffset t x - farInteractionTerm c.lengthOffset t y else 0)
    (by intro F j y; simp [farInteractionTerm_zero]) (by intro F j x; simp [farInteractionTerm_zero])
  unfold ConstantChoice.farPotential
  rw [e1, e2, e3, ht]
  split_ifs <;> ring

theorem basePotential_eq_of_neighbourDepth_eq_zero (c : ConstantChoice) (t : ℝ) (D : TubeFace) (w : ℂ) (j0 : Fin 3) (h0 : ∀ j, j ≠ j0 → c.neighbourDepth D j w = 0)
    (hs3 : 0 ≤ c.terminalDepth) :
    c.basePotential t D w = pantsLogDensity w + (-(smoothStep (c.neighbourDepth D j0 w - c.terminalDepth) * pantsEndLogDensity D j0 w) + selfInteractionTerm c.lengthOffset t (c.neighbourDepth D j0 w) +
      if cornerInTriangle D j0 then 0 else farInteractionTerm c.lengthOffset t (c.neighbourDepth D j0 w)) := by
  unfold ConstantChoice.basePotential
  congr 1
  rw [Finset.sum_eq_single j0]
  · intro j _ hj
    rw [h0 j hj, smoothStep_eq_zero_of_nonpos (by linarith), selfInteractionTerm_zero, farInteractionTerm_zero]; simp
  · simp

theorem triangularEndDepthSum_eq_of_neighbourDepth_eq_zero (c : ConstantChoice) (D : TubeFace) (w : ℂ) (j0 : Fin 3) (h0 : ∀ j, j ≠ j0 → c.neighbourDepth D j w = 0) :
    c.triangularEndDepthSum D w = if cornerInTriangle D j0 then c.neighbourDepth D j0 w else 0 := by
  unfold ConstantChoice.triangularEndDepthSum
  rw [Finset.sum_eq_single j0]
  · intro j _ hj
    rw [h0 j hj]; simp
  · simp

lemma faceMultiplicity_eq_one_or_two (D : TubeFace) : faceMultiplicity D = 1 ∨ faceMultiplicity D = 2 := by
  unfold faceMultiplicity; split_ifs <;> simp

lemma norm_le_exp_of_le_neg_mul_logNorm (x : ℂ) (hx : x ≠ 0) (m : ℝ) (hm : m = 1 ∨ m = 2) (s : ℝ) (hs : 0 ≤ s) (h : s ≤ -(m * logNorm x)) :
    ‖x‖ ≤ Real.exp (-s / 2) := by
  have hl : Real.log ‖x‖ ≤ -s / 2 := by
    unfold logNorm at h
    rcases hm with rfl | rfl <;> linarith
  calc ‖x‖ = Real.exp (Real.log ‖x‖) := (Real.exp_log (norm_pos_iff.2 hx)).symm
    _ ≤ Real.exp (-s / 2) := Real.exp_le_exp.2 hl

end MonopoleEquations.ModelPotentialValues
