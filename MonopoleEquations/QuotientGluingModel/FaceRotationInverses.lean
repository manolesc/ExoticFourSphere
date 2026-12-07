import MonopoleEquations.QuotientGluingModel.FaceRotationSmoothness
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient Filter
noncomputable section
namespace MonopoleEquations.FaceFoldingNormalization
open MonopoleEquations.BubbleGluing

variable (g : GluingData)

theorem radialTwist_zero : g.twists.radialTwist 0 = 0 := g.twists.radialTwist_eq_zero 0 (by simp)

theorem exp_neg_ofReal_mul_I (x : ℝ) : exp (-(x : ℂ) * I) = exp (((-x : ℝ) : ℂ) * I) := by push_cast; ring_nf

theorem norm_mul_exp_neg_mul_I (w : ℂ) (x : ℝ) : ‖w * exp (-(x : ℂ) * I)‖ = ‖w‖ := by
  rw [exp_neg_ofReal_mul_I, norm_mul, norm_exp_ofReal_mul_I, mul_one]

theorem norm_mul_exp_mul_I (w : ℂ) (x : ℝ) : ‖w * exp ((x : ℂ) * I)‖ = ‖w‖ := by
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]

theorem contDiffAt_radialTwist_logNorm (w : ℂ) (hw : w ≠ 0) : ContDiffAt ℝ ∞ (fun w : ℂ => g.twists.radialTwist (logNorm w)) w :=
  g.twists.contDiff_radialTwist.contDiffAt.comp w (contDiffAt_logNorm w hw)

theorem faceRotateNeg_horizontalNeg_mem (w : ℂ) (hw : w ∈ complZeroOne) : faceRotateNeg g .horizontalNeg w ∈ complZeroOne := by
  refine ⟨mul_ne_zero hw.1 (exp_ne_zero _), fun h => hw.2 ?_⟩
  have hn : ‖w‖ = 1 := by
    have := congrArg norm h; simp only [faceRotateNeg] at this; rwa [norm_mul_exp_neg_mul_I, norm_one] at this
  have hl : logNorm w = 0 := by simp [logNorm, hn]
  simp only [faceRotateNeg, hl, radialTwist_zero, ofReal_zero, neg_zero, zero_mul, exp_zero, mul_one] at h
  exact h

theorem faceRotate_horizontalNeg_mem (w : ℂ) (hw : w ∈ complZeroOne) : faceRotate g .horizontalNeg w ∈ complZeroOne := by
  refine ⟨mul_ne_zero hw.1 (exp_ne_zero _), fun h => hw.2 ?_⟩
  have hn : ‖w‖ = 1 := by
    have := congrArg norm h; simp only [faceRotate] at this; rwa [norm_mul_exp_mul_I, norm_one] at this
  have hl : logNorm w = 0 := by simp [logNorm, hn]
  simp only [faceRotate, hl, radialTwist_zero, ofReal_zero, zero_mul, exp_zero, mul_one] at h
  exact h

theorem faceRotate_faceRotateNeg_horizontalNeg (w : ℂ) : faceRotate g .horizontalNeg (faceRotateNeg g .horizontalNeg w) = w := by
  simp only [faceRotate, faceRotateNeg]
  rw [logNorm_mul_exp_neg_mul_I, mul_assoc, ← exp_add, show -((g.twists.radialTwist (logNorm w) : ℝ) : ℂ) * I + (g.twists.radialTwist (logNorm w) : ℂ) * I = 0
    by ring, exp_zero, mul_one]

theorem faceRotateNeg_faceRotate_horizontalNeg (w : ℂ) : faceRotateNeg g .horizontalNeg (faceRotate g .horizontalNeg w) = w := by
  simp only [faceRotate, faceRotateNeg]
  rw [logNorm_mul_exp_mul_I, mul_assoc, ← exp_add, show ((g.twists.radialTwist (logNorm w) : ℝ) : ℂ) * I + -(g.twists.radialTwist (logNorm w) : ℂ) * I = 0
    by ring, exp_zero, mul_one]

theorem isSmoothWithInversePair_horizontalNeg (hP : g.CutoffProfileProperties) : IsSmoothWithInversePair (faceScale g .horizontalNeg) (faceRotateNeg g .horizontalNeg) (faceRotate g .horizontalNeg) := by
  refine ⟨fun w hw => ⟨?_, ?_, ?_, faceRotateNeg_horizontalNeg_mem g w hw, faceRotate_faceRotateNeg_horizontalNeg g w⟩, fun w hw => ⟨?_, faceRotate_horizontalNeg_mem g w hw, faceRotateNeg_faceRotate_horizontalNeg g w⟩⟩
  · have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => cutoffOneSubAtThreePoints w⁻¹) w :=
      (hP.contDiffAt_cutoffOneSub w⁻¹ (inv_ne_zero hw.1)).comp w (contDiffAt_inv ℝ hw.1)
    have h2 : ContDiffAt ℝ ∞ (fun w : ℂ => g.twists.radialTwist (logNorm w) / 2) w := (contDiffAt_radialTwist_logNorm g w hw.1).div_const 2
    exact (contDiffAt_const.mul h1).mul (contDiffAt_exp_neg_mul_I h2)
  · exact mul_ne_zero (mul_ne_zero (expNegDepth_ne_zero g) (hP.cutoffOneSub_ne_zero _ (inv_ne_zero hw.1) (inv_ne_one.mpr hw.2)))
      (exp_ne_zero _)
  · exact contDiffAt_id.mul (contDiffAt_exp_neg_mul_I (contDiffAt_radialTwist_logNorm g w hw.1))
  · exact contDiffAt_id.mul (contDiffAt_exp_mul_I (contDiffAt_radialTwist_logNorm g w hw.1))

theorem isSmoothWithInversePair_face (hP : g.CutoffProfileProperties) (D : TubeFace) : IsSmoothWithInversePair (faceScale g D) (faceRotateNeg g D) (faceRotate g D) := by
  cases D
  · exact isSmoothWithInversePair_ofReal_exp g (fun w hw => (hP.contDiffAt_neckProfiles w hw.1 hw.2).1)
  · exact isSmoothWithInversePair_ofReal_exp g (fun w hw => (hP.contDiffAt_neckProfiles w hw.1 hw.2).1)
  · exact isSmoothWithInversePair_ofReal_exp g (fun w hw => (hP.contDiffAt_neckProfiles w hw.1 hw.2).1)
  · exact isSmoothWithInversePair_ofReal_exp g (fun w hw => (hP.contDiffAt_neckProfiles w hw.1 hw.2).2)
  · exact isSmoothWithInversePair_const g
  · exact isSmoothWithInversePair_pow_three_div_cutoffOneSub g hP
  · exact isSmoothWithInversePair_horizontalNeg g hP
  · exact isSmoothWithInversePair_const g

theorem fromNormalized_eq (D : TubeFace) : g.fromNormalized D = mk (faceScale g D) (faceRotateNeg g D) := funext (fromNormalized_apply g D)

theorem coord_ne_zero_one_of_mem_tubeDomain (D : TubeFace) (p : ComplexTwoSpace) (hp : p ∈ tubeDomain g.params D) : p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 := by
  cases D <;> simp only [tubeDomain, verticalTubeDomain, horizontalTubeDomain, mem_ofPred_eq] at hp <;> exact ⟨hp.1, hp.2.2.1, hp.2.2.2⟩

end MonopoleEquations.FaceFoldingNormalization
