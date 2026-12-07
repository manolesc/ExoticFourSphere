import MonopoleEquations.BubblingCompactness.WeightedEllipsoidMean
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.EllipsoidMeanDerivative

section
variable {e : Frame} {u : RealFourSpace → ℝ} {x : RealFourSpace} {ρ K K₁ S B t P : ℝ} {Tq : RealFourSpace ≃L[ℝ] RealFourSpace}

theorem integral_fderiv_radialBumpWeight_eq_mul_deriv (hu : ContDiffOn ℝ ∞ u (ball x ρ))
    (hmap : ∀ z ∈ ball (0 : RealFourSpace) 2, x + (t • (Tq : RealFourSpace →L[ℝ] RealFourSpace)) z ∈ ball x ρ) :
    ∫ z, fderiv ℝ (fun y => u (x + (t • (Tq : RealFourSpace →L[ℝ] RealFourSpace)) y)) z (radialBumpWeight z • z) = t * weightedEllipsoidMeanDeriv u x Tq t := by
  unfold weightedEllipsoidMeanDeriv
  rw [← integral_const_mul]
  congr 1; funext z
  by_cases hz : z ∈ closedBall (0 : RealFourSpace) 1
  · have hz2 := closedBall_zero_one_subset_ball_zero_two hz
    have hd : DifferentiableAt ℝ u (x + (t • (Tq : RealFourSpace →L[ℝ] RealFourSpace)) z) :=
      (hu.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds (hmap z hz2))
    show fderiv ℝ (u ∘ fun y => x + (t • (Tq : RealFourSpace →L[ℝ] RealFourSpace)) y) z (radialBumpWeight z • z) = _
    rw [(hd.hasFDerivAt.comp z (hasFDerivAt_const_add_linear (x := x) (L := t • (Tq : RealFourSpace →L[ℝ] RealFourSpace)) z)).fderiv]
    simp only [ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearEquiv.coe_coe]
    ring
  · simp [radialBumpWeight_eq_zero_of_not_mem_closedBall hz]

theorem le_weightedEllipsoidMeanDeriv_of_subsolution (he : e.IsSmoothOn (ball x ρ)) (hK : FrameBoundedOn e (ball x ρ) 2 K) (hKK : K ≤ K₁)
    (hK1 : 1 ≤ K₁) (hρ : 0 < ρ) (hT : e x = Tq) (hTi : ‖(Tq.symm : RealFourSpace →L[ℝ] RealFourSpace)‖ ≤ K₁)
    (hTn : ‖(Tq : RealFourSpace →L[ℝ] RealFourSpace)‖ ≤ K₁) (hu : ContDiffOn ℝ ∞ u (ball x ρ))
    (hsub : ∀ y ∈ ball x ρ, 0 ≤ u y ∧ u y ≤ S ∧ -B ≤ frameSumSecondDeriv e u y)
    (ht : 0 < t) (hta : 2 * K₁ ^ 4 * t ≤ 1) (htK : t * K₁ ≤ ρ / 4)
    (hP : ∀ z : RealFourSpace, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j radialBump z‖ ≤ P) :
    -(t * B * ∫ z, radialBump z) - 1408 * P * K₁ ^ 4 * S * volume.real (closedBall (0 : RealFourSpace) 1) ≤
      weightedEllipsoidMeanDeriv u x Tq t := by
  set L : RealFourSpace →L[ℝ] RealFourSpace := t • (Tq : RealFourSpace →L[ℝ] RealFourSpace) with hL
  have hLn : ‖L‖ ≤ t * K₁ := by
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos ht]; exact mul_le_mul_of_nonneg_left hTn ht.le
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK x (mem_ball_self hρ)).1
  have hmap : ∀ z ∈ ball (0 : RealFourSpace) 2, x + L z ∈ ball x ρ := by
    intro z hz
    simp only [mem_ball, dist_self_add_left]
    have hz' : ‖z‖ < 2 := mem_ball_zero_iff.mp hz
    calc ‖L z‖ ≤ ‖L‖ * ‖z‖ := L.le_opNorm z
      _ ≤ (t * K₁) * ‖z‖ := mul_le_mul_of_nonneg_right hLn (norm_nonneg _)
      _ < (t * K₁) * 2 := mul_lt_mul_of_pos_left hz' (by positivity)
      _ < ρ := by linarith
  have haff : ContDiff ℝ ∞ (fun z : RealFourSpace => x + L z) := contDiff_const.add L.contDiff
  have hV : ∀ i, ContDiffOn ℝ ∞ (rescaledFrameVec e x Tq.symm L i) (ball 0 2) := fun i =>
    (Tq.symm : RealFourSpace →L[ℝ] RealFourSpace).contDiff.comp_contDiffOn
      ((he.contDiffOn.comp haff.contDiffOn hmap).clm_apply contDiffOn_const)
  have ht1 : t ≤ 1 := by
    have : 1 ≤ K₁ ^ 4 := one_le_pow₀ hK1
    nlinarith
  have hK3 : K₁ ^ 3 ≤ K₁ ^ 4 := pow_le_pow_right₀ hK1 (by norm_num)
  have hK1' : 0 ≤ K₁ := by linarith
  have hVsub : ∀ i, ∀ z ∈ ball (0 : RealFourSpace) 2, ‖rescaledFrameVec e x Tq.symm L i z - stdBasisVec i‖ ≤ 2 * K₁ ^ 4 * t := by
    intro i z hz
    refine (norm_rescaledFrameVec_sub_stdBasisVec_le he hK hρ hT hTi hLn hmap i hz).trans ?_
    calc K₁ * (K * (t * K₁ * 2)) ≤ K₁ * (K₁ * (t * K₁ * 2)) := by gcongr
      _ = 2 * K₁ ^ 3 * t := by ring
      _ ≤ 2 * K₁ ^ 4 * t := by gcongr
  have hVderiv : ∀ i, ∀ z ∈ ball (0 : RealFourSpace) 2, ∀ j, 1 ≤ j → j ≤ 2 →
      ‖iteratedFDeriv ℝ j (rescaledFrameVec e x Tq.symm L i) z‖ ≤ 2 * K₁ ^ 4 * t := by
    intro i z hz j hj1 hj2
    refine (norm_iteratedFDeriv_rescaledFrameVec_le he hK hTi hmap i hz hj2).trans ?_
    have hLj : ‖L‖ ^ j ≤ (t * K₁) ^ j := pow_le_pow_left₀ (norm_nonneg _) hLn j
    calc K₁ * (K * ‖L‖ ^ j) ≤ K₁ * (K₁ * (t * K₁) ^ j) := by gcongr
      _ ≤ 2 * K₁ ^ 4 * t := by
        interval_cases j
        · have : K₁ * (K₁ * (t * K₁) ^ 1) = K₁ ^ 3 * t := by ring
          rw [this]
          have h5 : K₁ ^ 3 * t ≤ K₁ ^ 4 * t := mul_le_mul_of_nonneg_right hK3 ht.le
          have h6 : 0 ≤ K₁ ^ 4 * t := by positivity
          linarith
        · have : K₁ * (K₁ * (t * K₁) ^ 2) = K₁ ^ 4 * t * t := by ring
          rw [this]
          have h4 : 0 ≤ K₁ ^ 4 * t := by positivity
          nlinarith
  have hw : ContDiffOn ℝ ∞ (fun y => u (x + L y)) (ball 0 2) := hu.comp haff.contDiffOn hmap
  have hwS : ∀ z ∈ ball (0 : RealFourSpace) 2, |u (x + L z)| ≤ S := fun z hz => by
    rw [abs_of_nonneg (hsub _ (hmap z hz)).1]; exact (hsub _ (hmap z hz)).2.1
  have hcore := integral_radialBump_mul_secondDeriv_sub_le hV hP (by positivity) hta hVsub hVderiv hw hwS
  rw [integral_fderiv_radialBumpWeight_eq_mul_deriv hu hmap] at hcore
  have hg : ∀ i, ContDiffOn ℝ ∞ (fun y => fderiv ℝ (fun y' => u (x + L y')) y (rescaledFrameVec e x Tq.symm L i y))
      (ball 0 2) := fun i => (hw.fderiv_of_isOpen isOpen_ball_zero_two (m := ∞) (by simp)).clm_apply (hV i)
  have hsumc : ContinuousOn (fun z => radialBump z * ∑ i, fderiv ℝ (fun y => fderiv ℝ (fun y' => u (x + L y')) y
      (rescaledFrameVec e x Tq.symm L i y)) z (rescaledFrameVec e x Tq.symm L i z)) (ball 0 2) :=
    contDiff_radialBump.continuous.continuousOn.mul (continuousOn_finsetSum _ fun i _ =>
      ((hg i).continuousOn_fderiv_of_isOpen isOpen_ball_zero_two (by simp)).clm_apply (hV i).continuousOn)
  have hψi : Integrable radialBump := contDiff_radialBump.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 1) fun z hz => radialBump_eq_zero_of_not_mem_closedBall (V := fun _ _ => 0)
      (fun _ => contDiffOn_const) hz)
  have hlow : -(t ^ 2 * B) * ∫ z, radialBump z ≤ ∫ z, radialBump z * ∑ i, fderiv ℝ (fun y => fderiv ℝ
      (fun y' => u (x + L y')) y (rescaledFrameVec e x Tq.symm L i y)) z (rescaledFrameVec e x Tq.symm L i z) := by
    rw [← integral_const_mul]
    refine integral_mono (hψi.const_mul _) (integrable_of_continuousOn_of_eq_zero_outside_closedBall hsumc fun z hz => by
      simp [radialBump_eq_zero_of_not_mem_closedBall (V := fun _ _ => 0) (fun _ => contDiffOn_const) hz]) fun z => ?_
    by_cases hz : z ∈ ball (0 : RealFourSpace) 2
    · rw [sum_secondDeriv_rescaled_eq_sq_mul_frameSumSecondDeriv he hu hL hmap hz]
      have := (hsub _ (hmap z hz)).2.2
      have hψ := radialBump_nonneg z
      have : -(t ^ 2 * B) ≤ t ^ 2 * frameSumSecondDeriv e u (x + L z) := by nlinarith [sq_nonneg t]
      nlinarith
    · have : radialBump z = 0 := radialBump_eq_zero_of_not_mem_ball fun h => hz (ball_subset_ball (by norm_num) h)
      simp [this]
  have hmain : t * (-(t * B * ∫ z, radialBump z) - 1408 * P * K₁ ^ 4 * S * volume.real (closedBall (0 : RealFourSpace) 1))
      ≤ t * weightedEllipsoidMeanDeriv u x Tq t := by
    have : t * (-(t * B * ∫ z, radialBump z) - 1408 * P * K₁ ^ 4 * S * volume.real (closedBall (0 : RealFourSpace) 1)) =
        -(t ^ 2 * B) * (∫ z, radialBump z) - 704 * P * (2 * K₁ ^ 4 * t) * S *
          volume.real (closedBall (0 : RealFourSpace) 1) := by ring
    rw [this]; linarith
  exact le_of_mul_le_mul_left hmain ht

end
end MonopoleEquations.EllipsoidMeanDerivative
