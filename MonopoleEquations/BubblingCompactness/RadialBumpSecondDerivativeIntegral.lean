import MonopoleEquations.BubblingCompactness.BumpFrameResidualField
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.EllipsoidMeanDerivative

section
variable {V : Fin 4 → RealFourSpace → RealFourSpace} {w : RealFourSpace → ℝ}

theorem integrable_of_continuousOn_of_eq_zero_outside_closedBall {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : RealFourSpace → F}
    (hh : ContinuousOn h (ball 0 2)) (h0 : ∀ y ∉ closedBall (0 : RealFourSpace) 1, h y = 0) : Integrable h :=
  integrable_of_continuousOn_of_zero_outside isOpen_ball_zero_two (isCompact_closedBall 0 1) closedBall_zero_one_subset_ball_zero_two hh h0

theorem integral_radialBump_mul_secondDeriv_sub_le (hV : ∀ i, ContDiffOn ℝ ∞ (V i) (ball 0 2)) {P : ℝ}
    (hP : ∀ z : RealFourSpace, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j radialBump z‖ ≤ P) {a S : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hVsub : ∀ i, ∀ z ∈ ball (0 : RealFourSpace) 2, ‖V i z - stdBasisVec i‖ ≤ a)
    (hVderiv : ∀ i, ∀ z ∈ ball (0 : RealFourSpace) 2, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j (V i) z‖ ≤ a)
    (hw : ContDiffOn ℝ ∞ w (ball 0 2)) (hwS : ∀ z ∈ ball (0 : RealFourSpace) 2, |w z| ≤ S) :
    (∫ z, radialBump z * ∑ i, fderiv ℝ (fun y => fderiv ℝ w y (V i y)) z (V i z)) -
      704 * P * a * S * volume.real (closedBall (0 : RealFourSpace) 1) ≤ ∫ z, fderiv ℝ w z (radialBumpWeight z • z) := by
  have hwd : ContinuousOn (fderiv ℝ w) (ball 0 2) := hw.continuousOn_fderiv_of_isOpen isOpen_ball_zero_two (by simp)
  have hRc : Continuous (residualField V) := (contDiff_residualField hV).continuous
  have hZc : ContinuousOn (frameOperatorField V) (ball 0 2) := by
    unfold frameOperatorField
    exact continuousOn_finsetSum _ fun i _ =>
      (contDiff_divergence (contDiff_bumpFrameField hV i)).continuous.continuousOn.smul (hV i).continuousOn
  have hg : ∀ i, ContDiffOn ℝ ∞ (fun y => fderiv ℝ w y (V i y)) (ball 0 2) := fun i =>
    (hw.fderiv_of_isOpen isOpen_ball_zero_two (m := ∞) (by simp)).clm_apply (hV i)
  have I1 : ∫ z, fderiv ℝ w z (radialBumpWeight z • z) =
      (∫ z, fderiv ℝ w z (residualField V z)) - ∫ z, fderiv ℝ w z (frameOperatorField V z) := by
    have h1 : Integrable (fun z => fderiv ℝ w z (residualField V z)) :=
      integrable_of_continuousOn_of_eq_zero_outside_closedBall (hwd.clm_apply hRc.continuousOn) fun y hy => by simp [residualField_eq_zero_of_not_mem_closedBall hV hy]
    have h2 : Integrable (fun z => fderiv ℝ w z (frameOperatorField V z)) :=
      integrable_of_continuousOn_of_eq_zero_outside_closedBall (hwd.clm_apply hZc) fun y hy => by simp [frameOperatorField_eq_zero_of_not_mem_closedBall hV hy]
    have h3 := integral_sub h1 h2
    refine Eq.trans ?_ h3
    congr 1; funext z; rw [← map_sub, residualField_eq hV z]; congr 1; abel
  have I2 : ∫ z, fderiv ℝ w z (residualField V z) = - ∫ z, w z * divergence (residualField V) z :=
    integral_fderiv_apply_eq_neg_integral_mul_divergence isOpen_ball_zero_two (isCompact_closedBall 0 1) closedBall_zero_one_subset_ball_zero_two (hw.of_le (by simp))
      ((contDiff_residualField hV).of_le (by simp)) fun y hy => residualField_eq_zero_of_not_mem_closedBall hV hy
  have I3 : ∫ z, radialBump z * ∑ i, fderiv ℝ (fun y => fderiv ℝ w y (V i y)) z (V i z) =
      - ∫ z, fderiv ℝ w z (frameOperatorField V z) := by
    have hL : ∀ z, radialBump z * ∑ i, fderiv ℝ (fun y => fderiv ℝ w y (V i y)) z (V i z) =
        ∑ i, fderiv ℝ (fun y => fderiv ℝ w y (V i y)) z (bumpFrameField V i z) := by
      intro z; simp [bumpFrameField, Finset.mul_sum, map_smul]
    have hR : ∀ z, fderiv ℝ w z (frameOperatorField V z) =
        ∑ i, fderiv ℝ w z (V i z) * divergence (bumpFrameField V i) z := by
      intro z; simp [frameOperatorField, map_sum, map_smul, mul_comm]
    simp_rw [hL, hR]
    rw [integral_finsetSum, integral_finsetSum, ← Finset.sum_neg_distrib]
    · refine Finset.sum_congr rfl fun i _ => ?_
      exact integral_fderiv_apply_eq_neg_integral_mul_divergence isOpen_ball_zero_two (isCompact_closedBall 0 1) closedBall_zero_one_subset_ball_zero_two ((hg i).of_le (by simp))
        ((contDiff_bumpFrameField hV i).of_le (by simp)) fun y hy => by simp [bumpFrameField, radialBump_eq_zero_of_not_mem_closedBall hV hy]
    · intro i _
      exact integrable_of_continuousOn_of_eq_zero_outside_closedBall ((hg i).continuousOn.mul (contDiff_divergence (contDiff_bumpFrameField hV i)).continuous.continuousOn)
        fun y hy => by simp [divergence_bumpFrameField_eq_zero_of_not_mem_closedBall hV i hy]
    · intro i _
      exact integrable_of_continuousOn_of_eq_zero_outside_closedBall (((hg i).continuousOn_fderiv_of_isOpen isOpen_ball_zero_two (by simp)).clm_apply
        (contDiff_bumpFrameField hV i).continuous.continuousOn) fun y hy => by simp [bumpFrameField, radialBump_eq_zero_of_not_mem_closedBall hV hy]
  have hS : 0 ≤ S := (abs_nonneg _).trans (hwS 0 (by simp))
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP 0 0 (by norm_num))
  have I4 : |∫ z, w z * divergence (residualField V) z| ≤ 704 * P * a * S * volume.real (closedBall (0 : RealFourSpace) 1) := by
    rw [← Real.norm_eq_abs]
    have hb : ∀ z, ‖w z * divergence (residualField V) z‖ ≤
        (closedBall (0 : RealFourSpace) 1).indicator (fun _ => 704 * P * a * S) z := by
      intro z
      by_cases hz : z ∈ closedBall (0 : RealFourSpace) 1
      · rw [indicator_of_mem hz, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        calc |w z| * |divergence (residualField V) z| ≤ S * (704 * P * a) :=
              mul_le_mul (hwS z (closedBall_zero_one_subset_ball_zero_two hz)) (abs_divergence_residualField_le hV hP ha0 ha1 hVsub hVderiv hz)
                (abs_nonneg _) hS
          _ = 704 * P * a * S := by ring
      · rw [indicator_of_notMem hz, divergence_eq_zero_of_zero_outside isClosed_closedBall (fun y hy => residualField_eq_zero_of_not_mem_closedBall hV hy) hz]
        simp
    refine (norm_integral_le_of_norm_le ?_ (Eventually.of_forall hb)).trans ?_
    · exact (integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const (measure_closedBall_lt_top).ne)
    · rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]; linarith
  rw [I1]
  linarith [I2, I3, le_abs_self (∫ z, w z * divergence (residualField V) z)]

end
end MonopoleEquations.EllipsoidMeanDerivative
