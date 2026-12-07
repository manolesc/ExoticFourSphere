import MonopoleEquations.BubblingCompactness.RadialBumpDerivativeBounds
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.EllipsoidMeanDerivative

theorem contDiff_divergence {X : RealFourSpace → RealFourSpace} (hX : ContDiff ℝ ∞ X) : ContDiff ℝ ∞ (divergence X) := by
  rw [divergence_eq_traceCLM_fderiv]
  exact traceCLM.contDiff.comp (hX.fderiv_right (m := ∞) (by simp))

section
variable (V : Fin 4 → RealFourSpace → RealFourSpace) (w : RealFourSpace → ℝ)

def bumpFrameField (i : Fin 4) (y : RealFourSpace) : RealFourSpace := radialBump y • V i y
def bumpFrameDeviation (i : Fin 4) (y : RealFourSpace) : RealFourSpace := radialBump y • (V i y - stdBasisVec i)
def residualField (y : RealFourSpace) : RealFourSpace := ∑ i, (divergence (bumpFrameField V i) y • (V i y - stdBasisVec i) + divergence (bumpFrameDeviation V i) y • stdBasisVec i)
def frameOperatorField (y : RealFourSpace) : RealFourSpace := ∑ i, divergence (bumpFrameField V i) y • V i y

variable {V w}
variable (hV : ∀ i, ContDiffOn ℝ ∞ (V i) (ball 0 2))
include hV

theorem radialBump_eq_zero_of_not_mem_closedBall {y : RealFourSpace} (hy : y ∉ closedBall (0 : RealFourSpace) 1) : radialBump y = 0 :=
  radialBump_eq_zero_of_not_mem_ball fun h => hy (ball_subset_closedBall h)

theorem contDiff_bumpFrameField (i : Fin 4) : ContDiff ℝ ∞ (bumpFrameField V i) :=
  contDiff_of_contDiffOn_of_zero_outside isOpen_ball_zero_two isClosed_closedBall closedBall_zero_one_subset_ball_zero_two
    (contDiff_radialBump.contDiffOn.smul (hV i)) fun y hy => by simp [bumpFrameField, radialBump_eq_zero_of_not_mem_closedBall hV hy]

theorem contDiff_bumpFrameDeviation (i : Fin 4) : ContDiff ℝ ∞ (bumpFrameDeviation V i) :=
  contDiff_of_contDiffOn_of_zero_outside isOpen_ball_zero_two isClosed_closedBall closedBall_zero_one_subset_ball_zero_two
    (contDiff_radialBump.contDiffOn.smul ((hV i).sub contDiffOn_const)) fun y hy => by simp [bumpFrameDeviation, radialBump_eq_zero_of_not_mem_closedBall hV hy]

theorem divergence_bumpFrameField_eq_zero_of_not_mem_closedBall (i : Fin 4) {y : RealFourSpace} (hy : y ∉ closedBall (0 : RealFourSpace) 1) : divergence (bumpFrameField V i) y = 0 :=
  divergence_eq_zero_of_zero_outside isClosed_closedBall (fun y hy => by simp [bumpFrameField, radialBump_eq_zero_of_not_mem_closedBall hV hy]) hy

theorem divergence_bumpFrameDeviation_eq_zero_of_not_mem_closedBall (i : Fin 4) {y : RealFourSpace} (hy : y ∉ closedBall (0 : RealFourSpace) 1) : divergence (bumpFrameDeviation V i) y = 0 :=
  divergence_eq_zero_of_zero_outside isClosed_closedBall (fun y hy => by simp [bumpFrameDeviation, radialBump_eq_zero_of_not_mem_closedBall hV hy]) hy

theorem residualField_eq (y : RealFourSpace) : residualField V y = radialBumpWeight y • y + frameOperatorField V y := by
  have hF : ∀ i, divergence (bumpFrameField V i) y = divergence (bumpFrameDeviation V i) y + fderiv ℝ radialBump y (stdBasisVec i) := by
    intro i
    have : bumpFrameField V i = fun z => bumpFrameDeviation V i z + radialBump z • stdBasisVec i := by
      funext z; simp [bumpFrameField, bumpFrameDeviation, smul_sub]
    rw [this, divergence_add ((contDiff_bumpFrameDeviation hV i).differentiable (by simp) y)
      ((contDiff_radialBump.differentiable (by simp) y).smul_const _),
      divergence_smul_const _ (contDiff_radialBump.differentiable (by simp) y)]
  have hs := sum_fderiv_radialBump_smul_stdBasisVec y
  simp only [residualField, frameOperatorField, smul_sub, hF, add_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hs]; abel

theorem contDiff_residualField : ContDiff ℝ ∞ (residualField V) := by
  refine contDiff_of_contDiffOn_of_zero_outside isOpen_ball_zero_two isClosed_closedBall closedBall_zero_one_subset_ball_zero_two ?_ ?_
  · refine ContDiffOn.sum fun i _ => ContDiffOn.add ?_ ?_
    · exact (contDiff_divergence (contDiff_bumpFrameField hV i)).contDiffOn.smul ((hV i).sub contDiffOn_const)
    · exact (contDiff_divergence (contDiff_bumpFrameDeviation hV i)).contDiffOn.smul contDiffOn_const
  · intro y hy; simp [residualField, divergence_bumpFrameField_eq_zero_of_not_mem_closedBall hV _ hy, divergence_bumpFrameDeviation_eq_zero_of_not_mem_closedBall hV _ hy]

theorem residualField_eq_zero_of_not_mem_closedBall {y : RealFourSpace} (hy : y ∉ closedBall (0 : RealFourSpace) 1) : residualField V y = 0 := by
  simp [residualField, divergence_bumpFrameField_eq_zero_of_not_mem_closedBall hV _ hy, divergence_bumpFrameDeviation_eq_zero_of_not_mem_closedBall hV _ hy]

theorem frameOperatorField_eq_zero_of_not_mem_closedBall {y : RealFourSpace} (hy : y ∉ closedBall (0 : RealFourSpace) 1) : frameOperatorField V y = 0 := by
  simp [frameOperatorField, divergence_bumpFrameField_eq_zero_of_not_mem_closedBall hV _ hy]

theorem abs_divergence_residualField_le {P : ℝ} (hP : ∀ z : RealFourSpace, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j radialBump z‖ ≤ P) {a : ℝ}
    (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hVsub : ∀ i, ∀ z ∈ ball (0 : RealFourSpace) 2, ‖V i z - stdBasisVec i‖ ≤ a)
    (hVderiv : ∀ i, ∀ z ∈ ball (0 : RealFourSpace) 2, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j (V i) z‖ ≤ a)
    {z : RealFourSpace} (hz : z ∈ closedBall (0 : RealFourSpace) 1) : |divergence (residualField V) z| ≤ 704 * P * a := by
  have hz2 : z ∈ ball (0 : RealFourSpace) 2 := closedBall_zero_one_subset_ball_zero_two hz
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP z 0 (by norm_num))
  have Vd : ∀ i, DifferentiableAt ℝ (V i) z := fun i =>
    ((hV i).differentiableOn (by simp)).differentiableAt (isOpen_ball_zero_two.mem_nhds hz2)
  have δd : ∀ i, DifferentiableAt ℝ (fun y => V i y - stdBasisVec i) z := fun i => (Vd i).sub_const _
  have Fd : ∀ i, DifferentiableAt ℝ (divergence (bumpFrameField V i)) z := fun i =>
    (contDiff_divergence (contDiff_bumpFrameField hV i)).differentiable (by simp) z
  have Gd : ∀ i, DifferentiableAt ℝ (divergence (bumpFrameDeviation V i)) z := fun i =>
    (contDiff_divergence (contDiff_bumpFrameDeviation hV i)).differentiable (by simp) z
  have hVb : ∀ i, ∀ y ∈ ball (0 : RealFourSpace) 2, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (V i) y‖ ≤ 2 := by
    intro i y hy j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [norm_iteratedFDeriv_zero]
      calc ‖V i y‖ = ‖stdBasisVec i + (V i y - stdBasisVec i)‖ := by congr 1; abel
        _ ≤ ‖stdBasisVec i‖ + ‖V i y - stdBasisVec i‖ := norm_add_le _ _
        _ ≤ 2 := by rw [norm_stdBasisVec]; linarith [hVsub i y hy]
    · linarith [hVderiv i y hy j hj1 hj]
  have hδb : ∀ i, ∀ y ∈ ball (0 : RealFourSpace) 2, ∀ j ≤ 2,
      ‖iteratedFDeriv ℝ j (fun y => V i y - stdBasisVec i) y‖ ≤ a := by
    intro i y hy j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [norm_iteratedFDeriv_zero]; exact hVsub i y hy
    · rw [norm_iteratedFDeriv_sub_const _ _ hj1]; exact hVderiv i y hy j hj1 hj
  have hδc : ∀ i, ContDiffOn ℝ ∞ (fun y => V i y - stdBasisVec i) (ball 0 2) := fun i =>
    (hV i).sub contDiffOn_const
  have hXv1 : ∀ i, ‖fderiv ℝ (bumpFrameField V i) z‖ ≤ 8 * P := fun i => by
    rw [← norm_iteratedFDeriv_one]
    have := norm_iteratedFDeriv_radialBump_smul_le hP (hV i) (hVb i) hz2 (k := 1) (by norm_num); unfold bumpFrameField; linarith
  have hXv2 : ∀ i, ‖iteratedFDeriv ℝ 2 (bumpFrameField V i) z‖ ≤ 8 * P := fun i => by
    have := norm_iteratedFDeriv_radialBump_smul_le hP (hV i) (hVb i) hz2 (k := 2) le_rfl; unfold bumpFrameField; linarith
  have hXd2 : ∀ i, ‖iteratedFDeriv ℝ 2 (bumpFrameDeviation V i) z‖ ≤ 4 * P * a := fun i =>
    norm_iteratedFDeriv_radialBump_smul_le hP (hδc i) (hδb i) hz2 (k := 2) le_rfl
  have hdd : ∀ {X : RealFourSpace → RealFourSpace}, ContDiff ℝ ∞ X → DifferentiableAt ℝ (fderiv ℝ X) z := fun hX =>
    (hX.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  have hterm : ∀ i, |fderiv ℝ (divergence (bumpFrameField V i)) z (V i z - stdBasisVec i) + divergence (bumpFrameField V i) z *
      divergence (fun y => V i y - stdBasisVec i) z + fderiv ℝ (divergence (bumpFrameDeviation V i)) z (stdBasisVec i)| ≤ 176 * P * a := by
    intro i
    have e1 : ‖fderiv ℝ (divergence (bumpFrameField V i)) z‖ ≤ 32 * P :=
      (norm_fderiv_divergence_le (hdd (contDiff_bumpFrameField hV i))).trans (by linarith [hXv2 i])
    have e2 : |divergence (bumpFrameField V i) z| ≤ 32 * P := (abs_divergence_le _ _).trans (by linarith [hXv1 i])
    have e3 : |divergence (fun y => V i y - stdBasisVec i) z| ≤ 4 * a := by
      refine (abs_divergence_le _ _).trans ?_
      rw [← norm_iteratedFDeriv_one]; linarith [hδb i z hz2 1 (by norm_num)]
    have e4 : ‖fderiv ℝ (divergence (bumpFrameDeviation V i)) z‖ ≤ 16 * P * a :=
      (norm_fderiv_divergence_le (hdd (contDiff_bumpFrameDeviation hV i))).trans (by linarith [hXd2 i])
    have t1 : |fderiv ℝ (divergence (bumpFrameField V i)) z (V i z - stdBasisVec i)| ≤ 32 * P * a := by
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      exact mul_le_mul e1 (hVsub i z hz2) (norm_nonneg _) (by positivity)
    have t2 : |divergence (bumpFrameField V i) z * divergence (fun y => V i y - stdBasisVec i) z| ≤ 128 * P * a := by
      rw [abs_mul]
      calc |divergence (bumpFrameField V i) z| * |divergence (fun y => V i y - stdBasisVec i) z| ≤ (32 * P) * (4 * a) :=
            mul_le_mul e2 e3 (abs_nonneg _) (by positivity)
        _ = 128 * P * a := by ring
    have t3 : |fderiv ℝ (divergence (bumpFrameDeviation V i)) z (stdBasisVec i)| ≤ 16 * P * a := by
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_stdBasisVec, mul_one]; exact e4
    calc _ ≤ |fderiv ℝ (divergence (bumpFrameField V i)) z (V i z - stdBasisVec i) + divergence (bumpFrameField V i) z *
          divergence (fun y => V i y - stdBasisVec i) z| + |fderiv ℝ (divergence (bumpFrameDeviation V i)) z (stdBasisVec i)| := abs_add_le _ _
      _ ≤ |fderiv ℝ (divergence (bumpFrameField V i)) z (V i z - stdBasisVec i)| + |divergence (bumpFrameField V i) z *
          divergence (fun y => V i y - stdBasisVec i) z| + |fderiv ℝ (divergence (bumpFrameDeviation V i)) z (stdBasisVec i)| := by
            gcongr; exact abs_add_le _ _
      _ ≤ 176 * P * a := by linarith
  have hdiv : divergence (residualField V) z = ∑ i, (fderiv ℝ (divergence (bumpFrameField V i)) z (V i z - stdBasisVec i) + divergence (bumpFrameField V i) z *
      divergence (fun y => V i y - stdBasisVec i) z + fderiv ℝ (divergence (bumpFrameDeviation V i)) z (stdBasisVec i)) := by
    unfold residualField
    rw [divergence_sum Finset.univ (X := fun i y => divergence (bumpFrameField V i) y • (V i y - stdBasisVec i) + divergence (bumpFrameDeviation V i) y • stdBasisVec i)
      (fun i _ => ((Fd i).smul (δd i)).add ((Gd i).smul_const _))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [divergence_add (X := fun y => divergence (bumpFrameField V i) y • (V i y - stdBasisVec i)) (Y := fun y => divergence (bumpFrameDeviation V i) y • stdBasisVec i)
      ((Fd i).smul (δd i)) ((Gd i).smul_const _), divergence_smul (Fd i) (δd i),
      divergence_smul_const _ (Gd i)]
  rw [hdiv]
  calc _ ≤ ∑ i : Fin 4, |fderiv ℝ (divergence (bumpFrameField V i)) z (V i z - stdBasisVec i) + divergence (bumpFrameField V i) z *
      divergence (fun y => V i y - stdBasisVec i) z + fderiv ℝ (divergence (bumpFrameDeviation V i)) z (stdBasisVec i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 4, 176 * P * a := Finset.sum_le_sum fun i _ => hterm i
    _ = 704 * P * a := by simp; ring

end

end MonopoleEquations.EllipsoidMeanDerivative
