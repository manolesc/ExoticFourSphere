import MonopoleEquations.ConnectionsAndCurvature.SelfDualConnectionForms
import MonopoleEquations.ConnectionsAndCurvature.ParallelComplexStructureCurrents
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ParallelComplexStructureCurvature

open ConnectionCurvatureIdentities

theorem leftRightMulCLM_imaginaryUnit_apply_zero (v : RealFourSpace) : leftRightMulCLM (imaginaryUnits 0) 1 v 0 = -v 1 := by
  simp [leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, imaginaryUnits, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]
theorem leftRightMulCLM_imaginaryUnit_apply_one (v : RealFourSpace) : leftRightMulCLM (imaginaryUnits 0) 1 v 1 = v 0 := by
  simp [leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, imaginaryUnits, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]
theorem leftRightMulCLM_imaginaryUnit_apply_two (v : RealFourSpace) : leftRightMulCLM (imaginaryUnits 0) 1 v 2 = -v 3 := by
  simp [leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, imaginaryUnits, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]
theorem leftRightMulCLM_imaginaryUnit_apply_three (v : RealFourSpace) : leftRightMulCLM (imaginaryUnits 0) 1 v 3 = v 2 := by
  simp [leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, imaginaryUnits, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]

theorem twoFormToQuaternionLeft_eq_of_antisymm (R : Fin 4 → Fin 4 → ℝ) (hR : ∀ k l, R l k = -R k l) :
    (twoFormToQuaternionLeft R).re = 0 ∧ (twoFormToQuaternionLeft R).imI = (R 0 1 + R 2 3) / 2 ∧ (twoFormToQuaternionLeft R).imJ = (R 0 2 + R 3 1) / 2 ∧
      (twoFormToQuaternionLeft R).imK = (R 0 3 + R 1 2) / 2 := by
  have A00 : R 0 0 = 0 := by linarith [hR 0 0]
  have A11 : R 1 1 = 0 := by linarith [hR 1 1]
  have A22 : R 2 2 = 0 := by linarith [hR 2 2]
  have A33 : R 3 3 = 0 := by linarith [hR 3 3]
  have A10 := hR 0 1
  have A20 := hR 0 2
  have A30 := hR 0 3
  have A21 := hR 1 2
  have A31 := hR 1 3
  have A32 := hR 2 3
  simp only [twoFormToQuaternionLeft_apply, Fin.sum_univ_four]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, A00, A11, A22, A33, A10, A20, A30, A21, A31, A32] <;> ring

theorem torsionFreeMetricConnection_apply_eq_neg_sum (e : Frame) (x : RealFourSpace) (i : Fin 4) (v : RealFourSpace) (j : Fin 4) :
    e.torsionFreeMetricConnection x i v j = -∑ k, e.connectionCoeff i j k x * v k := by
  simp [Frame.torsionFreeMetricConnection]

theorem torsionFreeMetricConnection_commute_iff (e : Frame) (x : RealFourSpace) (i : Fin 4) :
    e.torsionFreeMetricConnection x i ∘L leftRightMulCLM (imaginaryUnits 0) 1 = leftRightMulCLM (imaginaryUnits 0) 1 ∘L e.torsionFreeMetricConnection x i ↔
      (e.selfDualConnectionForm x i).imJ = 0 ∧ (e.selfDualConnectionForm x i).imK = 0 := by
  have hc := twoFormToQuaternionLeft_eq_of_antisymm _ (connectionCoeff_antisymm e x i)
  rw [← selfDualConnectionForm_eq] at hc
  obtain ⟨-, -, hJ, hK⟩ := hc
  rw [hJ, hK]
  have s := fun k l => e.connectionCoeff_swap_right i k l x
  constructor
  · intro h
    have h2 := congrArg (fun T : RealFourSpace →L[ℝ] RealFourSpace => T (EuclideanSpace.single 0 1) 2) h
    have h3 := congrArg (fun T : RealFourSpace →L[ℝ] RealFourSpace => T (EuclideanSpace.single 0 1) 3) h
    simp only [ContinuousLinearMap.comp_apply, torsionFreeMetricConnection_apply_eq_neg_sum, leftRightMulCLM_imaginaryUnit_apply_zero, leftRightMulCLM_imaginaryUnit_apply_one, leftRightMulCLM_imaginaryUnit_apply_two, leftRightMulCLM_imaginaryUnit_apply_three, Fin.sum_univ_four] at h2 h3
    simp at h2 h3
    constructor
    · linarith [s 1 3, s 0 2]
    · linarith [s 1 2, s 0 3]
  · rintro ⟨h1, h2⟩
    have z0 : e.connectionCoeff i 0 0 x = 0 := by linarith [s 0 0]
    have z1 : e.connectionCoeff i 1 1 x = 0 := by linarith [s 1 1]
    have z2 : e.connectionCoeff i 2 2 x = 0 := by linarith [s 2 2]
    have z3 : e.connectionCoeff i 3 3 x = 0 := by linarith [s 3 3]
    have t1 : e.connectionCoeff i 1 3 x = e.connectionCoeff i 0 2 x := by linarith [s 1 3]
    have t2 : e.connectionCoeff i 1 2 x = -e.connectionCoeff i 0 3 x := by linarith
    have r10 := s 0 1
    have r20 := s 0 2
    have r30 := s 0 3
    have r21 := s 1 2
    have r31 := s 1 3
    have r32 := s 2 3
    rw [t1] at r31
    rw [t2] at r21
    ext v j
    simp only [ContinuousLinearMap.comp_apply]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] <;>
      simp only [torsionFreeMetricConnection_apply_eq_neg_sum, leftRightMulCLM_imaginaryUnit_apply_zero, leftRightMulCLM_imaginaryUnit_apply_one, leftRightMulCLM_imaginaryUnit_apply_two, leftRightMulCLM_imaginaryUnit_apply_three, Fin.sum_univ_four] <;>
      simp only [PiLp.neg_apply, z0, z1, z2, z3, t1, t2, r10, r20, r30, r21, r31, r32] <;> ring

end ParallelComplexStructureCurvature
end MonopoleEquations
