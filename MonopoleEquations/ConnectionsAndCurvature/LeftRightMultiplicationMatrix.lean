import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.ConnectionsAndCurvature.TwistedConnectionCutoffEstimates
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.SelfDualCurrentCovariance
open MonopoleEquations

theorem leftRightMulCLM_single_apply (a b : ℍ) (i j : Fin 4) :
    leftRightMulCLM a b (EuclideanSpace.single i 1) j = leftRightMulMatrix a b j i := by
  simp [leftRightMulCLM]

theorem leftRightMulCLM_star_single_apply (p q : ℍ) (i j : Fin 4) :
    leftRightMulCLM (star p) (star q) (EuclideanSpace.single i 1) j = leftRightMulMatrix p q i j := by
  rw [leftRightMulCLM_single_apply, leftRightMulMatrix_star]

theorem sum_leftRightMulMatrix_mul_eq_ite {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (m n : Fin 4) :
    ∑ i, leftRightMulMatrix p q i m * leftRightMulMatrix p q i n = if m = n then 1 else 0 := by
  have e : ∀ i, leftRightMulMatrix p q i m = leftRightMulMatrix (star p) (star q) m i := fun i => (leftRightMulMatrix_star p q m i).symm
  simp_rw [e]
  rw [← leftRightMulMatrix_mul, (QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm p).2 hp, (QuaternionStarNorm.quaternion_star_mul_self_eq_one_iff_norm q).2 hq, leftRightMulMatrix_one]

set_option maxHeartbeats 1600000 in
theorem selfDualFormCoeff_mul_leftRightMulMatrix (p q : ℍ) (a : Fin 3) (i l : Fin 4) :
    (p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2) * ∑ j, selfDualFormCoeff a i j * leftRightMulMatrix p q j l =
      ∑ f, conjImMatrix p a f * ∑ m, leftRightMulMatrix p q i m * selfDualFormCoeff f m l := by
  fin_cases a <;> fin_cases i <;> fin_cases l <;>
    simp [selfDualFormCoeff, leftRightMulMatrix, conjImMatrix, quaternionCoords, imCoords, quaternionBasis, imaginaryUnits, Fin.sum_univ_four, Fin.sum_univ_three, Quaternion.re_mul,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

end MonopoleEquations.SelfDualCurrentCovariance
