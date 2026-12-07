import MonopoleEquations.GaugeRepresentations.MomentMapPenaltyStatements
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentation
import MonopoleEquations.GaugeRepresentations.MatrixRepresentationCriterion
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace QuarticCrossInvariantAction

theorem inner_eq_sum_components (a b : ℍ) : ⟪a, b⟫ = a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
  simp [Quaternion.inner_def]

theorem quaternionMomentMatrix_mul_star (c g : ℍ) (k j : Fin 3) : quaternionMomentMatrix (c * star g) k j = ∑ l, conjImMatrix g j l * quaternionMomentMatrix c k l := by
  fin_cases k <;> fin_cases j <;>
    simp [quaternionMomentMatrix, conjImMatrix, imCoords, imaginaryUnits, inner_eq_sum_components, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem quaternionMomentMatrix_mul_left (p c : ℍ) (k j : Fin 3) : quaternionMomentMatrix (p * c) k j = ∑ l, conjImMatrix p k l * quaternionMomentMatrix c l j := by
  fin_cases k <;> fin_cases j <;>
    simp [quaternionMomentMatrix, conjImMatrix, imCoords, imaginaryUnits, inner_eq_sum_components, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem doubletMomentSp_complexMulMatrix_sum (w : ℂ) (x : Fin 2 → ℍ) (k j : Fin 3) :
    doubletMomentSp (fun a => ∑ b, complexMulMatrix w a b • x b) k j = (w.re ^ 2 + w.im ^ 2) * doubletMomentSp x k j := by
  fin_cases k <;> fin_cases j <;>
    simp [doubletMomentSp, quaternionMomentMatrix, complexMulMatrix, imaginaryUnits, inner_eq_sum_components, Fin.sum_univ_two, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem doubletMomentSp_mul_complexMulMatrix_smul_star (w : ℂ) (g : ℍ) (x : Fin 2 → ℍ) (j : Fin 3) :
    doubletMomentSp (fun a => ∑ b, x b * (complexMulMatrix w a b • star g)) 0 j =
      (w.re ^ 2 + w.im ^ 2) * ∑ l, conjImMatrix g j l * doubletMomentSp x 0 l := by
  have e : (fun a => ∑ b, x b * (complexMulMatrix w a b • star g)) = fun a => (∑ b, complexMulMatrix w a b • x b) * star g := by
    funext a; rw [Finset.sum_mul]; simp only [mul_smul_comm, smul_mul_assoc]
  rw [e]
  unfold doubletMomentSp
  rw [quaternionMomentMatrix_mul_star, quaternionMomentMatrix_mul_star, ← Finset.sum_add_distrib]
  simp_rw [← mul_add]
  have h := fun l => doubletMomentSp_complexMulMatrix_sum w x 0 l
  unfold doubletMomentSp at h
  simp_rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

end QuarticCrossInvariantAction
end MonopoleEquations
