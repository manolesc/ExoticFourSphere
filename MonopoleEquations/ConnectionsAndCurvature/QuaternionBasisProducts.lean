import MonopoleEquations.ConnectionsAndCurvature.StarQuaternionBasisContraction
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations.ChiralOperatorSquareIdentity

theorem quaternionBasis_zero_mul_star_zero : quaternionBasis 0 * star (quaternionBasis 0) = 1 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem quaternionBasis_zero_mul_star_one : quaternionBasis 0 * star (quaternionBasis 1) = -imaginaryUnits 0 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem quaternionBasis_zero_mul_star_two : quaternionBasis 0 * star (quaternionBasis 2) = -imaginaryUnits 1 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem quaternionBasis_zero_mul_star_three : quaternionBasis 0 * star (quaternionBasis 3) = -imaginaryUnits 2 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem quaternionBasis_one_mul_star_zero : quaternionBasis 1 * star (quaternionBasis 0) = imaginaryUnits 0 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem quaternionBasis_one_mul_star_one : quaternionBasis 1 * star (quaternionBasis 1) = 1 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem quaternionBasis_one_mul_star_two : quaternionBasis 1 * star (quaternionBasis 2) = -imaginaryUnits 2 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem quaternionBasis_one_mul_star_three : quaternionBasis 1 * star (quaternionBasis 3) = imaginaryUnits 1 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem quaternionBasis_two_mul_star_zero : quaternionBasis 2 * star (quaternionBasis 0) = imaginaryUnits 1 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem quaternionBasis_two_mul_star_one : quaternionBasis 2 * star (quaternionBasis 1) = imaginaryUnits 2 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem quaternionBasis_two_mul_star_two : quaternionBasis 2 * star (quaternionBasis 2) = 1 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem quaternionBasis_two_mul_star_three : quaternionBasis 2 * star (quaternionBasis 3) = -imaginaryUnits 0 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem quaternionBasis_three_mul_star_zero : quaternionBasis 3 * star (quaternionBasis 0) = imaginaryUnits 2 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem quaternionBasis_three_mul_star_one : quaternionBasis 3 * star (quaternionBasis 1) = -imaginaryUnits 1 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem quaternionBasis_three_mul_star_two : quaternionBasis 3 * star (quaternionBasis 2) = imaginaryUnits 0 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem quaternionBasis_three_mul_star_three : quaternionBasis 3 * star (quaternionBasis 3) = 1 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem star_quaternionBasis_zero_mul_zero : star (quaternionBasis 0) * quaternionBasis 0 = 1 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem star_quaternionBasis_zero_mul_one : star (quaternionBasis 0) * quaternionBasis 1 = imaginaryUnits 0 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem star_quaternionBasis_zero_mul_two : star (quaternionBasis 0) * quaternionBasis 2 = imaginaryUnits 1 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem star_quaternionBasis_zero_mul_three : star (quaternionBasis 0) * quaternionBasis 3 = imaginaryUnits 2 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem star_quaternionBasis_one_mul_zero : star (quaternionBasis 1) * quaternionBasis 0 = -imaginaryUnits 0 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem star_quaternionBasis_one_mul_one : star (quaternionBasis 1) * quaternionBasis 1 = 1 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem star_quaternionBasis_one_mul_two : star (quaternionBasis 1) * quaternionBasis 2 = -imaginaryUnits 2 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem star_quaternionBasis_one_mul_three : star (quaternionBasis 1) * quaternionBasis 3 = imaginaryUnits 1 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem star_quaternionBasis_two_mul_zero : star (quaternionBasis 2) * quaternionBasis 0 = -imaginaryUnits 1 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem star_quaternionBasis_two_mul_one : star (quaternionBasis 2) * quaternionBasis 1 = imaginaryUnits 2 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem star_quaternionBasis_two_mul_two : star (quaternionBasis 2) * quaternionBasis 2 = 1 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem star_quaternionBasis_two_mul_three : star (quaternionBasis 2) * quaternionBasis 3 = -imaginaryUnits 0 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem star_quaternionBasis_three_mul_zero : star (quaternionBasis 3) * quaternionBasis 0 = -imaginaryUnits 2 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem star_quaternionBasis_three_mul_one : star (quaternionBasis 3) * quaternionBasis 1 = -imaginaryUnits 1 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem star_quaternionBasis_three_mul_two : star (quaternionBasis 3) * quaternionBasis 2 = imaginaryUnits 0 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
theorem star_quaternionBasis_three_mul_three : star (quaternionBasis 3) * quaternionBasis 3 = 1 := by
  ext <;> simp [quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem sum_basis_mul_star_action_eq_neg_selfDual (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (F : Fin 4 → Fin 4 → InfinitesimalGaugeAlgebra r s)
    (hF : ∀ i j, F j i = -F i j) (v : V) :
    (1 / 2 : ℝ) • ∑ i, ∑ j, P.quaternionMul (quaternionBasis i) (P.quaternionMul (star (quaternionBasis j)) (P.infinitesimalAction (F i j) v)) =
      -P.imQuaternionTensorAction ![F 0 1 + F 2 3, F 0 2 + F 3 1, F 0 3 + F 1 2] v := by
  have qq : ∀ (a b : ℍ) (w : V), P.quaternionMul a (P.quaternionMul b w) = P.quaternionMul (a * b) w := fun a b w => by
    rw [hP.quaternionMul_mul]; rfl
  have h0 : ∀ i, F i i = 0 := fun i => by
    have h := hF i i
    have h2 : (2 : ℝ) • F i i = 0 := by
      rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  simp only [qq, Fin.sum_univ_four, quaternionBasis_zero_mul_star_zero, quaternionBasis_zero_mul_star_one, quaternionBasis_zero_mul_star_two, quaternionBasis_zero_mul_star_three, quaternionBasis_one_mul_star_zero, quaternionBasis_one_mul_star_one, quaternionBasis_one_mul_star_two, quaternionBasis_one_mul_star_three, quaternionBasis_two_mul_star_zero, quaternionBasis_two_mul_star_one, quaternionBasis_two_mul_star_two, quaternionBasis_two_mul_star_three, quaternionBasis_three_mul_star_zero, quaternionBasis_three_mul_star_one, quaternionBasis_three_mul_star_two, quaternionBasis_three_mul_star_three, hP.quaternionMul_one, map_neg, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.one_apply, h0, hF 0 1, hF 0 2, hF 0 3, hF 1 2, hF 1 3, hF 2 3, map_zero,
    ContinuousLinearMap.zero_apply, QuaternionicRepresentation.imQuaternionTensorAction, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    Fin.sum_univ_three, ContinuousLinearMap.mul_apply', map_add, ContinuousLinearMap.add_apply,
    map_sub, ContinuousLinearMap.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    Matrix.tail_cons, Matrix.head_cons]
  simp only [map_add, map_neg, add_apply, neg_apply, neg_neg, add_zero, zero_add]
  module

theorem sum_star_basis_mul_action_eq_antiSelfDual (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (F : Fin 4 → Fin 4 → InfinitesimalGaugeAlgebra r s)
    (hF : ∀ i j, F j i = -F i j) (v : V) :
    (1 / 2 : ℝ) • ∑ i, ∑ j, P.quaternionMul (star (quaternionBasis i)) (P.quaternionMul (quaternionBasis j) (P.infinitesimalAction (F i j) v)) =
      P.imQuaternionTensorAction ![F 0 1 - F 2 3, F 0 2 - F 3 1, F 0 3 - F 1 2] v := by
  have qq : ∀ (a b : ℍ) (w : V), P.quaternionMul a (P.quaternionMul b w) = P.quaternionMul (a * b) w := fun a b w => by
    rw [hP.quaternionMul_mul]; rfl
  have h0 : ∀ i, F i i = 0 := fun i => by
    have h := hF i i
    have h2 : (2 : ℝ) • F i i = 0 := by
      rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  simp only [qq, Fin.sum_univ_four, star_quaternionBasis_zero_mul_zero, star_quaternionBasis_zero_mul_one, star_quaternionBasis_zero_mul_two, star_quaternionBasis_zero_mul_three, star_quaternionBasis_one_mul_zero, star_quaternionBasis_one_mul_one, star_quaternionBasis_one_mul_two, star_quaternionBasis_one_mul_three, star_quaternionBasis_two_mul_zero, star_quaternionBasis_two_mul_one, star_quaternionBasis_two_mul_two, star_quaternionBasis_two_mul_three, star_quaternionBasis_three_mul_zero, star_quaternionBasis_three_mul_one, star_quaternionBasis_three_mul_two, star_quaternionBasis_three_mul_three, hP.quaternionMul_one, map_neg, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.one_apply, h0, hF 0 1, hF 0 2, hF 0 3, hF 1 2, hF 1 3, hF 2 3, map_zero,
    ContinuousLinearMap.zero_apply, QuaternionicRepresentation.imQuaternionTensorAction, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    Fin.sum_univ_three, ContinuousLinearMap.mul_apply', map_add, ContinuousLinearMap.add_apply,
    map_sub, ContinuousLinearMap.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    Matrix.tail_cons, Matrix.head_cons]
  module

end MonopoleEquations.ChiralOperatorSquareIdentity
