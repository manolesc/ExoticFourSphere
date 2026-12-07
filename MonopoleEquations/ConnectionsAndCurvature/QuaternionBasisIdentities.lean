import MonopoleEquations.ConnectionsAndCurvature.SpinorConnectionCurvature
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ConnectionCurvatureIdentities
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem quaternionBasis_mul_star_add_mul_star (i j : Fin 4) :
    quaternionBasis i * star (quaternionBasis j) + quaternionBasis j * star (quaternionBasis i) = if i = j then (2 : ℝ) • (1 : ℍ) else 0 := by
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> norm_num

theorem star_quaternionBasis_mul_add_star_mul (i j : Fin 4) :
    star (quaternionBasis i) * quaternionBasis j + star (quaternionBasis j) * quaternionBasis i = if i = j then (2 : ℝ) • (1 : ℍ) else 0 := by
  fin_cases i <;> fin_cases j <;> ext <;>
    simp [quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> norm_num

theorem quaternionMul_apply_quaternionMul {P : QuaternionicRepresentation r s V} (h : P.IsQuaternionicUnitary) (a b : ℍ) (u : V) : P.quaternionMul a (P.quaternionMul b u) = P.quaternionMul (a * b) u := by
  rw [h.quaternionMul_mul]; rfl

theorem quaternionMul_apply_of_eq_ite {P : QuaternionicRepresentation r s V} (h : P.IsQuaternionicUnitary) {i j : Fin 4} (c : ℍ) (hcd : c = if i = j then (2 : ℝ) • (1 : ℍ) else 0)
    (u : V) : P.quaternionMul c u = if i = j then (2 : ℝ) • u else 0 := by
  subst hcd; split_ifs <;> simp [h.quaternionMul_one]

theorem sum_connectionCoeff_smul_swap (e : Frame) (x : RealFourSpace) (i : Fin 4) (f : Fin 4 → Fin 4 → V) :
    ∑ j, ∑ k, e.connectionCoeff i j k x • f k j = -∑ j, ∑ k, e.connectionCoeff i j k x • f j k := by
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [e.connectionCoeff_swap_right i j k x, neg_smul]

theorem quaternionMul_antiSelfDualConnectionForm_star_quaternionBasis (hF : TwoFormDecomposition) {P : QuaternionicRepresentation r s V} (h : P.IsQuaternionicUnitary) (e : Frame) (x : RealFourSpace) (i j : Fin 4)
    (u : V) : P.quaternionMul (e.antiSelfDualConnectionForm x i) (P.quaternionMul (star (quaternionBasis j)) u) =
      P.quaternionMul (star (quaternionBasis j)) (P.quaternionMul (e.selfDualConnectionForm x i) u) + ∑ k, e.connectionCoeff i j k x • P.quaternionMul (star (quaternionBasis k)) u := by
  have d' : e.antiSelfDualConnectionForm x i * star (quaternionBasis j) = star (quaternionBasis j) * e.selfDualConnectionForm x i + ∑ k, e.connectionCoeff i j k x • star (quaternionBasis k) := by
    rw [← antiSelfDual_mul_star_sub_star_mul_selfDual hF e x i j]; abel
  rw [quaternionMul_apply_quaternionMul h, quaternionMul_apply_quaternionMul h, d', map_add, add_apply, map_sum]
  simp [map_smul]

theorem hasParallelAnticommutingSymbol_symbol (hF : TwoFormDecomposition) {P : QuaternionicRepresentation r s V} (e : Frame) (U : Set RealFourSpace) (A : GaugePotential r s)
    (h : P.IsQuaternionicUnitary) : HasParallelAnticommutingSymbol e U (P.positiveSpinorConnection e A) (P.negativeSpinorConnection e A) P.symbol P.adjointSymbol where
  inner_apply_eq_inner_adjoint i v w := by simp only [QuaternionicRepresentation.symbol, QuaternionicRepresentation.adjointSymbol]; rw [h.inner_quaternionMul_left, star_star]
  adjoint_comp_add_adjoint_comp i j v := by
    simp only [QuaternionicRepresentation.symbol, QuaternionicRepresentation.adjointSymbol]
    rw [quaternionMul_apply_quaternionMul h, quaternionMul_apply_quaternionMul h, ← add_apply, ← map_add]
    exact quaternionMul_apply_of_eq_ite h _ (quaternionBasis_mul_star_add_mul_star i j) v
  comp_adjoint_add_comp_adjoint i j w := by
    simp only [QuaternionicRepresentation.symbol, QuaternionicRepresentation.adjointSymbol]
    rw [quaternionMul_apply_quaternionMul h, quaternionMul_apply_quaternionMul h, ← add_apply, ← map_add]
    exact quaternionMul_apply_of_eq_ite h _ (star_quaternionBasis_mul_add_star_mul i j) w
  symbol_isParallel := ⟨contDiffOn_const, fun x _ i => by
    ext1 w
    have hsw := sum_connectionCoeff_smul_swap e x i (fun k j => P.quaternionMul (star (quaternionBasis k)) (w j))
    simp only at hsw
    simp only [Frame.directionalDeriv_const, zero_add, ContinuousLinearMap.comp_apply, principalSymbol_apply, Connection.cotangentTensor_apply,
      QuaternionicRepresentation.positiveSpinorConnection, QuaternionicRepresentation.negativeSpinorConnection, QuaternionicRepresentation.symbol, add_apply, map_sum, map_sub, map_add, map_smul,
      quaternionMul_antiSelfDualConnectionForm_star_quaternionBasis hF h, QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply h, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsw]
    abel⟩

end ConnectionCurvatureIdentities
end MonopoleEquations
