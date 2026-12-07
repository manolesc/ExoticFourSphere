import MonopoleEquations.WeightedAnalysis.BifundamentalComplexStructures
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace ExponentialProductFixedVectors

theorem mul_apply_eq_apply_apply (A B : MatterSpace →L[ℝ] MatterSpace) (x : MatterSpace) : (A * B) x = A (B x) := rfl
theorem apply_apply_apply_eq_of_mul_eq {A B C D : MatterSpace →L[ℝ] MatterSpace} (h : A * B * C = D) (x : MatterSpace) : A (B (C x)) = D x := by
  rw [← h]; rfl
theorem apply_apply_eq_of_mul_eq {A B D : MatterSpace →L[ℝ] MatterSpace} (h : A * B = D) (x : MatterSpace) : A (B x) = D x := by
  rw [← h]; rfl

theorem rightMulJ_cosAddSinMul (a : ℝ) (y : MatterSpace) : rightMulJ (cosAddSinMul a rightMulJ y) = cosAddSinMul (a + Real.pi / 2) rightMulJ y := by
  have hq : rightMulJ (rightMulJ y) = -y := by rw [apply_apply_eq_of_mul_eq rightMulJ_mul_self]; rfl
  simp only [cosAddSinMul_apply, map_add, map_smul, hq, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  module

theorem mem_ker_inf_ker_iff {M N : MatterSpace →L[ℝ] MatterSpace} (x : MatterSpace) :
    x ∈ LinearMap.ker (M : MatterSpace →ₗ[ℝ] MatterSpace) ⊓ LinearMap.ker (N : MatterSpace →ₗ[ℝ] MatterSpace) ↔ M x = 0 ∧ N x = 0 := by
  simp [LinearMap.mem_ker]

theorem apply_mem_ker_inf_ker_of_commute {M N C : MatterSpace →L[ℝ] MatterSpace} (hM : Commute C M) (hN : Commute C N) (x : MatterSpace)
    (hx : x ∈ LinearMap.ker (M : MatterSpace →ₗ[ℝ] MatterSpace) ⊓ LinearMap.ker (N : MatterSpace →ₗ[ℝ] MatterSpace)) :
    C x ∈ LinearMap.ker (M : MatterSpace →ₗ[ℝ] MatterSpace) ⊓ LinearMap.ker (N : MatterSpace →ₗ[ℝ] MatterSpace) := by
  rw [mem_ker_inf_ker_iff] at hx ⊢
  exact ⟨by rw [← apply_apply_comm_of_commute hM, hx.1, map_zero], by rw [← apply_apply_comm_of_commute hN, hx.2, map_zero]⟩

theorem apply_apply_eq_neg_of_mem_ker_inf_ker {M : MatterSpace →L[ℝ] MatterSpace} {C : MatterSpace →L[ℝ] MatterSpace} (x : MatterSpace)
    (hx : x ∈ LinearMap.ker (M : MatterSpace →ₗ[ℝ] MatterSpace) ⊓ LinearMap.ker ((C * C + 1 : MatterSpace →L[ℝ] MatterSpace) : MatterSpace →ₗ[ℝ] MatterSpace)) :
    C (C x) = -x := by
  rw [mem_ker_inf_ker_iff] at hx
  exact eq_neg_of_add_eq_zero_left hx.2

theorem tripletHalfRotation_apply_apply_apply (x : MatterSpace) : tripletHalfRotation (tripletHalfRotation (tripletHalfRotation x)) = -tripletHalfRotation x := apply_apply_apply_eq_of_mul_eq tripletHalfRotation_cube x
theorem bifundamentalComplexStructure_apply_apply_apply (x : MatterSpace) : bifundamentalComplexStructure (bifundamentalComplexStructure (bifundamentalComplexStructure x)) = -bifundamentalComplexStructure x := apply_apply_apply_eq_of_mul_eq bifundamentalComplexStructure_cube x
theorem secondBlockComplexStructure_apply_apply_apply (x : MatterSpace) : secondBlockComplexStructure (secondBlockComplexStructure (secondBlockComplexStructure x)) = -secondBlockComplexStructure x := apply_apply_apply_eq_of_mul_eq secondBlockComplexStructure_cube x
theorem rightMulJ_apply_apply (x : MatterSpace) : rightMulJ (rightMulJ x) = -x := apply_apply_eq_of_mul_eq rightMulJ_mul_self x
theorem tripletHalfRotation_secondBlockComplexStructure (x : MatterSpace) : tripletHalfRotation (secondBlockComplexStructure x) = 0 := apply_apply_eq_of_mul_eq tripletHalfRotation_mul_secondBlockComplexStructure x
theorem secondBlockComplexStructure_tripletHalfRotation (x : MatterSpace) : secondBlockComplexStructure (tripletHalfRotation x) = 0 := apply_apply_eq_of_mul_eq secondBlockComplexStructure_mul_tripletHalfRotation x
theorem bifundamentalComplexStructure_secondBlockComplexStructure (x : MatterSpace) : bifundamentalComplexStructure (secondBlockComplexStructure x) = 0 := apply_apply_eq_of_mul_eq bifundamentalComplexStructure_mul_secondBlockComplexStructure x
theorem secondBlockComplexStructure_bifundamentalComplexStructure (x : MatterSpace) : secondBlockComplexStructure (bifundamentalComplexStructure x) = 0 := apply_apply_eq_of_mul_eq secondBlockComplexStructure_mul_bifundamentalComplexStructure x
theorem complexStructure_sq_add_sq_apply (x : MatterSpace) : bifundamentalComplexStructure (bifundamentalComplexStructure x) + secondBlockComplexStructure (secondBlockComplexStructure x) = -x := by
  rw [← mul_apply_eq_apply_apply bifundamentalComplexStructure bifundamentalComplexStructure, ← mul_apply_eq_apply_apply secondBlockComplexStructure secondBlockComplexStructure, ← ContinuousLinearMap.add_apply, complexStructures_mul_self_add_mul_self_eq_neg_one]; rfl

theorem commute_mul_self_add_one {C X : MatterSpace →L[ℝ] MatterSpace} (h : Commute C X) : Commute C (X * X + 1) :=
  (h.mul_right h).add_right (Commute.one_right C)

def exponentialProductOperator (a b c d : ℝ) : MatterSpace →L[ℝ] MatterSpace := rightMulJ * (1 + (2 : ℝ) • (tripletHalfRotation * tripletHalfRotation)) *
  (NormedSpace.exp (a • rightMulJ) * NormedSpace.exp (b • tripletHalfRotation) * NormedSpace.exp (c • bifundamentalComplexStructure) * NormedSpace.exp (d • secondBlockComplexStructure))

theorem exponentialProductOperator_apply (a b c d : ℝ) (x : MatterSpace) : exponentialProductOperator a b c d x = rightMulJ ((1 + (2 : ℝ) • (tripletHalfRotation * tripletHalfRotation))
    (NormedSpace.exp (a • rightMulJ) (NormedSpace.exp (b • tripletHalfRotation) (NormedSpace.exp (c • bifundamentalComplexStructure) (NormedSpace.exp (d • secondBlockComplexStructure) x))))) :=
  rfl

theorem one_add_two_smul_mul_self_apply (x : MatterSpace) : (1 + (2 : ℝ) • (tripletHalfRotation * tripletHalfRotation)) x = x + (2 : ℝ) • tripletHalfRotation (tripletHalfRotation x) := rfl

theorem exponentialProductOperator_commute (a b c d : ℝ) {X : MatterSpace →L[ℝ] MatterSpace} (h1 : Commute rightMulJ X) (h2 : Commute tripletHalfRotation X) (h3 : Commute bifundamentalComplexStructure X)
    (h4 : Commute secondBlockComplexStructure X) : Commute (exponentialProductOperator a b c d) X :=
  (h1.mul_left ((Commute.one_left X).add_left ((h2.mul_left h2).smul_left _))).mul_left
    ((((h1.smul_left a).exp_left.mul_left ((h2.smul_left b).exp_left)).mul_left
      ((h3.smul_left c).exp_left)).mul_left ((h4.smul_left d).exp_left))

theorem exp_smul_add_eq_mul_exp (a b c d : ℝ) : NormedSpace.exp (a • rightMulJ + b • tripletHalfRotation + c • bifundamentalComplexStructure + d • secondBlockComplexStructure) =
    NormedSpace.exp (a • rightMulJ) * NormedSpace.exp (b • tripletHalfRotation) * NormedSpace.exp (c • bifundamentalComplexStructure) * NormedSpace.exp (d • secondBlockComplexStructure) := by
  rw [exp_add_of_commute ((((commute_rightMulJ_secondBlockComplexStructure.smul_left a).smul_right d).add_left ((commute_tripletHalfRotation_secondBlockComplexStructure.smul_left b).smul_right d)).add_left
      ((commute_bifundamentalComplexStructure_secondBlockComplexStructure.smul_left c).smul_right d)),
    exp_add_of_commute (((commute_rightMulJ_bifundamentalComplexStructure.smul_left a).smul_right c).add_left ((commute_tripletHalfRotation_bifundamentalComplexStructure.smul_left b).smul_right c)),
    exp_add_of_commute ((commute_rightMulJ_tripletHalfRotation.smul_left a).smul_right b)]

end ExponentialProductFixedVectors
end MonopoleEquations
