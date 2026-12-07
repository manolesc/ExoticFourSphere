import MonopoleEquations.GaugeRepresentations.ConjugationLiftsAndKernels
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace TrifundamentalFactorSwap

theorem rightMatrixAction_apply {ι : Type} [Fintype ι] (M : ι → ι → ℍ) (v : QuaternionInnerProductSpace ι) (i : ι) :
    QuaternionInnerProductSpace.rightMatrixAction M v i = ∑ j, v j * M i j := rfl

theorem leftMul_apply {ι : Type} [Fintype ι] (a : ℍ) (v : QuaternionInnerProductSpace ι) (i : ι) :
    QuaternionInnerProductSpace.leftMul a v i = a * v i := rfl

theorem inner_eq_re_mul_add_im_mul (a b : ℍ) : ⟪a, b⟫ = a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
  rw [Quaternion.inner_def]; simp [Quaternion.re_mul]

theorem norm_sq_eq_re_sq_add_im_sq (a : ℍ) : ‖a‖ ^ 2 = a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_re_mul_add_im_mul]; ring

def trifundamentalMatrix (m n : Fin 4) : ℍ := (1 / 2 : ℝ) • ((if m = n then 1 else 0) + ∑ j, quaternionCoords (imaginaryUnits j * quaternionBasis n) m • imaginaryUnits j)

def swapMatrix (m n : Fin 4) : ℍ := (1 / 2 : ℝ) • ((if m = n then 1 else 0) - ∑ j, quaternionCoords (quaternionBasis n * imaginaryUnits j) m • imaginaryUnits j)

theorem swapFirstSecondFactor_eq_action_trifundamentalMatrix : swapFirstSecondFactor = QuaternionInnerProductSpace.rightMatrixAction trifundamentalMatrix := rfl

theorem swapFactorsOneThree_eq_rightMatrixAction : swapFactorsOneThree = QuaternionInnerProductSpace.rightMatrixAction swapMatrix := rfl

end TrifundamentalFactorSwap
end MonopoleEquations
