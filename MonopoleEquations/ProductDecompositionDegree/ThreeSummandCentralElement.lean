import MonopoleEquations.ProductDecompositionDegree.ThreeSummandCircleFactor
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace ThreeSummandRepresentation
open ActionKernel

theorem negSp_mem_unitary : ((-1, -1, (![-1, -1, -1], 1)) : SpinGaugeMonoid 3 2) ∈ unitary (SpinGaugeMonoid 3 2) := by
  rw [Unitary.mem_iff]
  constructor <;> ext1 <;> simp [Prod.ext_iff, funext_iff, Fin.forall_fin_succ]

theorem negSp_mul_comm (k : SpinGaugeMonoid 3 2) : ((-1, -1, (![-1, -1, -1], 1)) : SpinGaugeMonoid 3 2) * k = k * (-1, -1, (![-1, -1, -1], 1)) := by
  simp [Prod.ext_iff, funext_iff, Fin.forall_fin_succ]

theorem centralAction_neg_one_neg_one_eq_one : leftRightMulCLM (-1) (-1) = 1 := by
  ext1 x; ext1 m
  simp [leftRightMulCLM, leftRightMulMatrix_neg_one_neg_one]

theorem bifundamentalTrifundamentalDoubletRep_isIneffectiveCentral_neg_one : bifundamentalTrifundamentalDoubletRep.IsIneffectiveCentral (-1, -1, (![-1, -1, -1], 1)) := by
  refine ⟨negSp_mem_unitary, negSp_mul_comm, centralAction_neg_one_neg_one_eq_one, ?_, ?_⟩ <;>
  · ext1 v; ext1 i
    rcases i with (i | i) | i <;>
      simp [QuaternionicRepresentation.positiveAction, QuaternionicRepresentation.negativeAction, bifundamentalTrifundamentalDoubletRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply, QuaternionInnerProductSpace.rightMatrixAction_apply, Fintype.sum_sum_type,
        blockDiagonal, bifundamentalMatrix, trifundamentalHalfMatrix, doubletMatrix, conjImMatrix_neg_one, leftRightMulMatrix_neg_one_neg_one, complexMulMatrix_one, Fintype.sum_prod_type]

theorem jointTrifundamentalDoubletRep_isIneffectiveCentral_neg_one : jointTrifundamentalDoubletRep.IsIneffectiveCentral (-1, -1, (![-1, -1, -1], 1)) := by
  refine ⟨negSp_mem_unitary, negSp_mul_comm, centralAction_neg_one_neg_one_eq_one, ?_, ?_⟩ <;>
  · ext1 v; ext1 i
    simp [QuaternionicRepresentation.positiveAction, QuaternionicRepresentation.negativeAction, jointTrifundamentalDoubletRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply, QuaternionInnerProductSpace.rightMatrixAction_apply, doubletMatrix, complexMulMatrix_one]

end ThreeSummandRepresentation
end MonopoleEquations
