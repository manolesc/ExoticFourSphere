import MonopoleEquations.ProductDecompositionDegree.ThreeSummandInclusions
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace ThreeSummandRepresentation
open UnitChargeBlockCriterion MomentMapComponents

theorem isEquivariantProjection_connectionBlockProjections (β : Fin 3) : bifundamentalTrifundamentalDoubletRep.IsEquivariantProjection (connectionBlockProjections β) := by
  refine ⟨?_, fun v w => ?_, fun a => ?_, fun g => ?_⟩
  · ext1 v; ext1 i; fin_cases β <;> rcases i with (i | i) | i <;> simp
  · fin_cases β <;> simp [QuaternionInnerProductSpace.inner_eq_sum, Fintype.sum_sum_type]
  · ext1 v; ext1 i; fin_cases β <;> rcases i with (i | i) | i <;> simp [bifundamentalTrifundamentalDoubletRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply]
  · ext1 v; ext1 i; fin_cases β <;> rcases i with (i | i) | i <;>
      simp [bifundamentalTrifundamentalDoubletRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.rightMatrixAction_apply, Fintype.sum_sum_type, blockDiagonal]

theorem momentMap_eq_sum_inner (v : BifundamentalTrifundamentalDoubletSpace) (k : Fin 3) (α : GaugeAlgebraBasisIndex 3 2) :
    bifundamentalTrifundamentalDoubletRep.momentMap v k α = ∑ i, ⟪imaginaryUnits k * bifundamentalTrifundamentalDoubletRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector α) v i, v i⟫ := momentMap_ofMatrix _ v k α

theorem momentMap_thirdSp_blockProj_one_two_eq_zero (v : BifundamentalTrifundamentalDoubletSpace) (k m : Fin 3) :
    bifundamentalTrifundamentalDoubletRep.momentMap (connectionBlockProjections 1 v) k (.inl (2, m)) = 0 ∧ bifundamentalTrifundamentalDoubletRep.momentMap (connectionBlockProjections 2 v) k (.inl (2, m)) = 0 := by
  have h1 := fun ξ v => (bifundamentalTrifundamentalDoubletRep_infinitesimalAction_apply ξ v).1
  have h2 := fun ξ v => (bifundamentalTrifundamentalDoubletRep_infinitesimalAction_apply ξ v).2.1
  have h3 := fun ξ v => (bifundamentalTrifundamentalDoubletRep_infinitesimalAction_apply ξ v).2.2
  constructor <;> rw [momentMap_eq_sum_inner, Fintype.sum_sum_type, Fintype.sum_sum_type] <;>
    simp [h1, h2, h3, spComponent_basisVector_inl, spComponent_basisVector_inr, basisVector_apply]

theorem momentMap_projInl_thirdSp_eq_zero (v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 4)) (k m : Fin 3) : bifundamentalTrifundamentalRep.momentMap (QuaternionInnerProductSpace.projInl v) k (.inl (2, m)) = 0 := by
  have h1 := fun ξ v => (QuaternionicRepresentationFacts.bifundamentalTrifundamentalRepInfinitesimalActionEq ξ v).1
  have h2 := fun ξ v => (QuaternionicRepresentationFacts.bifundamentalTrifundamentalRepInfinitesimalActionEq ξ v).2
  rw [bifundamentalTrifundamentalRep_momentMap_apply, Fintype.sum_sum_type]
  simp [h1, h2, spComponent_basisVector_inl, spComponent_basisVector_inr, basisVector_apply, projInl_apply_inl, projInl_apply_inr]

theorem groupAction_mulSingle_zero (z : ℂ) : bifundamentalTrifundamentalDoubletRep.groupAction (1, Pi.mulSingle 0 z) =
    (1 - connectionBlockProjections 1) + z.re • connectionBlockProjections 1 + z.im • bifundamentalTrifundamentalDoubletRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr 0)) := by
  have hA : bifundamentalTrifundamentalDoubletRep.groupAction (1, Pi.mulSingle 0 z) = QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal (blockDiagonal (bifundamentalMatrix 1 1 z) (trifundamentalHalfMatrix 1 1 1)) (doubletMatrix 1 1)) := by
    change QuaternionInnerProductSpace.rightMatrixAction _ = _
    simp [bifundamentalTrifundamentalDoubletRep, QuaternionicRepresentation.ofMatrix, Pi.mulSingle_apply]
  ext1 v
  obtain ⟨h1, h2, h3⟩ := bifundamentalTrifundamentalDoubletRep_infinitesimalAction_apply (InfinitesimalGaugeAlgebra.basisVector (.inr 0)) v
  simp only [spComponent_basisVector_inr_eq_zero, basisVector_inr_apply_inr, bifundamentalAction_zero_zero, doubletAction_zero_eq_smul_sum, trifundamentalAction_zero_zero_zero] at h1 h2 h3
  ext1 i; rcases i with (i | m) | a
  · rw [hA, rightMatrixAction_blockDiagonal_inl, sum_mul_blockDiagonal_inl_eq_sum, sum_mul_bifundamentalMatrix_one_one]; simp [h1]
  · rw [hA, rightMatrixAction_blockDiagonal_inl, sum_mul_blockDiagonal_inr_eq_sum, sum_mul_trifundamentalHalfMatrix_one]; simp [h2]
  · rw [hA, rightMatrixAction_blockDiagonal_inr, sum_mul_doubletMatrix_one]; simp [h3]

theorem groupAction_mulSingle_one (z : ℂ) : bifundamentalTrifundamentalDoubletRep.groupAction (1, Pi.mulSingle 1 z) =
    (1 - connectionBlockProjections 2) + z.re • connectionBlockProjections 2 + z.im • bifundamentalTrifundamentalDoubletRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr 1)) := by
  have hA : bifundamentalTrifundamentalDoubletRep.groupAction (1, Pi.mulSingle 1 z) = QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal (blockDiagonal (bifundamentalMatrix 1 1 1) (trifundamentalHalfMatrix 1 1 1)) (doubletMatrix 1 z)) := by
    change QuaternionInnerProductSpace.rightMatrixAction _ = _
    simp [bifundamentalTrifundamentalDoubletRep, QuaternionicRepresentation.ofMatrix, Pi.mulSingle_apply]
  ext1 v
  obtain ⟨h1, h2, h3⟩ := bifundamentalTrifundamentalDoubletRep_infinitesimalAction_apply (InfinitesimalGaugeAlgebra.basisVector (.inr 1)) v
  simp only [spComponent_basisVector_inr_eq_zero, basisVector_inr_apply_inr, bifundamentalAction_zero_zero, doubletAction_zero_eq_smul_sum, trifundamentalAction_zero_zero_zero] at h1 h2 h3
  ext1 i; rcases i with (i | m) | a
  · rw [hA, rightMatrixAction_blockDiagonal_inl, sum_mul_blockDiagonal_inl_eq_sum, sum_mul_bifundamentalMatrix_one_one]; simp [h1]
  · rw [hA, rightMatrixAction_blockDiagonal_inl, sum_mul_blockDiagonal_inr_eq_sum, sum_mul_trifundamentalHalfMatrix_one]; simp [h2]
  · rw [hA, rightMatrixAction_blockDiagonal_inr, sum_mul_doubletMatrix_one]; simp [h3]

theorem isUnitChargeBlock_zero_blockProj_one : bifundamentalTrifundamentalDoubletRep.IsUnitChargeBlock 0 (connectionBlockProjections 1) := by
  obtain ⟨a, b, c, d⟩ := isEquivariantProjection_connectionBlockProjections 1
  exact isUnitChargeBlock_of_phase bifundamentalTrifundamentalDoubletRep bifundamentalTrifundamentalDoubletRep_isQuaternionicUnitary 0 (connectionBlockProjections 1) a b c d groupAction_mulSingle_zero

theorem isUnitChargeBlock_one_blockProj_two : bifundamentalTrifundamentalDoubletRep.IsUnitChargeBlock 1 (connectionBlockProjections 2) := by
  obtain ⟨a, b, c, d⟩ := isEquivariantProjection_connectionBlockProjections 2
  exact isUnitChargeBlock_of_phase bifundamentalTrifundamentalDoubletRep bifundamentalTrifundamentalDoubletRep_isQuaternionicUnitary 1 (connectionBlockProjections 2) a b c d groupAction_mulSingle_one

end ThreeSummandRepresentation
end MonopoleEquations
