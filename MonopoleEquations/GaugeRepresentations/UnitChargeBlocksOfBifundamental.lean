import MonopoleEquations.GaugeRepresentations.PhaseBlockProjections
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.UnitChargeBlockCriterion

theorem bifundamentalRep_groupAction_phase (z : ℂ) : bifundamentalRep.groupAction (1, Pi.mulSingle 0 z) =
    (1 - 1) + z.re • 1 + z.im • bifundamentalRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr 0)) := by
  have hA : bifundamentalRep.groupAction (1, Pi.mulSingle 0 z) = QuaternionInnerProductSpace.rightMatrixAction (bifundamentalMatrix 1 1 z) := by
    change QuaternionInnerProductSpace.rightMatrixAction _ = _
    simp [bifundamentalRep, QuaternionicRepresentation.ofMatrix]
  ext1 v; refine PiLp.ext fun i => ?_
  have hr := (Fact.out : BifundamentalRepInfinitesimalActionEq) (InfinitesimalGaugeAlgebra.basisVector (.inr 0)) v i
  simp only [spComponent_basisVector_inr_eq_zero, basisVector_inr_apply_inr, bifundamentalAction_zero_zero] at hr
  rw [hA, QuaternionInnerProductSpace.rightMatrixAction_apply, sum_mul_bifundamentalMatrix_one_one]
  simp [hr]

theorem bifundamentalDoubletFirstRep_groupAction_phase_inl (z : ℂ) : bifundamentalDoubletFirstRep.groupAction (1, Pi.mulSingle 0 z) =
    (1 - QuaternionInnerProductSpace.projInl) + z.re • QuaternionInnerProductSpace.projInl + z.im • bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr 0)) := by
  have hA : bifundamentalDoubletFirstRep.groupAction (1, Pi.mulSingle 0 z) = QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal (bifundamentalMatrix 1 1 z) (doubletMatrix 1 1)) := by
    change QuaternionInnerProductSpace.rightMatrixAction _ = _
    simp [bifundamentalDoubletFirstRep, QuaternionicRepresentation.ofMatrix, Pi.mulSingle_apply]
  ext1 v
  obtain ⟨h1, h2⟩ := (Fact.out : BifundamentalDoubletFirstRepInfinitesimalActionEq) (InfinitesimalGaugeAlgebra.basisVector (.inr 0)) v
  simp only [spComponent_basisVector_inr_eq_zero, basisVector_inr_apply_inr, bifundamentalAction_zero_zero, doubletAction_zero_eq_smul_sum, trifundamentalAction_zero_zero_zero] at h1 h2
  refine ext_inl_inr (fun i => ?_) (fun a => ?_)
  · rw [hA, rightMatrixAction_blockDiagonal_inl, sum_mul_bifundamentalMatrix_one_one]; simp [h1, projInl_apply_inl]
  · rw [hA, rightMatrixAction_blockDiagonal_inr, sum_mul_doubletMatrix_one]; simp [h2, projInl_apply_inr]

theorem bifundamentalDoubletFirstRep_groupAction_phase_inr (z : ℂ) : bifundamentalDoubletFirstRep.groupAction (1, Pi.mulSingle 1 z) =
    (1 - QuaternionInnerProductSpace.projInr) + z.re • QuaternionInnerProductSpace.projInr + z.im • bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr 1)) := by
  have hA : bifundamentalDoubletFirstRep.groupAction (1, Pi.mulSingle 1 z) = QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal (bifundamentalMatrix 1 1 1) (doubletMatrix 1 z)) := by
    change QuaternionInnerProductSpace.rightMatrixAction _ = _
    simp [bifundamentalDoubletFirstRep, QuaternionicRepresentation.ofMatrix, Pi.mulSingle_apply]
  ext1 v
  obtain ⟨h1, h2⟩ := (Fact.out : BifundamentalDoubletFirstRepInfinitesimalActionEq) (InfinitesimalGaugeAlgebra.basisVector (.inr 1)) v
  simp only [spComponent_basisVector_inr_eq_zero, basisVector_inr_apply_inr, bifundamentalAction_zero_zero, doubletAction_zero_eq_smul_sum, trifundamentalAction_zero_zero_zero] at h1 h2
  refine ext_inl_inr (fun i => ?_) (fun a => ?_)
  · rw [hA, rightMatrixAction_blockDiagonal_inl, sum_mul_bifundamentalMatrix_one_one]; simp [h1, projInr_apply_inl]
  · rw [hA, rightMatrixAction_blockDiagonal_inr, sum_mul_doubletMatrix_one]; simp [h2, projInr_inr]

theorem bifundamentalDoubletSecondRep_groupAction_phase_inl (z : ℂ) : bifundamentalDoubletSecondRep.groupAction (1, Pi.mulSingle 0 z) =
    (1 - QuaternionInnerProductSpace.projInl) + z.re • QuaternionInnerProductSpace.projInl + z.im • bifundamentalDoubletSecondRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr 0)) := by
  have hA : bifundamentalDoubletSecondRep.groupAction (1, Pi.mulSingle 0 z) = QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal (bifundamentalMatrix 1 1 z) (doubletMatrix 1 1)) := by
    change QuaternionInnerProductSpace.rightMatrixAction _ = _
    simp [bifundamentalDoubletSecondRep, QuaternionicRepresentation.ofMatrix, Pi.mulSingle_apply]
  ext1 v
  obtain ⟨h1, h2⟩ := (Fact.out : BifundamentalDoubletSecondRepInfinitesimalActionEq) (InfinitesimalGaugeAlgebra.basisVector (.inr 0)) v
  simp only [spComponent_basisVector_inr_eq_zero, basisVector_inr_apply_inr, bifundamentalAction_zero_zero, doubletAction_zero_eq_smul_sum, trifundamentalAction_zero_zero_zero] at h1 h2
  refine ext_inl_inr (fun i => ?_) (fun a => ?_)
  · rw [hA, rightMatrixAction_blockDiagonal_inl, sum_mul_bifundamentalMatrix_one_one]; simp [h1, projInl_apply_inl]
  · rw [hA, rightMatrixAction_blockDiagonal_inr, sum_mul_doubletMatrix_one]; simp [h2, projInl_apply_inr]

theorem bifundamentalDoubletSecondRep_groupAction_phase_inr (z : ℂ) : bifundamentalDoubletSecondRep.groupAction (1, Pi.mulSingle 1 z) =
    (1 - QuaternionInnerProductSpace.projInr) + z.re • QuaternionInnerProductSpace.projInr + z.im • bifundamentalDoubletSecondRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr 1)) := by
  have hA : bifundamentalDoubletSecondRep.groupAction (1, Pi.mulSingle 1 z) = QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal (bifundamentalMatrix 1 1 1) (doubletMatrix 1 z)) := by
    change QuaternionInnerProductSpace.rightMatrixAction _ = _
    simp [bifundamentalDoubletSecondRep, QuaternionicRepresentation.ofMatrix, Pi.mulSingle_apply]
  ext1 v
  obtain ⟨h1, h2⟩ := (Fact.out : BifundamentalDoubletSecondRepInfinitesimalActionEq) (InfinitesimalGaugeAlgebra.basisVector (.inr 1)) v
  simp only [spComponent_basisVector_inr_eq_zero, basisVector_inr_apply_inr, bifundamentalAction_zero_zero, doubletAction_zero_eq_smul_sum, trifundamentalAction_zero_zero_zero] at h1 h2
  refine ext_inl_inr (fun i => ?_) (fun a => ?_)
  · rw [hA, rightMatrixAction_blockDiagonal_inl, sum_mul_bifundamentalMatrix_one_one]; simp [h1, projInr_apply_inl]
  · rw [hA, rightMatrixAction_blockDiagonal_inr, sum_mul_doubletMatrix_one]; simp [h2, projInr_inr]

theorem bifundamentalTrifundamentalRep_groupAction_phase (z : ℂ) : bifundamentalTrifundamentalRep.groupAction (1, Pi.mulSingle 0 z) =
    (1 - QuaternionInnerProductSpace.projInl) + z.re • QuaternionInnerProductSpace.projInl + z.im • bifundamentalTrifundamentalRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr 0)) := by
  have hA : bifundamentalTrifundamentalRep.groupAction (1, Pi.mulSingle 0 z) = QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal (bifundamentalMatrix 1 1 z) (trifundamentalHalfMatrix 1 1 1)) := by
    change QuaternionInnerProductSpace.rightMatrixAction _ = _
    simp [bifundamentalTrifundamentalRep, QuaternionicRepresentation.ofMatrix, Pi.mulSingle_apply]
  ext1 v
  obtain ⟨h1, h2⟩ := (Fact.out : BifundamentalTrifundamentalRepInfinitesimalActionEq) (InfinitesimalGaugeAlgebra.basisVector (.inr 0)) v
  simp only [spComponent_basisVector_inr_eq_zero, basisVector_inr_apply_inr, bifundamentalAction_zero_zero, doubletAction_zero_eq_smul_sum, trifundamentalAction_zero_zero_zero] at h1 h2
  refine ext_inl_inr (fun i => ?_) (fun a => ?_)
  · rw [hA, rightMatrixAction_blockDiagonal_inl, sum_mul_bifundamentalMatrix_one_one]; simp [h1, projInl_apply_inl]
  · rw [hA, rightMatrixAction_blockDiagonal_inr, sum_mul_trifundamentalHalfMatrix_one]; simp [h2, projInl_apply_inr]

end MonopoleEquations.UnitChargeBlockCriterion

namespace MonopoleEquations
open UnitChargeBlockCriterion

theorem repsHaveUnitChargeBlocks_holds : RepsHaveUnitChargeBlocks := by
  have L1 := idem_symm_commute_of_apply_eq_ite (QuaternionInnerProductSpace.projInl : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2) →L[ℝ] _) True False
    (fun v i => by simp [projInl_apply_inl]) (fun v i => by simp [projInl_apply_inr])
  have R1 := idem_symm_commute_of_apply_eq_ite (QuaternionInnerProductSpace.projInr : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2) →L[ℝ] _) False True
    (fun v i => by simp [projInr_apply_inl]) (fun v i => by simp [projInr_inr])
  have L2 := idem_symm_commute_of_apply_eq_ite (QuaternionInnerProductSpace.projInl : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 4) →L[ℝ] _) True False
    (fun v i => by simp [projInl_apply_inl]) (fun v i => by simp [projInl_apply_inr])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, projInl_add_projInr, projInl_add_projInr⟩
  · exact isUnitChargeBlock_of_phase bifundamentalRep (Fact.out : BifundamentalRepIsQuaternionicUnitary) 0 1 (one_mul 1) (fun v w => rfl)
      (fun a => by rw [one_mul, mul_one]) (fun g => by rw [one_mul, mul_one]) bifundamentalRep_groupAction_phase
  · exact isUnitChargeBlock_of_phase bifundamentalDoubletFirstRep (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary) 0 QuaternionInnerProductSpace.projInl L1.1 L1.2.1 L1.2.2.1
      (fun g => L1.2.2.2 _ _) bifundamentalDoubletFirstRep_groupAction_phase_inl
  · exact isUnitChargeBlock_of_phase bifundamentalDoubletFirstRep (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary) 1 QuaternionInnerProductSpace.projInr R1.1 R1.2.1 R1.2.2.1
      (fun g => R1.2.2.2 _ _) bifundamentalDoubletFirstRep_groupAction_phase_inr
  · exact isUnitChargeBlock_of_phase bifundamentalDoubletSecondRep (Fact.out : BifundamentalDoubletSecondRepIsQuaternionicUnitary) 0 QuaternionInnerProductSpace.projInl L1.1 L1.2.1 L1.2.2.1
      (fun g => L1.2.2.2 _ _) bifundamentalDoubletSecondRep_groupAction_phase_inl
  · exact isUnitChargeBlock_of_phase bifundamentalDoubletSecondRep (Fact.out : BifundamentalDoubletSecondRepIsQuaternionicUnitary) 1 QuaternionInnerProductSpace.projInr R1.1 R1.2.1 R1.2.2.1
      (fun g => R1.2.2.2 _ _) bifundamentalDoubletSecondRep_groupAction_phase_inr
  · exact isUnitChargeBlock_of_phase bifundamentalTrifundamentalRep (Fact.out : BifundamentalTrifundamentalRepIsQuaternionicUnitary) 0 QuaternionInnerProductSpace.projInl L2.1 L2.2.1 L2.2.2.1
      (fun g => L2.2.2.2 _ _) bifundamentalTrifundamentalRep_groupAction_phase

instance instFactRepsHaveUnitChargeBlocks : Fact RepsHaveUnitChargeBlocks := ⟨repsHaveUnitChargeBlocks_holds⟩

end MonopoleEquations
