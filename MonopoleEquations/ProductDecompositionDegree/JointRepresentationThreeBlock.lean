import MonopoleEquations.ProductDecompositionDegree.SecondDoubletCentralCharge
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
open BifundamentalDoubletRepresentation

namespace BifundamentalDoubletRepresentation
theorem isEquivariantProjection_of_isUnitChargeBlock {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : QuaternionicRepresentation r s V} {b : Fin s} {π : V →L[ℝ] V} (h : P.IsUnitChargeBlock b π) : P.IsEquivariantProjection π :=
  ⟨h.proj_mul_proj, h.isSymmetric, h.commute_quaternionMul, h.commute_groupAction⟩

theorem irreducibleDecomposition_bifundamentalTwoDoubletRep [Fact RepsHaveUnitChargeBlocks] [Fact IrreducibleOnSummands] : bifundamentalTwoDoubletRep.IrreducibleDecomposition 3 twoScalarBlockProjections := by
  obtain ⟨-, iU1l, iU1r, -, iU2r, -⟩ := (Fact.out : IrreducibleOnSummands)
  exact
  { isEquivariantProjection := fun β => match β with
      | 0 => isEquivariantProjection_of_isUnitChargeBlock bifundamentalTwoDoubletRep_isUnitChargeBlock_zero
      | 1 => isEquivariantProjection_of_isUnitChargeBlock bifundamentalTwoDoubletRep_isUnitChargeBlock_one
      | 2 => isEquivariantProjection_of_isUnitChargeBlock bifundamentalTwoDoubletRep_isUnitChargeBlock_two
    sum_eq_one := sum_twoScalarBlockProjections
    irreducible := fun β N hN => match β, hN with
      | 0, hN => by
        rw [twoScalarBlockProjections_zero_eq_comp_projInl] at hN ⊢; exact irreducible_of_isSubrepresentation bifundamentalTwoDoubletRep_isQuaternionicUnitary bifundamentalDoubletFirstRep_isQuaternionicUnitary isSubrepresentation_bifundamentalDoubletFirstRep iU1l N hN
      | 1, hN => by
        rw [twoScalarBlockProjections_one_eq_comp_projInr] at hN ⊢; exact irreducible_of_isSubrepresentation bifundamentalTwoDoubletRep_isQuaternionicUnitary bifundamentalDoubletFirstRep_isQuaternionicUnitary isSubrepresentation_bifundamentalDoubletFirstRep iU1r N hN
      | 2, hN => by
        rw [twoScalarBlockProjections_two_eq_comp_projInr] at hN ⊢; exact irreducible_of_isSubrepresentation bifundamentalTwoDoubletRep_isQuaternionicUnitary doubletSecondRep_isQuaternionicUnitary isSubrepresentation_bifundamentalDoubletSecondRep iU2r N hN }

theorem fin_three_eq_two_or_mem_range_zero_one : (2 : Fin 3) ∉ Set.range (![0, 1] : Fin 2 → Fin 3) ∧
    ∀ b : Fin 3, b = 2 ∨ b ∈ Set.range (![0, 1] : Fin 2 → Fin 3) := by
  refine ⟨fun ⟨c, hc⟩ => by fin_cases c <;> simp at hc, fun b => ?_⟩
  match b with
  | 0 => exact Or.inr ⟨0, rfl⟩
  | 1 => exact Or.inr ⟨1, rfl⟩
  | 2 => exact Or.inl rfl
end BifundamentalDoubletRepresentation

theorem jointRepresentationAlgebraThreeBlock [Fact RepsHaveUnitChargeBlocks] [Fact IrreducibleOnSummands] [Fact MomentMapVanishingOnStrata] [Fact ConjImMatrixKernelSign] [Fact BifundamentalDoubletFirstIsProper]
    [Fact BifundamentalDoubletSecondIsProper] [Fact ExamplesSatisfyAlgebraicHypotheses] : JointRepresentationAlgebraThreeBlock := by
  obtain ⟨sm1, hvan₂, -, -⟩ := (Fact.out : MomentMapVanishingOnStrata)
  refine ⟨inlL, projLeftL, embedBifundamentalSecondDoublet, projBifundamentalSecondDoublet, inrL, projRightL,
    ⟨⟨bifundamentalTwoDoubletRep_isQuaternionicUnitary, bifundamentalDoubletFirstRep_isQuaternionicUnitary, doubletSecondRep_isQuaternionicUnitary⟩, irreducibleDecomposition_bifundamentalTwoDoubletRep, finite_setOf_groupAction_eq_one, isSubrepresentation_bifundamentalDoubletFirstRep, isSubrepresentation_bifundamentalDoubletSecondRep, inlL_comp_projLeftL, embedBifundamentalSecondDoublet_comp_proj,
      ⟨(Fact.out : BifundamentalDoubletFirstIsProper), (Fact.out : BifundamentalDoubletSecondIsProper)⟩⟩,
    ⟨⟨bifundamentalTwoDoubletRep_isQuaternionicUnitary, bifundamentalDoubletFirstRep_isQuaternionicUnitary, jointSecondDoubletRep_isQuaternionicUnitary⟩, isSubrepresentation_bifundamentalDoubletFirstRep, isSubrepresentation_jointSecondDoubletRep, isDirectSumDecomposition_bifundamentalDoubletFirstRep.inclusion_proj_add_eq, isDirectSumDecomposition_bifundamentalDoubletFirstRep.proj_left_inclusion_right_eq_zero, fin_three_eq_two_or_mem_range_zero_one, secondDoublet_infinitesimalAction_mul_self_eq_neg_one, secondDoublet_groupAction_commute_infinitesimalAction,
      fun g hg hAd => secondDoublet_groupAction_exists_of_adjointAction_eq_one g hg hAd, ⟨secondFactorAction, secondDoublet_groupAction_eq_secondFactorAction⟩⟩,
    twoScalarBlockProjections_two_eq_inrL_comp.symm, projLeftL_comp_blockProjection_one_comp_inlL, projInr_projLeftL_and_projInl_projLeftL, fun v i m => ⟨?_, ?_⟩,
    fun v i m => (sm1 (QuaternionInnerProductSpace.projInr v) i m (fun j => projInr_apply_inl v j)).1,
    bifundamentalTwoDoubletRep_isUnitChargeBlock_zero, bifundamentalTwoDoubletRep_isUnitChargeBlock_one, bifundamentalTwoDoubletRep_isUnitChargeBlock_two, bifundamentalTwoDoubletRep_isIneffectiveCentral_neg_one, secondDoublet_isIneffectiveCentral_neg_one⟩
  · rw [twoScalarBlockProjections_one_eq_comp_projInr, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      momentMap_subrepresentation_inl bifundamentalTwoDoubletRep_isQuaternionicUnitary bifundamentalDoubletFirstRep_isQuaternionicUnitary isSubrepresentation_bifundamentalDoubletFirstRep]
    exact (sm1 _ i m (fun j => projInr_apply_inl _ j)).1
  · rw [twoScalarBlockProjections_two_eq_comp_projInr, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      momentMap_subrepresentation_inl bifundamentalTwoDoubletRep_isQuaternionicUnitary doubletSecondRep_isQuaternionicUnitary isSubrepresentation_bifundamentalDoubletSecondRep]
    exact (hvan₂ _ i m (fun j => projInr_apply_inl _ j)).1

instance instFactJointRepresentationAlgebraThreeBlock
    [Fact RepsHaveUnitChargeBlocks] [Fact IrreducibleOnSummands] [Fact MomentMapVanishingOnStrata] [Fact ConjImMatrixKernelSign] [Fact BifundamentalDoubletFirstIsProper]
    [Fact BifundamentalDoubletSecondIsProper] [Fact ExamplesSatisfyAlgebraicHypotheses] : Fact JointRepresentationAlgebraThreeBlock := ⟨jointRepresentationAlgebraThreeBlock⟩

end MonopoleEquations
