import MonopoleEquations.ProductDecompositionDegree.BifundamentalDoubletEmbeddings
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace BifundamentalDoubletRepresentation

theorem isSubrepresentation_bifundamentalDoubletFirstRep : IsSubrepresentation bifundamentalDoubletFirstRep bifundamentalTwoDoubletRep ![0, 1] inlL projLeftL where
  injective_factorIndex := by decide
  inner_incl_eq_inner_proj := inner_inlL_eq_inner_projLeftL
  proj_incl v := by ext1 i; rfl
  quaternionMul_incl a v := by
    ext1 i; rcases i with i | i <;> simp [bifundamentalTwoDoubletRep, bifundamentalDoubletFirstRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply]
  groupAction_incl g v := by
    ext1 i; rcases i with (i | i) | i <;>
      simp [bifundamentalTwoDoubletRep, bifundamentalDoubletFirstRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.rightMatrixAction_apply, blockDiagonal, Fintype.sum_sum_type, GaugeAmbientAlgebra.restrict]

theorem isSubrepresentation_bifundamentalDoubletSecondRep : IsSubrepresentation bifundamentalDoubletSecondRep bifundamentalTwoDoubletRep ![0, 2] embedBifundamentalSecondDoublet projBifundamentalSecondDoublet where
  injective_factorIndex := by decide
  inner_incl_eq_inner_proj w v := by simp [PiLp.inner_apply, Fintype.sum_sum_type]
  proj_incl v := by ext1 i; rcases i with i | i <;> rfl
  quaternionMul_incl a v := by
    ext1 i; rcases i with (i | i) | i <;> simp [bifundamentalTwoDoubletRep, bifundamentalDoubletSecondRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply]
  groupAction_incl g v := by
    ext1 i; rcases i with (i | i) | i <;>
      simp [bifundamentalTwoDoubletRep, bifundamentalDoubletSecondRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.rightMatrixAction_apply, blockDiagonal, Fintype.sum_sum_type, GaugeAmbientAlgebra.restrict]

theorem isSubrepresentation_jointSecondDoubletRep : IsSubrepresentation jointSecondDoubletRep bifundamentalTwoDoubletRep id inrL projRightL where
  injective_factorIndex := Function.injective_id
  inner_incl_eq_inner_proj := inner_inrL_eq_inner_projRightL
  proj_incl v := by ext1 i; rfl
  quaternionMul_incl a v := by
    ext1 i; rcases i with i | i <;> simp [bifundamentalTwoDoubletRep, jointSecondDoubletRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply]
  groupAction_incl g v := by
    ext1 i; rcases i with (i | i) | i <;>
      simp [bifundamentalTwoDoubletRep, jointSecondDoubletRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.rightMatrixAction_apply, blockDiagonal, Fintype.sum_sum_type, GaugeAmbientAlgebra.restrict]

theorem isSubrepresentation_firstDoubletRep : IsSubrepresentation firstDoubletRep bifundamentalTwoDoubletRep id embedFirstDoublet projFirstDoublet where
  injective_factorIndex := Function.injective_id
  inner_incl_eq_inner_proj w v := by simp [PiLp.inner_apply, Fintype.sum_sum_type]
  proj_incl v := by ext1 i; rfl
  quaternionMul_incl a v := by
    ext1 i; rcases i with (i | i) | i <;> simp [bifundamentalTwoDoubletRep, firstDoubletRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply]
  groupAction_incl g v := by
    ext1 i; rcases i with (i | i) | i <;>
      simp [bifundamentalTwoDoubletRep, firstDoubletRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.rightMatrixAction_apply, blockDiagonal, Fintype.sum_sum_type, GaugeAmbientAlgebra.restrict]

theorem isDirectSumDecomposition_bifundamentalDoubletFirstRep : IsDirectSumDecomposition bifundamentalTwoDoubletRep bifundamentalDoubletFirstRep ![0, 1] inlL projLeftL jointSecondDoubletRep id inrL projRightL where
  isQuaternionicUnitary_all := ⟨bifundamentalTwoDoubletRep_isQuaternionicUnitary, bifundamentalDoubletFirstRep_isQuaternionicUnitary, jointSecondDoubletRep_isQuaternionicUnitary⟩
  isSubrepresentation_left := isSubrepresentation_bifundamentalDoubletFirstRep
  isSubrepresentation_right := isSubrepresentation_jointSecondDoubletRep
  inclusion_proj_add_eq v := by ext1 i; rcases i with (i | i) | i <;> simp
  proj_left_inclusion_right_eq_zero w := by ext1 i; simp
  proj_right_inclusion_left_eq_zero w := by ext1 i; simp

theorem isDirectSumDecomposition_bifundamentalDoubletSecondRep : IsDirectSumDecomposition bifundamentalTwoDoubletRep bifundamentalDoubletSecondRep ![0, 2] embedBifundamentalSecondDoublet projBifundamentalSecondDoublet firstDoubletRep id embedFirstDoublet projFirstDoublet where
  isQuaternionicUnitary_all := ⟨bifundamentalTwoDoubletRep_isQuaternionicUnitary, doubletSecondRep_isQuaternionicUnitary, firstDoubletRep_isQuaternionicUnitary⟩
  isSubrepresentation_left := isSubrepresentation_bifundamentalDoubletSecondRep
  isSubrepresentation_right := isSubrepresentation_firstDoubletRep
  inclusion_proj_add_eq v := by ext1 i; rcases i with (i | i) | i <;> simp
  proj_left_inclusion_right_eq_zero w := by ext1 i; rcases i with i | i <;> simp
  proj_right_inclusion_left_eq_zero w := by ext1 i; simp

@[simp] theorem twoScalarBlockProjections_zero_apply_inl_inl (v : BifundamentalTwoDoubletSpace) (i : BifundamentalIndex) : twoScalarBlockProjections 0 v (.inl (.inl i)) = v (.inl (.inl i)) := by
  simp [twoScalarBlockProjections, QuaternionInnerProductSpace.rightMatrixAction_apply, blockDiagonal, Fintype.sum_sum_type]
@[simp] theorem twoScalarBlockProjections_zero_apply_inl_inr (v : BifundamentalTwoDoubletSpace) (i : Fin 2) : twoScalarBlockProjections 0 v (.inl (.inr i)) = 0 := by
  simp [twoScalarBlockProjections, QuaternionInnerProductSpace.rightMatrixAction_apply, blockDiagonal, Fintype.sum_sum_type]
@[simp] theorem twoScalarBlockProjections_zero_apply_inr (v : BifundamentalTwoDoubletSpace) (i : Fin 2) : twoScalarBlockProjections 0 v (.inr i) = 0 := by
  simp [twoScalarBlockProjections, QuaternionInnerProductSpace.rightMatrixAction_apply, blockDiagonal, Fintype.sum_sum_type]
@[simp] theorem twoScalarBlockProjections_one_apply_inl_inl (v : BifundamentalTwoDoubletSpace) (i : BifundamentalIndex) : twoScalarBlockProjections 1 v (.inl (.inl i)) = 0 := by
  simp [twoScalarBlockProjections, QuaternionInnerProductSpace.rightMatrixAction_apply, blockDiagonal, Fintype.sum_sum_type]
@[simp] theorem twoScalarBlockProjections_one_apply_inl_inr (v : BifundamentalTwoDoubletSpace) (i : Fin 2) : twoScalarBlockProjections 1 v (.inl (.inr i)) = v (.inl (.inr i)) := by
  simp [twoScalarBlockProjections, QuaternionInnerProductSpace.rightMatrixAction_apply, blockDiagonal, Fintype.sum_sum_type]
@[simp] theorem twoScalarBlockProjections_one_apply_inr (v : BifundamentalTwoDoubletSpace) (i : Fin 2) : twoScalarBlockProjections 1 v (.inr i) = 0 := by
  simp [twoScalarBlockProjections, QuaternionInnerProductSpace.rightMatrixAction_apply, blockDiagonal, Fintype.sum_sum_type]
@[simp] theorem twoScalarBlockProjections_two_apply_inl (v : BifundamentalTwoDoubletSpace) (i : BifundamentalIndex ⊕ Fin 2) : twoScalarBlockProjections 2 v (.inl i) = 0 := by
  simp [twoScalarBlockProjections]
@[simp] theorem twoScalarBlockProjections_two_apply_inr (v : BifundamentalTwoDoubletSpace) (i : Fin 2) : twoScalarBlockProjections 2 v (.inr i) = v (.inr i) := by
  simp [twoScalarBlockProjections]

theorem twoScalarBlockProjections_zero_eq_comp_projInl : twoScalarBlockProjections 0 = inlL ∘L QuaternionInnerProductSpace.projInl ∘L projLeftL := by
  ext1 v; ext1 i; rcases i with (i | i) | i <;> simp
theorem twoScalarBlockProjections_one_eq_comp_projInr : twoScalarBlockProjections 1 = inlL ∘L QuaternionInnerProductSpace.projInr ∘L projLeftL := by
  ext1 v; ext1 i; rcases i with (i | i) | i <;> simp
theorem twoScalarBlockProjections_two_eq_comp_projInr : twoScalarBlockProjections 2 = embedBifundamentalSecondDoublet ∘L QuaternionInnerProductSpace.projInr ∘L projBifundamentalSecondDoublet := by
  ext1 v; ext1 i; rcases i with (i | i) | i <;> simp
theorem twoScalarBlockProjections_two_eq_inrL_comp : twoScalarBlockProjections 2 = inrL ∘L projRightL := by
  ext1 v; ext1 i; rcases i with (i | i) | i <;> simp
theorem sum_twoScalarBlockProjections : ∑ β, twoScalarBlockProjections β = 1 := by
  rw [Fin.sum_univ_three]
  ext1 v; ext1 i; rcases i with (i | i) | i <;> simp
theorem inlL_comp_projLeftL : inlL ∘L projLeftL = twoScalarBlockProjections 0 + twoScalarBlockProjections 1 := by
  ext1 v; ext1 i; rcases i with (i | i) | i <;> simp
theorem embedBifundamentalSecondDoublet_comp_proj : embedBifundamentalSecondDoublet ∘L projBifundamentalSecondDoublet = twoScalarBlockProjections 0 + twoScalarBlockProjections 2 := by
  ext1 v; ext1 i; rcases i with (i | i) | i <;> simp
theorem projLeftL_comp_blockProjection_one_comp_inlL : projLeftL ∘L twoScalarBlockProjections 1 ∘L inlL = (QuaternionInnerProductSpace.projInr : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2) →L[ℝ] _) := by
  ext1 v; ext1 i; rcases i with i | i <;> simp
theorem projInr_projLeftL_and_projInl_projLeftL (v : BifundamentalTwoDoubletSpace) : QuaternionInnerProductSpace.projInr (projLeftL v) = projLeftL (twoScalarBlockProjections 1 v) ∧ QuaternionInnerProductSpace.projInl (projLeftL v) = projLeftL (twoScalarBlockProjections 0 v) := by
  constructor <;> (ext1 i; rcases i with i | i <;> simp)

theorem inrL_injective : Function.Injective (inrL : QuaternionInnerProductSpace (Fin 2) →L[ℝ] BifundamentalTwoDoubletSpace) := isDirectSumDecomposition_bifundamentalDoubletFirstRep.swap.left_injective
theorem embedFirstDoublet_injective : Function.Injective embedFirstDoublet := isDirectSumDecomposition_bifundamentalDoubletSecondRep.swap.left_injective

theorem infinitesimalGaugeAlgebra_restrict_id {r s : ℕ} (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.restrict id ξ = ξ := by
  ext α; rcases α with p | c <;> rfl

theorem secondDoublet_infinitesimalAction_basisVector_eq_zero [Fact RepsHaveUnitChargeBlocks] (b : Fin 3) (hb : b ≠ 2) : jointSecondDoubletRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b)) = 0 := by
  ext1 w
  apply inrL_injective
  have h1 := infinitesimalAction_map_of_intertwines bifundamentalTwoDoubletRep_isQuaternionicUnitary jointSecondDoubletRep_isQuaternionicUnitary isSubrepresentation_jointSecondDoubletRep.groupAction_incl (InfinitesimalGaugeAlgebra.basisVector (.inr b)) w
  have h2 := infinitesimalAction_map_of_intertwines bifundamentalTwoDoubletRep_isQuaternionicUnitary doubletSecondRep_isQuaternionicUnitary isSubrepresentation_bifundamentalDoubletSecondRep.groupAction_incl (InfinitesimalGaugeAlgebra.basisVector (.inr b)) (inrL w)
  rw [infinitesimalGaugeAlgebra_restrict_id] at h1
  have he : (inrL w : BifundamentalTwoDoubletSpace) = embedBifundamentalSecondDoublet (inrL w) := by ext1 i; rcases i with (i | i) | i <;> simp
  rw [← h1, he, h2]
  obtain ⟨-, -, -, bU2l, -, -⟩ := (Fact.out : RepsHaveUnitChargeBlocks)
  match b, hb with
  | 0, _ =>
    rw [restrict_basisVector_inr (b := 0) (b₁ := 0) isSubrepresentation_bifundamentalDoubletSecondRep.injective_factorIndex rfl, ← bU2l.basisVector_mul_proj]
    have : QuaternionInnerProductSpace.projInl (inrL w : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) = 0 := by ext1 i; rcases i with i | i <;> simp
    simp [this]
  | 1, _ =>
    have hn : (1 : Fin 3) ∉ Set.range (![0, 2] : Fin 2 → Fin 3) := by
      rintro ⟨c, hc⟩; fin_cases c <;> simp at hc
    simp [restrict_basisVector_inr_of_notMem_range hn]
  | 2, hb => exact absurd rfl hb

theorem firstDoublet_infinitesimalAction_basisVector_eq_zero : firstDoubletRep.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr 2)) = 0 := by
  ext1 w
  apply embedFirstDoublet_injective
  have h1 := infinitesimalAction_map_of_intertwines bifundamentalTwoDoubletRep_isQuaternionicUnitary firstDoubletRep_isQuaternionicUnitary isSubrepresentation_firstDoubletRep.groupAction_incl (InfinitesimalGaugeAlgebra.basisVector (.inr 2)) w
  have h2 := infinitesimalAction_map_of_intertwines bifundamentalTwoDoubletRep_isQuaternionicUnitary bifundamentalDoubletFirstRep_isQuaternionicUnitary isSubrepresentation_bifundamentalDoubletFirstRep.groupAction_incl (InfinitesimalGaugeAlgebra.basisVector (.inr 2)) (inrL w)
  rw [infinitesimalGaugeAlgebra_restrict_id] at h1
  have he : embedFirstDoublet w = inlL (inrL w) := by ext1 i; rcases i with (i | i) | i <;> simp
  have hn : (2 : Fin 3) ∉ Set.range (![0, 1] : Fin 2 → Fin 3) := by
    rintro ⟨c, hc⟩; fin_cases c <;> simp at hc
  rw [← h1, he, h2, restrict_basisVector_inr_of_notMem_range hn]
  simp

theorem secondDoublet_groupAction_restrict_mulSingle_eq_one (b : Fin 3) (hb : b ≠ 2) (z : ℂ) :
    jointSecondDoubletRep.groupAction (GaugeAmbientAlgebra.restrict id ((1, Pi.mulSingle b z) : GaugeAmbientAlgebra 2 3)) = 1 := by
  ext1 w; ext1 a
  match b, hb with
  | 0, _ => fin_cases a <;> simp [jointSecondDoubletRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.rightMatrixAction_apply, doubletMatrix, complexMulMatrix, GaugeAmbientAlgebra.restrict, Fin.sum_univ_two]
  | 1, _ => fin_cases a <;> simp [jointSecondDoubletRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.rightMatrixAction_apply, doubletMatrix, complexMulMatrix, GaugeAmbientAlgebra.restrict, Fin.sum_univ_two]
  | 2, hb => exact absurd rfl hb

theorem firstDoublet_groupAction_restrict_mulSingle_eq_one (z : ℂ) : firstDoubletRep.groupAction (GaugeAmbientAlgebra.restrict id ((1, Pi.mulSingle 2 z) : GaugeAmbientAlgebra 2 3)) = 1 := by
  ext1 w; ext1 a
  fin_cases a <;> simp [firstDoubletRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.rightMatrixAction_apply, doubletMatrix, complexMulMatrix, GaugeAmbientAlgebra.restrict, Fin.sum_univ_two]

theorem bifundamentalTwoDoubletRep_isUnitChargeBlock_zero [Fact RepsHaveUnitChargeBlocks] : bifundamentalTwoDoubletRep.IsUnitChargeBlock 0 (twoScalarBlockProjections 0) := by
  obtain ⟨-, bU1l, -, -, -, -⟩ := (Fact.out : RepsHaveUnitChargeBlocks)
  rw [twoScalarBlockProjections_zero_eq_comp_projInl]
  exact isDirectSumDecomposition_bifundamentalDoubletFirstRep.isUnitChargeBlock_of_left bU1l rfl (by rw [infinitesimalGaugeAlgebra_restrict_id]; exact secondDoublet_infinitesimalAction_basisVector_eq_zero 0 (by decide)) (secondDoublet_groupAction_restrict_mulSingle_eq_one 0 (by decide))
theorem bifundamentalTwoDoubletRep_isUnitChargeBlock_one [Fact RepsHaveUnitChargeBlocks] : bifundamentalTwoDoubletRep.IsUnitChargeBlock 1 (twoScalarBlockProjections 1) := by
  obtain ⟨-, -, bU1r, -, -, -⟩ := (Fact.out : RepsHaveUnitChargeBlocks)
  rw [twoScalarBlockProjections_one_eq_comp_projInr]
  exact isDirectSumDecomposition_bifundamentalDoubletFirstRep.isUnitChargeBlock_of_left bU1r rfl (by rw [infinitesimalGaugeAlgebra_restrict_id]; exact secondDoublet_infinitesimalAction_basisVector_eq_zero 1 (by decide)) (secondDoublet_groupAction_restrict_mulSingle_eq_one 1 (by decide))
theorem bifundamentalTwoDoubletRep_isUnitChargeBlock_two [Fact RepsHaveUnitChargeBlocks] : bifundamentalTwoDoubletRep.IsUnitChargeBlock 2 (twoScalarBlockProjections 2) := by
  obtain ⟨-, -, -, -, bU2r, -⟩ := (Fact.out : RepsHaveUnitChargeBlocks)
  rw [twoScalarBlockProjections_two_eq_comp_projInr]
  exact isDirectSumDecomposition_bifundamentalDoubletSecondRep.isUnitChargeBlock_of_left bU2r rfl (by rw [infinitesimalGaugeAlgebra_restrict_id]; exact firstDoublet_infinitesimalAction_basisVector_eq_zero) firstDoublet_groupAction_restrict_mulSingle_eq_one

end BifundamentalDoubletRepresentation
end MonopoleEquations
