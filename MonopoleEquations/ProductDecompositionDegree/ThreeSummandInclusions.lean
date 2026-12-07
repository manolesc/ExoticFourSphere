import MonopoleEquations.ProductDecompositionDegree.ThreeSummandQuaternionicUnitary
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace ThreeSummandRepresentation

def partialReindex {α β : Type} [Fintype α] [Fintype β] (f : β → Option α) : QuaternionInnerProductSpace α →L[ℝ] QuaternionInnerProductSpace β :=
  LinearMap.toContinuousLinearMap
  { toFun := fun v => WithLp.toLp 2 fun j => (f j).elim 0 (fun i => v i)
    map_add' := fun x y => by ext1 j; cases h : f j <;> simp [h]
    map_smul' := fun c x => by ext1 j; cases h : f j <;> simp [h] }

@[simp] theorem partialReindex_apply {α β : Type} [Fintype α] [Fintype β] (f : β → Option α) (v : QuaternionInnerProductSpace α) (j : β) :
    partialReindex f v j = (f j).elim 0 (fun i => v i) := rfl

def firstSummandInclusionIndex : (BifundamentalIndex ⊕ Fin 4) ⊕ Fin 2 → Option (BifundamentalIndex ⊕ Fin 4)
  | .inl i => some i
  | .inr _ => none
def firstSummandProjectionIndex : BifundamentalIndex ⊕ Fin 4 → Option ((BifundamentalIndex ⊕ Fin 4) ⊕ Fin 2) := fun i => some (.inl i)
def secondSummandInclusionIndex : (BifundamentalIndex ⊕ Fin 4) ⊕ Fin 2 → Option (Fin 2 ⊕ Fin 4)
  | .inl (.inl _) => none
  | .inl (.inr m) => some (.inr m)
  | .inr a => some (.inl a)
def secondSummandProjectionIndex : Fin 2 ⊕ Fin 4 → Option ((BifundamentalIndex ⊕ Fin 4) ⊕ Fin 2)
  | .inl a => some (.inr a)
  | .inr m => some (.inl (.inr m))
def doubletInclusionIndex : (BifundamentalIndex ⊕ Fin 4) ⊕ Fin 2 → Option (Fin 2)
  | .inl _ => none
  | .inr a => some a
def doubletProjectionIndex : Fin 2 → Option ((BifundamentalIndex ⊕ Fin 4) ⊕ Fin 2) := fun a => some (.inr a)

abbrev firstSummandInclusion : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 4) →L[ℝ] BifundamentalTrifundamentalDoubletSpace := partialReindex firstSummandInclusionIndex
abbrev firstSummandProjection : BifundamentalTrifundamentalDoubletSpace →L[ℝ] QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 4) := partialReindex firstSummandProjectionIndex
abbrev inclDoubletVector : QuaternionInnerProductSpace (Fin 2 ⊕ Fin 4) →L[ℝ] BifundamentalTrifundamentalDoubletSpace := partialReindex secondSummandInclusionIndex
abbrev projDoubletVector : BifundamentalTrifundamentalDoubletSpace →L[ℝ] QuaternionInnerProductSpace (Fin 2 ⊕ Fin 4) := partialReindex secondSummandProjectionIndex
abbrev inclDoublet : QuaternionInnerProductSpace (Fin 2) →L[ℝ] BifundamentalTrifundamentalDoubletSpace := partialReindex doubletInclusionIndex
abbrev projDoublet : BifundamentalTrifundamentalDoubletSpace →L[ℝ] QuaternionInnerProductSpace (Fin 2) := partialReindex doubletProjectionIndex

theorem isSubrepresentation_bifundamentalTrifundamentalRep : IsSubrepresentation bifundamentalTrifundamentalRep bifundamentalTrifundamentalDoubletRep ![0] firstSummandInclusion firstSummandProjection where
  injective_factorIndex := fun a b _ => Subsingleton.elim a b
  inner_incl_eq_inner_proj v w := by
    simp [QuaternionInnerProductSpace.inner_eq_sum, Fintype.sum_sum_type, firstSummandInclusionIndex, firstSummandProjectionIndex]
  proj_incl v := by
    ext1 i; rcases i with i | i <;> simp [firstSummandInclusionIndex, firstSummandProjectionIndex]
  quaternionMul_incl a v := by
    ext1 i; rcases i with (i | i) | i <;> simp [firstSummandInclusionIndex, firstSummandProjectionIndex, bifundamentalTrifundamentalDoubletRep, bifundamentalTrifundamentalRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply]
  groupAction_incl g v := by
    ext1 i; rcases i with (i | i) | i <;>
      simp [firstSummandInclusionIndex, firstSummandProjectionIndex, bifundamentalTrifundamentalDoubletRep, bifundamentalTrifundamentalRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.rightMatrixAction_apply, Fintype.sum_sum_type, blockDiagonal, GaugeAmbientAlgebra.restrict]

theorem isSubrepresentation_doubletTrifundamental : IsSubrepresentation doubletTrifundamentalRep bifundamentalTrifundamentalDoubletRep ![1] inclDoubletVector projDoubletVector where
  injective_factorIndex := fun a b _ => Subsingleton.elim a b
  inner_incl_eq_inner_proj v w := by
    simp [QuaternionInnerProductSpace.inner_eq_sum, Fintype.sum_sum_type, secondSummandInclusionIndex, secondSummandProjectionIndex]; ring
  proj_incl v := by
    ext1 i; rcases i with i | i <;> simp [secondSummandInclusionIndex, secondSummandProjectionIndex]
  quaternionMul_incl a v := by
    ext1 i; rcases i with (i | i) | i <;> simp [secondSummandInclusionIndex, secondSummandProjectionIndex, bifundamentalTrifundamentalDoubletRep, doubletTrifundamentalRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply]
  groupAction_incl g v := by
    ext1 i; rcases i with (i | i) | i <;>
      simp [secondSummandInclusionIndex, secondSummandProjectionIndex, bifundamentalTrifundamentalDoubletRep, doubletTrifundamentalRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.rightMatrixAction_apply, Fintype.sum_sum_type, blockDiagonal, GaugeAmbientAlgebra.restrict]

theorem isSubrepresentation_jointTrifundamentalDoublet : IsSubrepresentation jointTrifundamentalDoubletRep bifundamentalTrifundamentalDoubletRep id inclDoublet projDoublet where
  injective_factorIndex := Function.injective_id
  inner_incl_eq_inner_proj v w := by
    simp [QuaternionInnerProductSpace.inner_eq_sum, Fintype.sum_sum_type, doubletInclusionIndex, doubletProjectionIndex]
  proj_incl v := by
    ext1 i; simp [doubletInclusionIndex, doubletProjectionIndex]
  quaternionMul_incl a v := by
    ext1 i; rcases i with (i | i) | i <;> simp [doubletInclusionIndex, doubletProjectionIndex, bifundamentalTrifundamentalDoubletRep, jointTrifundamentalDoubletRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.leftMul_apply]
  groupAction_incl g v := by
    ext1 i; rcases i with (i | i) | i <;>
      simp [doubletInclusionIndex, doubletProjectionIndex, bifundamentalTrifundamentalDoubletRep, jointTrifundamentalDoubletRep, QuaternionicRepresentation.ofMatrix, QuaternionInnerProductSpace.rightMatrixAction_apply, Fintype.sum_sum_type, blockDiagonal, GaugeAmbientAlgebra.restrict]

section
variable (v : BifundamentalTrifundamentalDoubletSpace) (i : BifundamentalIndex) (m : Fin 4) (a : Fin 2)
@[simp] theorem connectionBlockProjections_zero_apply_inl_inl : connectionBlockProjections 0 v (.inl (.inl i)) = 0 := by simp [connectionBlockProjections, QuaternionInnerProductSpace.rightMatrixAction_apply, Fintype.sum_sum_type, blockDiagonal]
@[simp] theorem connectionBlockProjections_zero_apply_inl_inr : connectionBlockProjections 0 v (.inl (.inr m)) = v (.inl (.inr m)) := by
  simp [connectionBlockProjections, QuaternionInnerProductSpace.rightMatrixAction_apply, Fintype.sum_sum_type, blockDiagonal]
@[simp] theorem connectionBlockProjections_zero_apply_inr : connectionBlockProjections 0 v (.inr a) = 0 := by simp [connectionBlockProjections, QuaternionInnerProductSpace.rightMatrixAction_apply, Fintype.sum_sum_type, blockDiagonal]
@[simp] theorem connectionBlockProjections_one_apply_inl_inl : connectionBlockProjections 1 v (.inl (.inl i)) = v (.inl (.inl i)) := by
  simp [connectionBlockProjections, QuaternionInnerProductSpace.rightMatrixAction_apply, Fintype.sum_sum_type, blockDiagonal]
@[simp] theorem connectionBlockProjections_one_apply_inl_inr : connectionBlockProjections 1 v (.inl (.inr m)) = 0 := by simp [connectionBlockProjections, QuaternionInnerProductSpace.rightMatrixAction_apply, Fintype.sum_sum_type, blockDiagonal]
@[simp] theorem connectionBlockProjections_one_apply_inr : connectionBlockProjections 1 v (.inr a) = 0 := by simp [connectionBlockProjections, QuaternionInnerProductSpace.rightMatrixAction_apply, Fintype.sum_sum_type, blockDiagonal]
@[simp] theorem connectionBlockProjections_two_apply_inl_inl : connectionBlockProjections 2 v (.inl (.inl i)) = 0 := by simp [connectionBlockProjections, UnitChargeBlockCriterion.projInr_apply_inl]
@[simp] theorem connectionBlockProjections_two_apply_inl_inr : connectionBlockProjections 2 v (.inl (.inr m)) = 0 := by simp [connectionBlockProjections, UnitChargeBlockCriterion.projInr_apply_inl]
@[simp] theorem connectionBlockProjections_two_apply_inr : connectionBlockProjections 2 v (.inr a) = v (.inr a) := by simp [connectionBlockProjections, UnitChargeBlockCriterion.projInr_inr]
end

theorem firstSummandInclusion_comp_projection : firstSummandInclusion ∘L firstSummandProjection = connectionBlockProjections 0 + connectionBlockProjections 1 := by
  ext1 v; ext1 i; rcases i with (i | i) | i <;> simp [firstSummandInclusionIndex, firstSummandProjectionIndex]
theorem inclDoubletVector_comp_projDoubletVector : inclDoubletVector ∘L projDoubletVector = connectionBlockProjections 0 + connectionBlockProjections 2 := by
  ext1 v; ext1 i; rcases i with (i | i) | i <;> simp [secondSummandInclusionIndex, secondSummandProjectionIndex]
theorem inclDoublet_comp_projDoublet : inclDoublet ∘L projDoublet = connectionBlockProjections 2 := by
  ext1 v; ext1 i; rcases i with (i | i) | i <;> simp [doubletInclusionIndex, doubletProjectionIndex]
theorem firstSummandInclusion_add_inclDoublet (v : BifundamentalTrifundamentalDoubletSpace) : firstSummandInclusion (firstSummandProjection v) + inclDoublet (projDoublet v) = v := by
  ext1 i; rcases i with (i | i) | i <;> simp [firstSummandInclusionIndex, firstSummandProjectionIndex, doubletInclusionIndex, doubletProjectionIndex]
theorem firstSummandProjection_inclDoublet (w : QuaternionInnerProductSpace (Fin 2)) : firstSummandProjection (inclDoublet w) = 0 := by
  ext1 i; rcases i with i | i <;> simp [firstSummandInclusionIndex, firstSummandProjectionIndex, doubletInclusionIndex, doubletProjectionIndex]
theorem firstSummandProjection_comp_blockOne_comp_inclusion : firstSummandProjection ∘L connectionBlockProjections 1 ∘L firstSummandInclusion = QuaternionInnerProductSpace.projInl := by
  ext1 v; ext1 i; rcases i with i | i <;> simp [firstSummandInclusionIndex, firstSummandProjectionIndex, UnitChargeBlockCriterion.projInl_apply_inl, UnitChargeBlockCriterion.projInl_apply_inr]
theorem projInl_firstSummandProjection_and_projInr (v : BifundamentalTrifundamentalDoubletSpace) : QuaternionInnerProductSpace.projInl (firstSummandProjection v) = firstSummandProjection (connectionBlockProjections 1 v) ∧ QuaternionInnerProductSpace.projInr (firstSummandProjection v) = firstSummandProjection (connectionBlockProjections 0 v) := by
  constructor <;> ext1 i <;> rcases i with i | i <;>
    simp [firstSummandInclusionIndex, firstSummandProjectionIndex, UnitChargeBlockCriterion.projInl_apply_inl, UnitChargeBlockCriterion.projInl_apply_inr, UnitChargeBlockCriterion.projInr_apply_inl, UnitChargeBlockCriterion.projInr_inr]
theorem sum_connectionBlockProjections : ∑ β, connectionBlockProjections β = 1 := by
  ext1 v; ext1 i; rcases i with (i | i) | i <;> simp [Fin.sum_univ_three]

end ThreeSummandRepresentation
end MonopoleEquations
