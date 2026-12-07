import MonopoleEquations.ProductDecompositionDegree.BifundamentalDoubletRestriction
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace BifundamentalDoubletRepresentation

section
variable {r s s₁ s₂ : ℕ} {V V₁ V₂ : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]

structure IsDirectSumDecomposition (P : QuaternionicRepresentation r s V) (P₁ : QuaternionicRepresentation r s₁ V₁) (σ₁ : Fin s₁ → Fin s) (ι₁ : V₁ →L[ℝ] V)
    (ρ₁ : V →L[ℝ] V₁) (P₂ : QuaternionicRepresentation r s₂ V₂) (σ₂ : Fin s₂ → Fin s) (ι₂ : V₂ →L[ℝ] V)
    (ρ₂ : V →L[ℝ] V₂) : Prop where
  isQuaternionicUnitary_all : P.IsQuaternionicUnitary ∧ P₁.IsQuaternionicUnitary ∧ P₂.IsQuaternionicUnitary
  isSubrepresentation_left : IsSubrepresentation P₁ P σ₁ ι₁ ρ₁
  isSubrepresentation_right : IsSubrepresentation P₂ P σ₂ ι₂ ρ₂
  inclusion_proj_add_eq : ∀ v, ι₁ (ρ₁ v) + ι₂ (ρ₂ v) = v
  proj_left_inclusion_right_eq_zero : ∀ w, ρ₁ (ι₂ w) = 0
  proj_right_inclusion_left_eq_zero : ∀ w, ρ₂ (ι₁ w) = 0

def blockDiagonalOperator (ι₁ : V₁ →L[ℝ] V) (ρ₁ : V →L[ℝ] V₁) (ι₂ : V₂ →L[ℝ] V) (ρ₂ : V →L[ℝ] V₂) (A : V₁ →L[ℝ] V₁)
    (B : V₂ →L[ℝ] V₂) : V →L[ℝ] V := ι₁ ∘L A ∘L ρ₁ + ι₂ ∘L B ∘L ρ₂

namespace IsDirectSumDecomposition
variable {P : QuaternionicRepresentation r s V} {P₁ : QuaternionicRepresentation r s₁ V₁} {σ₁ : Fin s₁ → Fin s} {ι₁ : V₁ →L[ℝ] V}
  {ρ₁ : V →L[ℝ] V₁} {P₂ : QuaternionicRepresentation r s₂ V₂} {σ₂ : Fin s₂ → Fin s} {ι₂ : V₂ →L[ℝ] V} {ρ₂ : V →L[ℝ] V₂}
  (d : IsDirectSumDecomposition P P₁ σ₁ ι₁ ρ₁ P₂ σ₂ ι₂ ρ₂)
include d

theorem swap : IsDirectSumDecomposition P P₂ σ₂ ι₂ ρ₂ P₁ σ₁ ι₁ ρ₁ :=
  ⟨⟨d.isQuaternionicUnitary_all.1, d.isQuaternionicUnitary_all.2.2, d.isQuaternionicUnitary_all.2.1⟩, d.isSubrepresentation_right, d.isSubrepresentation_left, fun v => by rw [add_comm]; exact d.inclusion_proj_add_eq v,
    d.proj_right_inclusion_left_eq_zero, d.proj_left_inclusion_right_eq_zero⟩

theorem blockDiagonal_mul (A A' : V₁ →L[ℝ] V₁) (B B' : V₂ →L[ℝ] V₂) :
    blockDiagonalOperator ι₁ ρ₁ ι₂ ρ₂ A B * blockDiagonalOperator ι₁ ρ₁ ι₂ ρ₂ A' B' = blockDiagonalOperator ι₁ ρ₁ ι₂ ρ₂ (A * A') (B * B') := by
  ext1 v
  simp [blockDiagonalOperator, d.isSubrepresentation_left.proj_incl, d.isSubrepresentation_right.proj_incl, d.proj_left_inclusion_right_eq_zero, d.proj_right_inclusion_left_eq_zero]

theorem groupAction_eq_blockDiagonal (g : GaugeAmbientAlgebra r s) :
    P.groupAction g = blockDiagonalOperator ι₁ ρ₁ ι₂ ρ₂ (P₁.groupAction (GaugeAmbientAlgebra.restrict σ₁ g)) (P₂.groupAction (GaugeAmbientAlgebra.restrict σ₂ g)) := by
  ext1 v
  conv_lhs => rw [← d.inclusion_proj_add_eq v]
  simp [blockDiagonalOperator, d.isSubrepresentation_left.groupAction_incl, d.isSubrepresentation_right.groupAction_incl]

theorem quaternionMul_eq_blockDiagonal (a : ℍ) : P.quaternionMul a = blockDiagonalOperator ι₁ ρ₁ ι₂ ρ₂ (P₁.quaternionMul a) (P₂.quaternionMul a) := by
  ext1 v
  conv_lhs => rw [← d.inclusion_proj_add_eq v]
  simp [blockDiagonalOperator, d.isSubrepresentation_left.quaternionMul_incl, d.isSubrepresentation_right.quaternionMul_incl]

theorem infinitesimalAction_eq_blockDiagonal (ξ : InfinitesimalGaugeAlgebra r s) :
    P.infinitesimalAction ξ = blockDiagonalOperator ι₁ ρ₁ ι₂ ρ₂ (P₁.infinitesimalAction (InfinitesimalGaugeAlgebra.restrict σ₁ ξ)) (P₂.infinitesimalAction (InfinitesimalGaugeAlgebra.restrict σ₂ ξ)) := by
  ext1 v
  conv_lhs => rw [← d.inclusion_proj_add_eq v]
  simp [blockDiagonalOperator, infinitesimalAction_map_of_intertwines d.isQuaternionicUnitary_all.1 d.isQuaternionicUnitary_all.2.1 d.isSubrepresentation_left.groupAction_incl, infinitesimalAction_map_of_intertwines d.isQuaternionicUnitary_all.1 d.isQuaternionicUnitary_all.2.2 d.isSubrepresentation_right.groupAction_incl]

theorem left_injective : Function.Injective ι₁ := fun x y h => by
  rw [← d.isSubrepresentation_left.proj_incl x, ← d.isSubrepresentation_left.proj_incl y, h]

theorem groupAction_restrict_left_eq_one {g : GaugeAmbientAlgebra r s} (h : P.groupAction g = 1) : P₁.groupAction (GaugeAmbientAlgebra.restrict σ₁ g) = 1 := by
  ext1 v
  apply d.left_injective
  rw [← d.isSubrepresentation_left.groupAction_incl, h]; rfl

theorem isUnitChargeBlock_of_left {b : Fin s} {b₁ : Fin s₁} {π₁ : V₁ →L[ℝ] V₁} (h : P₁.IsUnitChargeBlock b₁ π₁) (hb : σ₁ b₁ = b)
    (h0 : P₂.infinitesimalAction (InfinitesimalGaugeAlgebra.restrict σ₂ (InfinitesimalGaugeAlgebra.basisVector (.inr b))) = 0)
    (h1 : ∀ z : ℂ, P₂.groupAction (GaugeAmbientAlgebra.restrict σ₂ ((1, Pi.mulSingle b z) : GaugeAmbientAlgebra r s)) = 1) :
    P.IsUnitChargeBlock b (ι₁ ∘L π₁ ∘L ρ₁) := by
  have hπ : ι₁ ∘L π₁ ∘L ρ₁ = blockDiagonalOperator ι₁ ρ₁ ι₂ ρ₂ π₁ 0 := by ext1 v; simp [blockDiagonalOperator]
  have hJ : P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b)) = blockDiagonalOperator ι₁ ρ₁ ι₂ ρ₂ (P₁.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b₁))) 0 := by
    rw [d.infinitesimalAction_eq_blockDiagonal, restrict_basisVector_inr d.isSubrepresentation_left.injective_factorIndex hb, h0]
  have hpv : ∀ v, blockDiagonalOperator ι₁ ρ₁ ι₂ ρ₂ π₁ 0 v = ι₁ (π₁ (ρ₁ v)) := fun v => by simp [blockDiagonalOperator]
  have adj' : ∀ x y, ⟪x, ι₁ y⟫ = ⟪ρ₁ x, y⟫ := fun x y => by
    rw [real_inner_comm, d.isSubrepresentation_left.inner_incl_eq_inner_proj, real_inner_comm]
  rw [hπ]
  have idem : blockDiagonalOperator ι₁ ρ₁ ι₂ ρ₂ π₁ 0 * blockDiagonalOperator ι₁ ρ₁ ι₂ ρ₂ π₁ 0 = blockDiagonalOperator ι₁ ρ₁ ι₂ ρ₂ π₁ 0 := by
    rw [d.blockDiagonal_mul, h.proj_mul_proj, mul_zero]
  have symm : ∀ v w, ⟪blockDiagonalOperator ι₁ ρ₁ ι₂ ρ₂ π₁ 0 v, w⟫ = ⟪v, blockDiagonalOperator ι₁ ρ₁ ι₂ ρ₂ π₁ 0 w⟫ := fun v w => by
    rw [hpv, hpv, d.isSubrepresentation_left.inner_incl_eq_inner_proj, adj', h.isSymmetric]
  have hq : ∀ a, blockDiagonalOperator ι₁ ρ₁ ι₂ ρ₂ π₁ 0 * P.quaternionMul a = P.quaternionMul a * blockDiagonalOperator ι₁ ρ₁ ι₂ ρ₂ π₁ 0 := fun a => by
    rw [d.quaternionMul_eq_blockDiagonal, d.blockDiagonal_mul, d.blockDiagonal_mul, h.commute_quaternionMul]; simp
  have hr : ∀ ξ, blockDiagonalOperator ι₁ ρ₁ ι₂ ρ₂ π₁ 0 * P.infinitesimalAction ξ = P.infinitesimalAction ξ * blockDiagonalOperator ι₁ ρ₁ ι₂ ρ₂ π₁ 0 := fun ξ => by
    rw [d.infinitesimalAction_eq_blockDiagonal, d.blockDiagonal_mul, d.blockDiagonal_mul, h.commute_infinitesimalAction]; simp
  exact
  { proj_mul_proj := idem
    isSymmetric := symm
    commute_quaternionMul := hq
    commute_groupAction := fun g => by rw [d.groupAction_eq_blockDiagonal, d.blockDiagonal_mul, d.blockDiagonal_mul, h.commute_groupAction]; simp
    commute_infinitesimalAction := hr
    basisVector_mul_self_eq_neg_proj := by
      rw [hJ, d.blockDiagonal_mul, h.basisVector_mul_self_eq_neg_proj, mul_zero]; ext1 v; simp [blockDiagonalOperator]
    basisVector_mul_proj := by rw [hJ, d.blockDiagonal_mul, h.basisVector_mul_proj, mul_zero]
    basisVector_commute_groupAction := fun g => by rw [hJ, d.groupAction_eq_blockDiagonal, d.blockDiagonal_mul, d.blockDiagonal_mul, h.basisVector_commute_groupAction]; simp
    basisVector_commute_infinitesimalAction := fun ξ => by rw [hJ, d.infinitesimalAction_eq_blockDiagonal ξ, d.blockDiagonal_mul, d.blockDiagonal_mul, h.basisVector_commute_infinitesimalAction]; simp
    groupAction_mulSingle_eq := fun z => by
      rw [d.groupAction_eq_blockDiagonal, restrict_mulSingle d.isSubrepresentation_left.injective_factorIndex hb, h.groupAction_mulSingle_eq, h1, hJ]
      ext1 v
      have hv := d.inclusion_proj_add_eq v
      simp only [blockDiagonalOperator, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply,
        ContinuousLinearMap.zero_apply, map_zero, add_zero, map_add, map_sub, map_smul] at hv ⊢
      rw [← hv]
      simp only [map_add, d.isSubrepresentation_left.proj_incl, d.isSubrepresentation_right.proj_incl, d.proj_left_inclusion_right_eq_zero, d.proj_right_inclusion_left_eq_zero, add_zero, zero_add, map_zero]
      abel
    moment_eq_block_add_compl := polarizedMomentMap_eq_add_of_orthogonalProjection idem symm hq hr }

end IsDirectSumDecomposition
end
end BifundamentalDoubletRepresentation
end MonopoleEquations
