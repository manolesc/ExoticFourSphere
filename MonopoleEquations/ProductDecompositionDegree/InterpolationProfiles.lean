import MonopoleEquations.ConnectionsAndCurvature.WeightedSolutions
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations

abbrev BifundamentalTwoDoubletSpace : Type := QuaternionInnerProductSpace ((BifundamentalIndex ⊕ Fin 2) ⊕ Fin 2)
abbrev BifundamentalTrifundamentalDoubletSpace : Type := QuaternionInnerProductSpace ((BifundamentalIndex ⊕ Fin 4) ⊕ Fin 2)
def bifundamentalTwoDoubletRep : QuaternionicRepresentation 2 3 BifundamentalTwoDoubletSpace := .ofMatrix fun g =>
  blockDiagonal (blockDiagonal (bifundamentalMatrix (g.1 0) (g.1 1) (g.2 0)) (doubletMatrix (g.1 0) (g.2 1))) (doubletMatrix (g.1 1) (g.2 2))
def jointSecondDoubletRep : QuaternionicRepresentation 2 3 (QuaternionInnerProductSpace (Fin 2)) := .ofMatrix fun g => doubletMatrix (g.1 1) (g.2 2)
def doubletTrifundamentalRep : QuaternionicRepresentation 3 1 (QuaternionInnerProductSpace (Fin 2 ⊕ Fin 4)) :=
  .ofMatrix fun g => blockDiagonal (doubletMatrix (g.1 0) (g.2 0)) (trifundamentalHalfMatrix (g.1 0) (g.1 1) (g.1 2))
def bifundamentalTrifundamentalDoubletRep : QuaternionicRepresentation 3 2 BifundamentalTrifundamentalDoubletSpace := .ofMatrix fun g =>
  blockDiagonal (blockDiagonal (bifundamentalMatrix (g.1 0) (g.1 1) (g.2 0)) (trifundamentalHalfMatrix (g.1 0) (g.1 1) (g.1 2))) (doubletMatrix (g.1 0) (g.2 1))
def jointTrifundamentalDoubletRep : QuaternionicRepresentation 3 2 (QuaternionInnerProductSpace (Fin 2)) := .ofMatrix fun g => doubletMatrix (g.1 0) (g.2 1)

structure InterpolationProfile where
  transitionPoint : ℝ
  saturationPoint : ℝ
  unitLevelPoint : ℝ
  halfLevelPoint : ℝ
  decreasingProfile : ℝ → ℝ
  increasingCutoff : ℝ → ℝ
  decreasingCutoff : ℝ → ℝ
  thresholds_pos_lt : 0 < unitLevelPoint ∧ unitLevelPoint < halfLevelPoint ∧ halfLevelPoint < transitionPoint ∧ transitionPoint < saturationPoint
  contDiff_profiles : ContDiff ℝ ∞ decreasingProfile ∧ ContDiff ℝ ∞ increasingCutoff ∧ ContDiff ℝ ∞ decreasingCutoff
  profile_eq_zero_of_le : ∀ x, transitionPoint ≤ x → decreasingProfile x = 0
  deriv_profile_neg_of_lt : ∀ x, x < transitionPoint → deriv decreasingProfile x < 0
  profile_values_at_thresholds : decreasingProfile unitLevelPoint = 1 ∧ decreasingProfile halfLevelPoint = 1 / 2
  increasingCutoff_mem_unitInterval : ∀ x, 0 ≤ increasingCutoff x ∧ increasingCutoff x ≤ 1 ∧ (0 < increasingCutoff x ↔ transitionPoint < x) ∧ (saturationPoint ≤ x → increasingCutoff x = 1)
  decreasingCutoff_mem_unitInterval : ∀ x, 0 ≤ decreasingCutoff x ∧ decreasingCutoff x ≤ 1 ∧ (x ≤ halfLevelPoint → decreasingCutoff x = 1) ∧ (transitionPoint ≤ x → decreasingCutoff x = 0)
def ProfileFunctionsExist : Prop := ∀ c > 0, ∃ f : InterpolationProfile, f.saturationPoint = c

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
def InterpolationProfile.toBlockWeightedExtension (f : InterpolationProfile) (π : Fin 3 → V →L[ℝ] V) (Ω : Set (ℝ × (Fin 3 → ℝ))) : BlockWeightedExtension V where
  numBlocks := 3
  blockProjection := π
  blockWeight n := ![1, f.increasingCutoff (n 1) * f.decreasingCutoff (n 2), f.increasingCutoff (n 2) * f.decreasingCutoff (n 1)]
  numConstraints := 1
  constraint n := ![f.decreasingProfile (n 1) + f.decreasingProfile (n 2) - 1]
  domain := Ω
end

section
variable {r s s₁ s₂ : ℕ} {V V₁ V₂ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
structure IsSplitWithCircleFactor (P : QuaternionicRepresentation r s V) (P₁ : QuaternionicRepresentation r s₁ V₁) (σ : Fin s₁ → Fin s) (ι : V₁ →L[ℝ] V) (ρ : V →L[ℝ] V₁)
    (Q : QuaternionicRepresentation r s W) (ι' : W →L[ℝ] V) (ρ' : V →L[ℝ] W) (b₀ : Fin s) : Prop where
  isQuaternionicUnitary : P.IsQuaternionicUnitary ∧ P₁.IsQuaternionicUnitary ∧ Q.IsQuaternionicUnitary
  isSubrepresentation_base : IsSubrepresentation P₁ P σ ι ρ
  isSubrepresentation_complement : IsSubrepresentation Q P id ι' ρ'
  incl_proj_add_incl_proj_eq : ∀ v, ι (ρ v) + ι' (ρ' v) = v
  proj_incl_complement_eq_zero : ∀ w, ρ (ι' w) = 0
  circleIndex_isCompl_range : b₀ ∉ range σ ∧ ∀ b, b = b₀ ∨ b ∈ range σ
  infinitesimalAction_circle_sq_eq_neg_one : Q.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b₀)) * Q.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b₀)) = -1
  groupAction_commute_circleGenerator : ∀ g, Q.groupAction g * Q.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b₀)) = Q.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b₀)) * Q.groupAction g
  groupAction_eq_scalar_of_adjointAction_eq_one : ∀ g ∈ unitary (GaugeAmbientAlgebra r s), InfinitesimalGaugeAlgebra.adjointAction g = 1 → ∃ a b : ℝ, Q.groupAction g = a • 1 + b • Q.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b₀))
  exists_groupAction_eq_restrict : ∃ l : GaugeAmbientAlgebra r s₁ →L[ℝ] W →L[ℝ] W, ∀ g : GaugeAmbientAlgebra r s, g.2 b₀ = 1 → Q.groupAction g = l (GaugeAmbientAlgebra.restrict σ g)
structure IsJointRepresentation (P : QuaternionicRepresentation r s V) (π : Fin 3 → V →L[ℝ] V) (P₁ : QuaternionicRepresentation r s₁ V₁) (σ₁ : Fin s₁ → Fin s)
    (ι₁ : V₁ →L[ℝ] V) (ρ₁ : V →L[ℝ] V₁) (P₂ : QuaternionicRepresentation r s₂ V₂) (σ₂ : Fin s₂ → Fin s) (ι₂ : V₂ →L[ℝ] V)
    (ρ₂ : V →L[ℝ] V₂) : Prop where
  isQuaternionicUnitary : P.IsQuaternionicUnitary ∧ P₁.IsQuaternionicUnitary ∧ P₂.IsQuaternionicUnitary
  irreducibleDecomposition : P.IrreducibleDecomposition 3 π
  finite_kernel_groupAction : {g ∈ unitary (GaugeAmbientAlgebra r s) | P.groupAction g = 1}.Finite
  isSubrepresentation_first : IsSubrepresentation P₁ P σ₁ ι₁ ρ₁
  isSubrepresentation_second : IsSubrepresentation P₂ P σ₂ ι₂ ρ₂
  first_incl_comp_proj_eq_block_sum : ι₁ ∘L ρ₁ = π 0 + π 1
  second_incl_comp_proj_eq_block_sum : ι₂ ∘L ρ₂ = π 0 + π 2
  isProper : P₁.IsProper ∧ P₂.IsProper
end

def twoScalarBlockProjections : Fin 3 → BifundamentalTwoDoubletSpace →L[ℝ] BifundamentalTwoDoubletSpace :=
  ![QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal (blockDiagonal (fun i j => if i = j then 1 else 0) 0) 0),
    QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal (blockDiagonal 0 fun i j => if i = j then 1 else 0) 0), QuaternionInnerProductSpace.projInr]
def connectionBlockProjections : Fin 3 → BifundamentalTrifundamentalDoubletSpace →L[ℝ] BifundamentalTrifundamentalDoubletSpace :=
  ![QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal (blockDiagonal 0 fun i j => if i = j then 1 else 0) 0),
    QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal (blockDiagonal (fun i j => if i = j then 1 else 0) 0) 0), QuaternionInnerProductSpace.projInr]

end MonopoleEquations
