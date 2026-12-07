import MonopoleEquations.GaugeRepresentations.NormalFormsAndComplexMoments
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ}

def LeftRightMulMatrixEqOneIff : Prop := ∀ p p' : ℍ, ‖p‖ = 1 → ‖p'‖ = 1 →
  ((∀ m n, leftRightMulMatrix p p' m n = if m = n then 1 else 0) ↔ ∃ ε : ℝ, IsSign ε ∧ p = ε ∧ p' = ε)
def SignTwistedActionKernels : Prop := ∀ ε : ℝ, IsSign ε →
  (∀ g ∈ unitary (GaugeAmbientAlgebra 2 1), bifundamentalRep.quaternionMul ε * bifundamentalRep.groupAction g = 1 ↔
    ∃ e₁ e₂ : ℝ, IsSign e₁ ∧ IsSign e₂ ∧ g = centralElement ![e₁, e₂] ![(ε * e₁ : ℝ)]) ∧
  (∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), bifundamentalDoubletFirstRep.quaternionMul ε * bifundamentalDoubletFirstRep.groupAction g = 1 ↔
    ∃ e₁ e₂ : ℝ, IsSign e₁ ∧ IsSign e₂ ∧ g = centralElement ![e₁, e₂] ![(ε * e₁ : ℝ), (ε * e₁ : ℝ)]) ∧
  (∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), bifundamentalDoubletSecondRep.quaternionMul ε * bifundamentalDoubletSecondRep.groupAction g = 1 ↔
    ∃ e₁ e₂ : ℝ, IsSign e₁ ∧ IsSign e₂ ∧ g = centralElement ![e₁, e₂] ![(ε * e₁ : ℝ), (ε * e₂ : ℝ)]) ∧
  (∀ g ∈ unitary (GaugeAmbientAlgebra 3 1), bifundamentalTrifundamentalRep.quaternionMul ε * bifundamentalTrifundamentalRep.groupAction g = 1 ↔
    ∃ e₁ e₂ : ℝ, IsSign e₁ ∧ IsSign e₂ ∧ g = centralElement ![e₁, e₂, ε * e₁ * e₂] ![(ε * e₁ : ℝ)])
def UnitaryCentreAndAdjointKernel : Prop := ∀ (r s : ℕ) (g : GaugeAmbientAlgebra r s), g ∈ unitary (GaugeAmbientAlgebra r s) →
  ((∀ h, g * h = h * g) ↔ ∃ e z, (∀ a, IsSign (e a)) ∧ (∀ b, ‖z b‖ = 1) ∧ g = centralElement e z) ∧
  (InfinitesimalGaugeAlgebra.adjointAction g = 1 ↔ ∀ h, g * h = h * g)
def QuaternionCentralizerIsReal : Prop := ∀ g : ℍ, ∀ x y : Fin 3 → ℝ, crossProduct x y ≠ 0 →
  g * imaginaryQuaternion x = imaginaryQuaternion x * g → g * imaginaryQuaternion y = imaginaryQuaternion y * g → ∃ c : ℝ, g = c

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
def QuaternionInnerProductSpace.projInl : QuaternionInnerProductSpace (ι ⊕ κ) →L[ℝ] QuaternionInnerProductSpace (ι ⊕ κ) := QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal (fun i j => if i = j then 1 else 0) 0)
def QuaternionInnerProductSpace.projInr : QuaternionInnerProductSpace (ι ⊕ κ) →L[ℝ] QuaternionInnerProductSpace (ι ⊕ κ) := QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal 0 fun i j => if i = j then 1 else 0)
def QuaternionInnerProductSpace.inl (v : QuaternionInnerProductSpace ι) : QuaternionInnerProductSpace (ι ⊕ κ) := WithLp.toLp 2 (Sum.elim (fun i => v i) 0)
def QuaternionInnerProductSpace.inr (v : QuaternionInnerProductSpace κ) : QuaternionInnerProductSpace (ι ⊕ κ) := WithLp.toLp 2 (Sum.elim 0 fun i => v i)
end

structure QuaternionicRepresentation.IsUnitChargeBlock {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)
    (b : Fin s) (π : V →L[ℝ] V) : Prop where
  proj_mul_proj : π * π = π
  isSymmetric : ∀ v w, ⟪π v, w⟫ = ⟪v, π w⟫
  commute_quaternionMul : ∀ a, π * P.quaternionMul a = P.quaternionMul a * π
  commute_groupAction : ∀ g, π * P.groupAction g = P.groupAction g * π
  commute_infinitesimalAction : ∀ ξ, π * P.infinitesimalAction ξ = P.infinitesimalAction ξ * π
  basisVector_mul_self_eq_neg_proj : P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b)) * P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b)) = -π
  basisVector_mul_proj : P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b)) * π = P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b))
  basisVector_commute_groupAction : ∀ g, P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b)) * P.groupAction g = P.groupAction g * P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b))
  basisVector_commute_infinitesimalAction : ∀ ξ, P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b)) * P.infinitesimalAction ξ = P.infinitesimalAction ξ * P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b))
  groupAction_mulSingle_eq : ∀ z : ℂ, P.groupAction (1, Pi.mulSingle b z) = (1 - π) + z.re • π + z.im • P.infinitesimalAction (InfinitesimalGaugeAlgebra.basisVector (.inr b))
  moment_eq_block_add_compl : ∀ a v w, P.polarizedMomentMap a v w = P.polarizedMomentMap a (π v) (π w) + P.polarizedMomentMap a (v - π v) (w - π w)
def RepsHaveUnitChargeBlocks : Prop := bifundamentalRep.IsUnitChargeBlock 0 1 ∧ bifundamentalDoubletFirstRep.IsUnitChargeBlock 0 QuaternionInnerProductSpace.projInl ∧ bifundamentalDoubletFirstRep.IsUnitChargeBlock 1 QuaternionInnerProductSpace.projInr ∧
  bifundamentalDoubletSecondRep.IsUnitChargeBlock 0 QuaternionInnerProductSpace.projInl ∧ bifundamentalDoubletSecondRep.IsUnitChargeBlock 1 QuaternionInnerProductSpace.projInr ∧ bifundamentalTrifundamentalRep.IsUnitChargeBlock 0 QuaternionInnerProductSpace.projInl ∧
  (QuaternionInnerProductSpace.projInl + QuaternionInnerProductSpace.projInr : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2) →L[ℝ] _) = 1 ∧ (QuaternionInnerProductSpace.projInl + QuaternionInnerProductSpace.projInr : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 4) →L[ℝ] _) = 1
def trifundamentalRep : QuaternionicRepresentation 3 0 (QuaternionInnerProductSpace (Fin 4)) := .ofMatrix fun g => trifundamentalHalfMatrix (g.1 0) (g.1 1) (g.1 2)
def TrifundamentalRepValidAndMomentNormSq : Prop := trifundamentalRep.IsQuaternionicUnitary ∧ ∀ v, trifundamentalRep.weightedMomentMapNormSq 1 v = 3 * ‖v‖ ^ 4
def RepsRestrictToSubreps : Prop :=
  (∀ g v, bifundamentalDoubletFirstRep.groupAction g (QuaternionInnerProductSpace.inl v) = QuaternionInnerProductSpace.inl (bifundamentalRep.groupAction (g.1, ![g.2 0]) v) ∧
    bifundamentalDoubletSecondRep.groupAction g (QuaternionInnerProductSpace.inl v) = QuaternionInnerProductSpace.inl (bifundamentalRep.groupAction (g.1, ![g.2 0]) v)) ∧
  (∀ v k, (∀ p, bifundamentalDoubletFirstRep.momentMap (QuaternionInnerProductSpace.inl v) k (.inl p) = bifundamentalRep.momentMap v k (.inl p) ∧
      bifundamentalDoubletSecondRep.momentMap (QuaternionInnerProductSpace.inl v) k (.inl p) = bifundamentalRep.momentMap v k (.inl p)) ∧
    bifundamentalDoubletFirstRep.momentMap (QuaternionInnerProductSpace.inl v) k (.inr 0) = bifundamentalRep.momentMap v k (.inr 0) ∧ bifundamentalDoubletSecondRep.momentMap (QuaternionInnerProductSpace.inl v) k (.inr 0) = bifundamentalRep.momentMap v k (.inr 0) ∧
    bifundamentalDoubletFirstRep.momentMap (QuaternionInnerProductSpace.inl v) k (.inr 1) = 0 ∧ bifundamentalDoubletSecondRep.momentMap (QuaternionInnerProductSpace.inl v) k (.inr 1) = 0) ∧
  (∀ g v, bifundamentalTrifundamentalRep.groupAction g (QuaternionInnerProductSpace.inr v) = QuaternionInnerProductSpace.inr (trifundamentalRep.groupAction (g.1, 1) v)) ∧
  (∀ v k, (∀ p, bifundamentalTrifundamentalRep.momentMap (QuaternionInnerProductSpace.inr v) k (.inl p) = trifundamentalRep.momentMap v k (.inl p)) ∧ bifundamentalTrifundamentalRep.momentMap (QuaternionInnerProductSpace.inr v) k (.inr 0) = 0)

abbrev RealFourComplexThree : Type := (Fin 4 → ℝ) × (Fin 3 → ℂ)
abbrev MatrixThreeProdReal : Type := (Fin 3 → Fin 3 → ℝ) × ℝ
def rankOneCoefficientMatrix : Fin 3 → Fin 3 → ℝ := ![![1, 1, -1], 0, 0]
end MonopoleEquations
