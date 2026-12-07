import MonopoleEquations.GaugeRepresentations.ComplexCoordinateMatrices
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
def QuaternionicRepresentation.IsIrreducibleOn {r s : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)
    (π : V →L[ℝ] V) : Prop := ∀ N : Submodule ℝ V,
  (∀ v ∈ N, π v = v ∧ (∀ a, P.quaternionMul a v ∈ N) ∧ ∀ ξ, P.infinitesimalAction ξ v ∈ N) → N = ⊥ ∨ ∀ v, π v ∈ N
def IrreducibleOnSummands : Prop := bifundamentalRep.IsIrreducibleOn 1 ∧ bifundamentalDoubletFirstRep.IsIrreducibleOn QuaternionInnerProductSpace.projInl ∧ bifundamentalDoubletFirstRep.IsIrreducibleOn QuaternionInnerProductSpace.projInr ∧ bifundamentalDoubletSecondRep.IsIrreducibleOn QuaternionInnerProductSpace.projInl ∧
  bifundamentalDoubletSecondRep.IsIrreducibleOn QuaternionInnerProductSpace.projInr ∧ bifundamentalTrifundamentalRep.IsIrreducibleOn QuaternionInnerProductSpace.projInl ∧ bifundamentalTrifundamentalRep.IsIrreducibleOn QuaternionInnerProductSpace.projInr ∧ trifundamentalRep.IsIrreducibleOn 1 ∧ circleQuaternionRep.IsIrreducibleOn 1
end MonopoleEquations
