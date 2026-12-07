import MonopoleEquations.ConnectionsAndCurvature.FrameTransitionRotation
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace WedgeStarContraction

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

def starContractionCurrent (α : 𝒜.LocalFamily RealFourSpace) (β : 𝒜.LocalFamily (CotangentTensor (CotangentTensor ℝ))) : 𝒜.LocalFamily RealFourSpace := fun a y => innerContraction (α a y) (selfDualMinusAntiSelfDual ℝ (β a y))

theorem starContractionCurrent_eq (α : 𝒜.LocalFamily RealFourSpace) (β : 𝒜.LocalFamily (CotangentTensor (CotangentTensor ℝ))) (a : Fin 𝒜.numCharts) :
    starContractionCurrent α β a = fun y => WithLp.toLp 2 fun i => ⟪α a y, selfDualMinusAntiSelfDual ℝ (β a y) i⟫ := rfl

end

end WedgeStarContraction

end MonopoleEquations
