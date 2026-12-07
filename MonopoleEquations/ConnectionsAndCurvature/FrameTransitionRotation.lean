import MonopoleEquations.ConnectionsAndCurvature.WedgeInnerContraction
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace WedgeStarContraction

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem frameGeometry_transitionRotation_eq (M : CompatibleMetric B) (a b : Fin 𝒜.numCharts) (x : RealFourSpace) :
    M.frameGeometry.transitionRotation a b x = leftRightMulCLM (star (B.liftedTransition a b x).1) (star (B.liftedTransition a b x).2.1) := rfl

end

end WedgeStarContraction
end MonopoleEquations
