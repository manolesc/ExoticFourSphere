import MonopoleEquations.PhaseTransitionEnergy.UniformGeometryBounds
import MonopoleEquations.APrioriEstimates.UnitaryGaugeSolution
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations

def ConformalStructureData.referencePotential {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation 2 2 RepresentationSpace}
    {B : LiftedPrincipalBundle P 𝒜} (S : ConformalStructureData B) : Fin 𝒜.numCharts → GaugePotential 2 2 := fun a y => (S.metric.frame a).selfDualConnectionPotential y +
  𝒜.localize S.cutoff a y • (S.metric.frame a).reducedPotentialDifference ((S.metric.frame a).scaledComplexGradient (1 / 4) (𝒜.localize S.conformalFactor a)) y

def ChartBoundsImplyCurvatureBounds : Prop := ∀ C : ℝ, ∃ C' : ℝ, 0 < C' ∧ ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]
    [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation 2 2 RepresentationSpace} {B : LiftedPrincipalBundle P 𝒜}
    (S : ConformalStructureData B) {Ω : Set X}, S.Admissible Ω → ∀ a, ∀ x ∈ 𝒜.chartTarget a,
    (∃ Q : IsometricBallChart S.metric.frameGeometry Ω ((𝒜.chart a).symm x), S.ChartBounded Q C) →
  (∀ i j k l, |(S.metric.frame a).curvatureTensor x i j k l| ≤ C') ∧ ‖covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize S.conformalFactor a) x‖ ≤ C' ∧
    ‖covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize S.cutoff a) x‖ ≤ C' ∧ ((𝒜.chart a).symm x ∈ Ω →
      ‖(S.metric.frame a).connectionFormJKPart x‖ ≤ C' ∧ ‖(S.metric.frame a).twistSelfDualCurvature ((S.metric.frame a).scaledComplexGradient (1 / 4) (𝒜.localize S.conformalFactor a)) x‖ ≤ C' ∧
      ‖(S.metric.frame a).twistAntiSelfDualCurvature ((S.metric.frame a).scaledComplexGradient (1 / 4) (𝒜.localize S.conformalFactor a)) x‖ ≤ C')

def ReferencePotentialBounds : Prop := ∀ C : ℝ, ∃ C' : ℝ, 0 < C' ∧ ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]
    [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation 2 2 RepresentationSpace} {B : LiftedPrincipalBundle P 𝒜}
    (S : ConformalStructureData B) {Ω : Set X}, P.IsQuaternionicUnitary → S.Admissible Ω → S.metric.IsConnection S.referencePotential ∧
    (∀ a y, 𝒜.localize S.cutoff a y = 1 → S.referencePotential a y = seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a) y) ∧
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, (∃ Q : IsometricBallChart S.metric.frameGeometry Ω ((𝒜.chart a).symm x), S.ChartBounded Q C) →
      ‖fieldStrength (S.metric.frame a) (S.referencePotential a) x‖ ≤ C'

end MonopoleEquations
