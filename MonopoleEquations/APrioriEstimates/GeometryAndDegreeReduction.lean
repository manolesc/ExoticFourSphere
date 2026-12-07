import MonopoleEquations.APrioriEstimates.APrioriHypotheses
import MonopoleEquations.PhaseTransitionEnergy.UniformGeometryBounds
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology ContinuousMap
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations

def TubeCondition : Type 1 := ∀ (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] (𝒜 : FiniteAtlas X)
  (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜), ConformalStructureData B → Set X → ℝ → ℝ → ℝ → Prop

def GeometricFamilyExists (TP : TubeCondition) : Prop := ∃ W K₀ : Set RealFourSpace, IsOpen W ∧ IsPreconnected W ∧ IsCompact K₀ ∧ K₀ ⊆ W ∧
  ∀ K : Set RealFourSpace, IsCompact K → K₀ ⊆ K → K ⊆ W → ∃ C : ℝ, 0 < C ∧ ∀ R η θ : ℝ, 10 ≤ R → 0 < η → 0 < θ →
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : SecondCountableTopology X) (_ : CompactSpace X)
    (_ : ChartedSpace RealFourSpace X) (_ : IsManifold (𝓡 4) ∞ X) (_ : MeasurableSpace X) (_ : BorelSpace X),
    Nonempty (X ≃ₕ UnitFourSphere) ∧ ∃ (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (S : ℝ → ConformalStructureData B) (Ω : Set X),
      𝒜.HasConvexCharts ∧ ControlledStructureFamily S Ω C R η ∧
      (∃ ζ W' ε v l, (S 0).QuantitativeControl Ω univ ζ C R W' ε v ∧ 0 ≤ ε ∧ 0 < l ∧ l ≤ 1 ∧ ε + v ≤ η * l ∧
        Nonempty ((S 0).metric.SignReversingLineFamily Ω ζ K₀ K C l)) ∧ TP X 𝒜 B (S 1) Ω C R θ

def GaugeDegreeNonzero (TP : TubeCondition) : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ C : ℝ, 0 < C → ∃ δ₁ > 0, ∃ R₀ : ℝ,
  ∀ δ > 0, δ ≤ δ₁ → δ ≤ δ₀ → ∀ R, R₀ ≤ R → ∃ θ > 0,
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
    [MeasurableSpace X] [BorelSpace X], Nonempty (X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ UnitFourSphere) →
  ∀ (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (S : ConformalStructureData B) (Ω : Set X), S.Admissible Ω → B.HasCocycleDefectIn {1, diagonalGaugeElement (-1) (-1)} →
    TP X 𝒜 B S Ω C R θ → ∃ l₀ : ℝ, ∀ l, l₀ ≤ l → ∀ k : ℤ,
    HasEquationDegree S.metric firstRepCouplings (S.pinnedPerturbation n 1 fun p => 1 + (l - 1) * smoothStepUp (R - 4) (S.depth p)) (S.nearSeedDomain δ) k → k ≠ 0

def ReductionToGeometryAndDegree : Prop := ∀ TP, GeometricFamilyExists TP → GaugeDegreeNonzero TP → ExistsSmoothStructureOnSphereWithCount

end MonopoleEquations
