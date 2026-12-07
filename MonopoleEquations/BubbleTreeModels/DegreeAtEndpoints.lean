import MonopoleEquations.SectionSpacesAndFibreAlgebras.OrientedExtensionRealization
import MonopoleEquations.BubbleTreeModels.BubbleTreeIsomorphism
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations

def DegreeEqAtEndpoints : Prop := ∀ (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (P : QuaternionicRepresentation r s V) (𝒜 : FiniteAtlas X)
  (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B) (E : BlockWeightedExtension V), StandingHypotheses 𝒟 → E.IsAdmissible P → SolutionsAvoidDomainBoundary 𝒟 E → NoSolutionOfHigherCharge 𝒟 E 0 →
  NoSolutionOfHigherCharge 𝒟 E 1 → ∀ J : Set ℝ, Icc (0 : ℝ) 1 ⊆ J → ∀ ℛ : OrientedExtensionRealization 𝒟 E J, ∃ n, ℛ.HasDegree 0 n ∧ ℛ.HasDegree 1 n

def DegreeEqZeroOfEmptyStart : Prop := ∀ (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (P : QuaternionicRepresentation r s V) (𝒜 : FiniteAtlas X)
  (B : LiftedPrincipalBundle P 𝒜) (𝒟 : DeformationPath B) (E : BlockWeightedExtension V), StandingHypotheses 𝒟 → E.IsAdmissible P → SolutionsAvoidDomainBoundary 𝒟 E → NoSolutionOfHigherCharge 𝒟 E 0 →
  NoSolutionOfHigherCharge 𝒟 E 1 → (∀ c, E.IsSolution (𝒟.metric 0) (𝒟.coupling 0) (𝒟.perturbation 0) c → (0, E.blockSqNorms (𝒟.metric 0) c) ∉ E.domain) →
  ∀ J : Set ℝ, Icc (0 : ℝ) 1 ⊆ J → ∀ ℛ : OrientedExtensionRealization 𝒟 E J, ℛ.HasDegree 1 0 ∧ ∀ n, ℛ.HasDegree 1 n → n = 0

end MonopoleEquations
