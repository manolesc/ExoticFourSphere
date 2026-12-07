import MonopoleEquations.SectionSpacesAndFibreAlgebras.OrientedExtensionRealization
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations

theorem existsOrientedCompletionRealization_holds [Fact GeometricSystemExists] [Fact ScaledSystemValid] [Fact ExistsLevelCompletion] [Fact ScaledSystemOrientable]
    [Fact GeometricIndexAndOrientation] [Fact LevelCompletionFiniteIndex] [Fact ExtendedEquationZeroIffSolution] : ExistsOrientedCompletionRealization := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 E J a b t₀ hE hOri hJ hJab h0
  obtain ⟨𝒮, hG⟩ := (Fact.out : GeometricSystemExists) X 𝒜 r s V P hP B 𝒟
  have hV : 𝒮.IsAdmissible := (Fact.out : ScaledSystemValid) X 𝒜 r s V P hP B 𝒟 𝒮 hG
  obtain ⟨G, _, 𝒢, val, hR⟩ := (Fact.out : ExistsLevelCompletion) _ _ _ _ _ 𝒮 hV 7 le_rfl J
  obtain ⟨hind, hsgn⟩ := (Fact.out : GeometricIndexAndOrientation) X 𝒜 r s V P hP B 𝒟 𝒮 hG 7 le_rfl J G 𝒢 val hR
  obtain ⟨-, hconst, -⟩ := (Fact.out : LevelCompletionFiniteIndex) _ _ _ _ _ 𝒮 hV 7 le_rfl J G 𝒢 val hR
  have hq : ∀ t x, index (𝒢.deformationOperator t x) = (E.numConstraints : ℤ) := fun t x => by
    rw [hconst t t₀ x 0, hind t₀ 0, h0]
  have hall : ∀ t, B.deformationPair.index (𝒟.metric t).frameGeometry = E.numConstraints := fun t => by
    rw [← hind t 0, hq t 0]
  obtain ⟨R, hRo⟩ := (Fact.out : ScaledSystemOrientable) _ _ _ _ _ 𝒮 hV 7 le_rfl J G 𝒢 val hR a b E.numConstraints hJab hq
    (hsgn hOri)
  obtain ⟨⟨σ, κ, hσκ⟩, -⟩ := (Fact.out : ExtendedEquationZeroIffSolution) X 𝒜 r s V P hP B 𝒟 E hE
  exact ⟨⟨𝒮, hG, G, 𝒢, val, hR, hJ, R, hRo, hall, σ, κ, hσκ⟩⟩

instance instFactExtendedRealizationExists
    [Fact GeometricSystemExists] [Fact ScaledSystemValid] [Fact ExistsLevelCompletion] [Fact ScaledSystemOrientable]
    [Fact GeometricIndexAndOrientation] [Fact LevelCompletionFiniteIndex] [Fact ExtendedEquationZeroIffSolution] : Fact ExistsOrientedCompletionRealization := ⟨existsOrientedCompletionRealization_holds⟩
end MonopoleEquations
