import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothCompositionAndRealizationProperties
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations

theorem existsCompletionRealization_holds [Fact GeometricSystemExists] [Fact ScaledSystemValid] [Fact ExistsLevelCompletion] [Fact ScaledSystemAdmissible] [Fact ScaledSystemOrientable]
    [Fact GeometricIndexAndOrientation] [Fact LevelCompletionFiniteIndex] : OrientedRealizationExists := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 J a b t₀ hOri hJ hJab h0
  obtain ⟨𝒮, hG⟩ := (Fact.out : GeometricSystemExists) X 𝒜 r s V P hP B 𝒟
  have hV : 𝒮.IsAdmissible := (Fact.out : ScaledSystemValid) X 𝒜 r s V P hP B 𝒟 𝒮 hG
  obtain ⟨G, _, 𝒢, val, hR⟩ := (Fact.out : ExistsLevelCompletion) _ _ _ _ _ 𝒮 hV 7 le_rfl J
  obtain ⟨hind, hsgn⟩ := (Fact.out : GeometricIndexAndOrientation) X 𝒜 r s V P hP B 𝒟 𝒮 hG 7 le_rfl J G 𝒢 val hR
  obtain ⟨-, hconst, -⟩ := (Fact.out : LevelCompletionFiniteIndex) _ _ _ _ _ 𝒮 hV 7 le_rfl J G 𝒢 val hR
  have hzero : ∀ t x, index (𝒢.deformationOperator t x) = ((0 : ℕ) : ℤ) := fun t x => by
    rw [hconst t t₀ x 0, hind t₀ 0, h0]; rfl
  obtain ⟨hadm, hval⟩ := (Fact.out : ScaledSystemAdmissible) _ _ _ _ _ 𝒮 hV 7 le_rfl J G 𝒢 val hR
  obtain ⟨R, hRo⟩ := (Fact.out : ScaledSystemOrientable) _ _ _ _ _ 𝒮 hV 7 le_rfl J G 𝒢 val hR a b 0 hJab hzero
    (hsgn hOri)
  exact ⟨⟨𝒮, hG, G, 𝒢, val, hR, R, ⟨hval hJ, hadm, hRo⟩⟩⟩

instance instFactRealizationExists
    [Fact GeometricSystemExists] [Fact ScaledSystemValid] [Fact ExistsLevelCompletion] [Fact ScaledSystemAdmissible] [Fact ScaledSystemOrientable]
    [Fact GeometricIndexAndOrientation] [Fact LevelCompletionFiniteIndex] : Fact OrientedRealizationExists := ⟨existsCompletionRealization_holds⟩
end MonopoleEquations
