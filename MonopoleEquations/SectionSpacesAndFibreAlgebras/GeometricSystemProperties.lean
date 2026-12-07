import MonopoleEquations.SectionSpacesAndFibreAlgebras.OrientedExtensionRealization
open scoped Topology ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations

theorem geometricSystemProperties_holds [Fact ThickenedZeroIffSolution] [Fact GeometricThickeningFormulas] [Fact GeometricThickeningAdmissibleWithIndex] [Fact GeometricIrreducibleIff] [Fact ThickeningDimensionFormula]
    [Fact CompletedDomainOpenInvariant] [Fact ExtensionDomainsAdmissible] [Fact ExistsLevelCompletion] [Fact ScaledSystemValid] : SmallSolutionRegionIsGood := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 𝒮 geo p hp hx Θ hΘ σ κ hσ b ε δ J k' hJ hk hyp
  have hV : 𝒮.IsAdmissible := (Fact.out : ScaledSystemValid) X 𝒜 r s V P hP B 𝒟 𝒮 geo
  obtain ⟨G, _, 𝒢, val, hR⟩ := (Fact.out : ExistsLevelCompletion) _ _ _ _ _ 𝒮 hV 7 le_rfl J
  have hdom : ∀ t u, (t, 𝒮.configScale.toCompletedLevel (7 + 1) u) ∈ 𝒮.configScale.completedDomain (7 + 1) (𝒟.boundedRegion p.extension b δ) ↔
      (t, u) ∈ 𝒟.boundedRegion p.extension b δ :=
    ((Fact.out : CompletedDomainOpenInvariant) X 𝒜 r s V P hP B 𝒟 𝒮 geo 7 le_rfl J G 𝒢 val hR _
      (((Fact.out : ExtensionDomainsAdmissible) X 𝒜 r s V P hP B 𝒟 p.extension hx).2 b δ)).2
  have hdict := (Fact.out : ThickenedZeroIffSolution) X 𝒜 r s V P hP B 𝒟 𝒮 geo p hp hx Θ hΘ σ κ hσ
  have hip : ∀ t (u : B.configCocycle.smoothSections) ξ, toExtendedFamily ξ = (𝒟.thickenedState t u ξ).stabilizedSection 𝒟.metric →
      Θ.innerProduct t ξ ξ = (𝒟.thickenedState t u ξ).normSq 𝒟.metric := by
    intro t u ξ he
    have h := ((Fact.out : GeometricThickeningFormulas) X 𝒜 r s V P hP B 𝒟 𝒮 geo p hp Θ hΘ t u).2.1 ξ ξ
    rw [h, he]
    rfl
  have hrg : ∀ t u ξ, Θ.IsRegularRegionPoint 𝒮 σ κ p.constraintIndex 7 (𝒮.configScale.completedDomain (7 + 1) (𝒟.boundedRegion p.extension b δ)) ε t u ξ ↔
      (t, u) ∈ 𝒟.boundedRegion p.extension b δ ∧ (𝒟.thickenedState t u ξ).IsSolution 𝒟.metric 𝒟.coupling 𝒟.perturbation ∧
        toExtendedFamily ξ = (𝒟.thickenedState t u ξ).stabilizedSection 𝒟.metric ∧ (𝒟.thickenedState t u ξ).normSq 𝒟.metric < ε ^ 2 := by
    intro t u ξ
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨h4, h5⟩ := ((hdict t u ξ).1).1 h2
      exact ⟨(hdom t u).1 h1, h4, h5, by rwa [← hip t u ξ h5]⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨(hdom t u).2 h1, ((hdict t u ξ).1).2 ⟨h2, h3⟩, by rwa [hip t u ξ h3]⟩
  refine ⟨?_, hrg⟩
  intro t u ξ h
  have hz : Θ.IsExtendedZero 𝒮 σ κ p.constraintIndex t u ξ := h.2.1
  obtain ⟨h1, h2, -, h4⟩ := (hrg t u ξ).1 h
  obtain ⟨hF, hO, hS⟩ := hyp t u ξ h1 h2 h4
  obtain ⟨hsurj, -, -, -, hcon⟩ :=
    (Fact.out : ThickeningDimensionFormula) X 𝒜 r s V P hP B 𝒟 p hp Θ hΘ t u hO
  have hind := ((Fact.out : GeometricThickeningAdmissibleWithIndex) X 𝒜 r s V P hP B 𝒟 𝒮 geo p hp Θ hΘ).2 t
  refine ⟨hJ h1.2.1, ((Fact.out : GeometricIrreducibleIff) X 𝒜 r s V P hP B 𝒟 𝒮 geo t u).2 hF, hsurj, ?_,
    (hdict t u ξ).2.1 hz hS⟩
  rw [hind, ← hk, ← hcon t, hcon 0]

instance instFactGeometricSystemProperties
    [Fact ThickenedZeroIffSolution] [Fact GeometricThickeningFormulas] [Fact GeometricThickeningAdmissibleWithIndex] [Fact GeometricIrreducibleIff] [Fact ThickeningDimensionFormula]
    [Fact CompletedDomainOpenInvariant] [Fact ExtensionDomainsAdmissible] [Fact ExistsLevelCompletion] [Fact ScaledSystemValid] : Fact SmallSolutionRegionIsGood := ⟨geometricSystemProperties_holds⟩
end MonopoleEquations
