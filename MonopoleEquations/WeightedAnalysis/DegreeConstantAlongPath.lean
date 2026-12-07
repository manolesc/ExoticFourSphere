import MonopoleEquations.WeightedAnalysis.GenericPerturbations
open scoped Topology ContDiff
open Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem degreeConstantAlongPath [Fact ExistsConcreteRealization] [Fact BaseRegularity] [Fact SolutionCompactness] [Fact FiniteRegularListCorrespondence] [Fact PerturbationRepresentable]
    [Fact ZeroCountParityConstantOnPath] : DegreeConstantAlongPath := by
  intro t₀ t'
  obtain ⟨R₀, hR₀, hC⟩ := (Fact.out : SolutionCompactness) t₀ t'
  refine ⟨R₀, hR₀, ?_⟩
  intro D hD ht₀ ht'
  subst ht₀ ht'
  obtain ⟨𝒮, h𝒮⟩ := (Fact.out : ExistsConcreteRealization) D hD
  have hG := (Fact.out : BaseRegularity) D hD 𝒮 h𝒮
  obtain ⟨hC0, -, hC1⟩ := hC D hD 𝒮 h𝒮 rfl rfl
  obtain ⟨d, hd01, hd⟩ := (Fact.out : ZeroCountParityConstantOnPath) _ _ _ _ _ _ 𝒮 hG hC0
  refine ⟨fun s => (d s : ZMod 2), by simp only [hd01], ?_⟩
  intro s hs R₁ hR₁ R₂ n e he
  have h2 : (2 : ℝ) ≤ R₁ := le_trans hR₀ hR₁
  have hP := fun j => (Fact.out : PerturbationRepresentable) D hD 𝒮 h𝒮 R₁ R₂ (e j) h2 (he j)
  choose N DN hRep hPS using hP
  obtain ⟨ε, hε, hData, hZ⟩ := hC1 R₁ hR₁ R₂ n e N DN he hRep
  refine ⟨ε, hε, ?_⟩
  intro l hl m c hc
  obtain ⟨hZ1, hZ2⟩ := hZ s l hl
  obtain ⟨u, hu⟩ := ((Fact.out : FiniteRegularListCorrespondence) D hD 𝒮 h𝒮 R₁ h2 R₂ n e N DN he hRep s l hZ1 hZ2 m).2 ⟨c, hc⟩
  exact hd s hs n N DN (D.spinorBoundDomain R₁) ε (hData s) l hl m u hu

instance instFactDegreeConstantAlongPath
    [Fact ExistsConcreteRealization] [Fact BaseRegularity] [Fact SolutionCompactness] [Fact FiniteRegularListCorrespondence] [Fact PerturbationRepresentable] [Fact ZeroCountParityConstantOnPath] :
    Fact DegreeConstantAlongPath := ⟨degreeConstantAlongPath⟩

end MonopoleEquations
