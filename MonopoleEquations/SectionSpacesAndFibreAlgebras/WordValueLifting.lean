import MonopoleEquations.SectionSpacesAndFibreAlgebras.WordValueSmoothExtension
open scoped ContDiff Topology Manifold RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
open WordValueSmoothExtension

theorem wordValues_extendSmoothly [Fact ExistsDeformationOperators] [Fact DeformationOperatorsAdjointHypoelliptic] [Fact VolumeDensityRatioWeight] [Fact ExistsSmoothResolvent] [Fact SmoothLiftCalculus]
    [Fact LocalOperatorsExist] [Fact ExistsCoordinateScale] [Fact CoordinateScaleBilinearBounds] [Fact CoordinateScaleDifferentialBounds] [Fact CoordinateScaleCompactInjective] [Fact CoordinateScaleComplete]
    [Fact BundleCocyclesOrthogonal] [Fact SourcesAreSmoothSections] : ExistsWordValueLift := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 m hm σX σ hσX hσ w hw
  obtain ⟨hWp, hWneg, Dp, Dm, hD, hVal⟩ := (Fact.out : ExistsDeformationOperators) X 𝒜 r s V P hP B 𝒟
  have hX := ((Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B).1
  obtain ⟨σ0, h0, hl2⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 _ B.positiveFieldCocycle hWp).1 (𝒟.metric 0).frameGeometry
  have hres : ResolventExtendsSmoothly 𝒟 σX σ0 m := fun S hS =>
    exists_extendsSmoothly_shiftedCompositeOperatorInverse Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out hP 𝒟 hX hWp hWneg σX hσX
      σ0 h0 hl2 hD (fun σ' h' => hVal σX σ0 σ' hσX h0 h') m hm S hS
  obtain ⟨F, hFE, hFL⟩ :=
    exists_extendsSmoothly_wordValue Fact.out Fact.out Fact.out Fact.out Fact.out hP 𝒟 hX hWp σX hσX σ0 h0 m hres w hw
  have heq := ((Fact.out : ExistsCoordinateScale) X 𝒜 _ B.positiveFieldCocycle hWp).2 σ0 σ h0 hσ
  have hLt := (Fact.out : SmoothLiftCalculus) B.configCocycle.smoothSections σX B.positiveFieldCocycle.smoothSections σ0 B.positiveFieldCocycle.smoothSections σ B.positiveFieldCocycle.smoothSections σ
  exact ⟨F, hFE, hLt.2.2.2.2.1 F (fun _ => LinearMap.id) hFL
    (fun k => ⟨fun _ => (heq k).1, contDiff_const⟩)⟩

instance instFactWordValueLifting
    [Fact ExistsDeformationOperators] [Fact DeformationOperatorsAdjointHypoelliptic] [Fact VolumeDensityRatioWeight] [Fact ExistsSmoothResolvent] [Fact SmoothLiftCalculus]
    [Fact LocalOperatorsExist] [Fact ExistsCoordinateScale] [Fact CoordinateScaleBilinearBounds] [Fact CoordinateScaleDifferentialBounds] [Fact CoordinateScaleCompactInjective] [Fact CoordinateScaleComplete]
    [Fact BundleCocyclesOrthogonal] [Fact SourcesAreSmoothSections] : Fact ExistsWordValueLift := ⟨wordValues_extendSmoothly⟩

end MonopoleEquations
