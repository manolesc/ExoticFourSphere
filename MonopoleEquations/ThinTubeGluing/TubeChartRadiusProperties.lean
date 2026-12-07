import MonopoleEquations.ThinTubeGluing.LocalizedRadiusCutoff
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions TubeCoveringTopology

theorem tubeChartRadiusProperties_holds [Fact CoverCoordinateDeckProperties] [Fact OrthonormalFrameIsTubeBackground] [Fact LocalIsometryNaturality] [Fact AtlasPropertiesHold] : TubeChartRadiusProperties := by
  intro X _ _ _ _ _ _ _ 𝒜 B M Ω L ρ T _
  refine ⟨fun x hx => radius_coveringMap T hx, fun p => ⟨radius_le T p, fun h => radius_nonneg T h p⟩, continuous_radius T,
    fun r hr => setOf_radius_lt_eq_image_tube T hr, fun W hW ho => isOpen_coveringMap_image T hW ho, fun x hx => exists_smooth_local_section T hx,
    fun F ρ' c hF hρ' h2 h3 => ⟨?_, fun a y hy => norm_covariantDeriv_localize_comp_radius_le T hF hρ' h2 h3 a hy⟩⟩
  have hA : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  have := hA.contMDiff_globalize (hA.isCompatible_localize (F ∘ T.radius)) (fun a => contDiffOn_localize_comp_radius T hF hρ' h2 h3 a)
  rwa [hA.globalize_localize] at this

instance instFactTubeChartRadiusProperties
    [Fact CoverCoordinateDeckProperties] [Fact OrthonormalFrameIsTubeBackground] [Fact LocalIsometryNaturality] [Fact AtlasPropertiesHold] : Fact TubeChartRadiusProperties := ⟨tubeChartRadiusProperties_holds⟩

end MonopoleEquations
