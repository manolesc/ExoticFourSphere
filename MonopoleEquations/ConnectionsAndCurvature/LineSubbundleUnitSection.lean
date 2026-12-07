import MonopoleEquations.ConnectionsAndCurvature.GluedUnitSection
open scoped RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations

theorem lineSubbundleHasUnitSection_of_isCoboundary [Fact UnitaryCocycleIsCoboundary] : LineSubbundleHasUnitSection := by
  intro X _ _ _ _ _ 𝒜 W _ _ _ κ π hT hκ hπ hcomm hline
  obtain ⟨T⟩ := hT
  have H : LineBundleSignTrivialization.IsLineProjectionFamily κ π := ⟨hκ, hπ, hcomm, hline⟩
  obtain ⟨g₀, h₀⟩ := LineBundleSignTrivialization.exists_isSignTrivialization_chart_source H T 0
  obtain ⟨g₁, h₁⟩ := LineBundleSignTrivialization.exists_isSignTrivialization_chart_source H T 1
  obtain ⟨s₀, hs, hse⟩ := LineBundleSignTrivialization.exists_trivializationSign_eq_const T h₀ h₁ H
  have G : LineBundleSignTrivialization.SignTrivializationGluing κ π (T.chart 0).source (T.chart 1).source g₀ g₁ s₀ :=
    ⟨h₀, h₁, (T.chart 0).open_source, (T.chart 1).open_source, fun p => Fin.exists_fin_two.mp (T.exists_mem_chart_source p),
      hs, fun p hp i hi => (LineBundleSignTrivialization.trivializationSign_eq h₀ h₁ H hp.1 hp.2 hi).symm.trans (hse p hp)⟩
  exact ⟨LineBundleSignTrivialization.gluedUnitSection π (T.chart 0).source g₀ g₁ s₀, ⟨LineBundleSignTrivialization.isSmooth_gluedUnitSection G H, LineBundleSignTrivialization.isSection_gluedUnitSection G H⟩,
    fun a x hx => LineBundleSignTrivialization.norm_gluedUnitSection_and_proj_eq G H hx⟩

instance instFactLineSubbundleHasUnitSection [Fact UnitaryCocycleIsCoboundary] : Fact LineSubbundleHasUnitSection := ⟨lineSubbundleHasUnitSection_of_isCoboundary⟩

end MonopoleEquations
