import MonopoleEquations.ThinTubeGluing.SmoothStepCutoff
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TubeModelComparison

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} {Ω : Set X} {L : DeckLattice} {ρ : ℝ}

theorem chartTargetOver_univ (a : Fin 𝒜.numCharts) : 𝒜.chartTargetOver univ a = 𝒜.chartTarget a := by ext; simp [FiniteAtlas.chartTargetOver]

theorem isSmoothSection_of_isSmoothSectionOn_univ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W}
    {u : 𝒜.LocalFamily W} (h : κ.IsSmoothSectionOn univ u) : κ.IsSmoothSection u := by
  refine ⟨fun a => ?_, fun a b x hx => ?_⟩
  · have := h.1 a; rwa [chartTargetOver_univ] at this
  · have hov := (finiteAtlas_chartProperties 𝒜).overlap_subset a b hx
    exact h.2 a b x ⟨hx, by rw [chartTargetOver_univ]; exact hov⟩

theorem toFields_sub_isSmoothSectionOn_and_pullback [Fact TubeChartPullbackOperatorProperties] {S : ConformalStructureData B} (T : TubeCoveringChart S.metric Ω L ρ) (hd : B.HasDiagonalTransitions) {Y : Set X}
    (hY : IsOpen Y) {c c' : Configuration 𝒜 2 2 RepresentationSpace} (hc : S.metric.IsSmoothConfigurationOn Y c) (hc' : S.metric.IsSmoothConfigurationOn Y c') :
    B.configCocycle.IsSmoothSectionOn Y (c'.toFields - c.toFields) ∧ EqOn (T.pullbackField (c'.toFields - c.toFields)) (T.pullbackConfig c' - T.pullbackConfig c) (tube ρ ∩ T.coveringMap ⁻¹' Y) ∧
      (EqOn (T.pullbackConfig c') (T.pullbackConfig c) (tube ρ ∩ T.coveringMap ⁻¹' Y) →
        ∀ a, ∀ y ∈ 𝒜.chartTargetOver (Y ∩ T.coveringMap '' tube ρ) a, c'.potential a y = c.potential a y ∧ c'.matterField a y = c'.matterField a y ∧ c'.matterField a y = c.matterField a y) := by
  obtain ⟨-, -, -, -, hYf, -⟩ := (Fact.out : TubeChartPullbackOperatorProperties) X 𝒜 B S.metric Ω L ρ T hd
  obtain ⟨-, -, -, hcf⟩ := hYf Y hY
  obtain ⟨-, -, -, hdiff, -, -⟩ := hcf c hc
  obtain ⟨h1, h2, h3⟩ := hdiff c' hc'
  exact ⟨h1, h2, fun h a y hy => ⟨(h3 h a y hy).1, rfl, (h3 h a y hy).2⟩⟩

theorem toFields_eq_of_potential_eq_of_matterField_eq {c c' : Configuration 𝒜 2 2 RepresentationSpace} {a : Fin 𝒜.numCharts} {y : RealFourSpace} (h1 : c'.potential a y = c.potential a y) (h2 : c'.matterField a y = c.matterField a y) :
    c'.toFields a y = c.toFields a y := by
  simp only [Configuration.toFields, h1, h2]

end

end TubeModelComparison
end MonopoleEquations
