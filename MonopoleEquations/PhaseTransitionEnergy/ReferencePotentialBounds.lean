import MonopoleEquations.PhaseTransitionEnergy.CutoffFieldStrengthBounds
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace CutoffPotentialFieldStrength

theorem contDiffOn_localize {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
    (𝒜 : FiniteAtlas X) {g : X → ℝ} (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g) (a : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ (𝒜.localize g a) (𝒜.chartTarget a) := by
  have h1 := contMDiffOn_symm_of_mem_maximalAtlas (𝒜.chart_mem_maximalAtlas a)
  have h2 : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (g ∘ (𝒜.chart a).symm) (𝒜.chart a).target :=
    hg.comp_contMDiffOn h1
  exact contMDiffOn_iff_contDiffOn.mp h2

theorem localize_eventuallyEq_zero_of_not_mem_tsupport {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] (𝒜 : FiniteAtlas X) {g : X → ℝ}
    (a : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) (hp : (𝒜.chart a).symm x ∉ tsupport g) :
    𝒜.localize g a =ᶠ[𝓝 x] 0 := by
  rw [notMem_tsupport_iff_eventuallyEq] at hp
  exact hp.comp_tendsto ((𝒜.chart a).continuousAt_symm hx)

end CutoffPotentialFieldStrength

open CutoffPotentialFieldStrength in
theorem referencePotentialBounds_holds [Fact ChartBoundsImplyCurvatureBounds] [Fact InterpolatedPotentialIsConnection] [Fact CurvatureOfInducedConnections] [Fact TwoFormDecomposition] : ReferencePotentialBounds := by
  have hLP : InterpolatedPotentialIsConnection := @Fact.out InterpolatedPotentialIsConnection _
  intro C
  obtain ⟨C', hC'0, hQ⟩ := (Fact.out : ChartBoundsImplyCurvatureBounds) C
  have hM := quadraticTermBound_nonneg hC'0.le
  have h0 : 0 ≤ ‖diagonalGaugeAlgebraCLM‖ * (basisProductNormAverage * C') := by have := basisProductNormAverage_nonneg; positivity
  refine ⟨2 * (2 * quadraticTermBound C') + 2 * (2 * (‖diagonalGaugeAlgebraCLM‖ * (basisProductNormAverage * C'))) + 1, by positivity, ?_⟩
  intro X _ _ _ _ _ 𝒜 P B S Ω hP hok
  refine ⟨?_, ?_, ?_⟩
  · exact hLP S.metric hP hok.hasDiagonalTransitions hok.isOpen hok.normalizesImagIOn hok.contMDiff_cutoff hok.tsupport_cutoff_subset hok.contMDiff_conformalFactor
  · intro a y hy
    simp only [ConformalStructureData.referencePotential, hy, one_smul]
    rw [selfDualConnectionPotential_add_reducedPotentialDifference]
    rfl
  · intro a x hx hQx
    obtain ⟨hr, hdf, hdρ, hin⟩ := hQ S hok a x hx hQx
    have he := S.metric.frame_isSmoothOn a
    have hf := contDiffOn_localize 𝒜 hok.contMDiff_conformalFactor a
    have hρ := contDiffOn_localize 𝒜 hok.contMDiff_cutoff a
    show ‖fieldStrength (S.metric.frame a) (fun y => (S.metric.frame a).selfDualConnectionPotential y +
      𝒜.localize S.cutoff a y • (S.metric.frame a).reducedPotentialDifference ((S.metric.frame a).scaledComplexGradient (1 / 4) (𝒜.localize S.conformalFactor a)) y) x‖ ≤ _
    by_cases hp : (𝒜.chart a).symm x ∈ tsupport S.cutoff
    · obtain ⟨hk, hph, hphM⟩ := hin (hok.tsupport_cutoff_subset hp)
      have h01 := hok.cutoff_mem_Icc ((𝒜.chart a).symm x)
      have := norm_fieldStrength_le_of_cutoff_mem_unitInterval he hf hρ hx hC'0.le hr hdf hdρ h01.1 h01.2 hk hph hphM
      linarith
    · have := norm_fieldStrength_le_of_cutoff_eventuallyEq_zero (f := 𝒜.localize S.conformalFactor a) he hx (localize_eventuallyEq_zero_of_not_mem_tsupport 𝒜 a hx hp) hC'0.le hr
      linarith

instance instFactReferencePotentialBounds
    [Fact ChartBoundsImplyCurvatureBounds] [Fact InterpolatedPotentialIsConnection] [Fact CurvatureOfInducedConnections] [Fact TwoFormDecomposition] : Fact ReferencePotentialBounds := ⟨referencePotentialBounds_holds⟩

end MonopoleEquations
