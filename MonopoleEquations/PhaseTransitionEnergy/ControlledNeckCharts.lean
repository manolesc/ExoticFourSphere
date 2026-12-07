import MonopoleEquations.PhaseTransitionEnergy.UniformGeometryBounds
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

structure SignedHolomorphicIsometricChart (G : OrthonormalFrameMetric 𝒜) (Ω : Set X) where
  domain : Set RealFourSpace
  map : RealFourSpace → X
  frame : Frame
  frameChange : Fin 𝒜.numCharts → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)
  holomorphicSign : Fin 𝒜.numCharts → RealFourSpace → ℝ
  frame_isSmoothOn : frame.IsSmoothOn domain
  continuousOn_map : ContinuousOn map domain
  injOn_map : InjOn map domain
  map_mem : ∀ z ∈ domain, map z ∈ Ω
  isLocalIsometry : ∀ b, frame.IsLocalIsometry (domain ∩ map ⁻¹' (𝒜.chart b).source) (G.frame b) (𝒜.chartTarget b) (𝒜.chart b ∘ map) (frameChange b)
  frameChange_complexStructure_eq_sign_smul : ∀ b, ∀ z ∈ domain ∩ map ⁻¹' (𝒜.chart b).source,
    (holomorphicSign b z = 1 ∨ holomorphicSign b z = -1) ∧ ∀ v, frameChange b z (complexStructure v) = holomorphicSign b z • complexStructure (frameChange b z v)

def neckBox (a₀ a₁ : ℝ) : Set RealFourSpace := {y | y 0 ∈ Ioo a₀ a₁ ∧ ∀ i : Fin 3, y i.succ ∈ Ioo (0 : ℝ) 1}

structure ControlledNeckCharts {G : OrthonormalFrameMetric 𝒜} {Ω : Set X} (c n : SignedHolomorphicIsometricChart G Ω) (ζ : X → ℝ) (K₀ K : Set RealFourSpace) (C l : ℝ) where
  compact_subset_centralChart_domain : K ⊆ c.domain
  centralChart_bounds_on_compact : ∀ z ∈ K, ζ (c.map z) = 1 ∧ ‖c.frame.coframe z‖ ≤ C ∧ 1 / C ≤ c.frame.volumeDensity z ∧ c.frame.volumeDensity z ≤ C
  neckStart : ℝ
  neckEnd : ℝ
  neckStart_add_two_le_neckEnd : neckStart + 2 ≤ neckEnd
  profile : ℝ → ℝ
  continuousOn_profile : ContinuousOn profile (Icc neckStart neckEnd)
  profile_pos : ∀ h ∈ Icc neckStart neckEnd, 0 < profile h
  neckBox_subset_domain : neckBox neckStart neckEnd ⊆ n.domain
  neck_bounds : ∀ y ∈ neckBox neckStart neckEnd, ζ (n.map y) = 1 ∧ ‖n.frame.coframe y (EuclideanSpace.single 0 1)‖ ≤ C * profile (y 0) ∧
    l * profile (y 0) / C ≤ n.frame.volumeDensity y
  startSlab_preserves_holomorphicSign : ∀ y ∈ neckBox neckStart (neckStart + 1), 1 / C ≤ n.frame.volumeDensity y ∧ ∃ z ∈ K₀, c.map z = n.map y ∧
    ∀ b, n.map y ∈ (𝒜.chart b).source → n.holomorphicSign b y = c.holomorphicSign b z
  endSlab_reverses_holomorphicSign : ∀ y ∈ neckBox (neckEnd - 1) neckEnd, 1 / C ≤ n.frame.volumeDensity y ∧ ∃ z ∈ K₀, c.map z = n.map y ∧
    ∀ b, n.map y ∈ (𝒜.chart b).source → n.holomorphicSign b y = -c.holomorphicSign b z
end

def ExistsSandwichOfPhaseGap : Prop := ∀ C : ℝ, 0 < C → ∃ η : ℝ, 0 < η ∧
  ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B₁ : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
    (S : ConformalStructureData B₁) (M' : CompatibleMetric B₁) {Ω : Set X} {ζ : X → ℝ} {R W ε v lam : ℝ},
    𝒜.HasConvexCharts → S.QuantitativeControl Ω univ ζ C R W ε v → B₁.HasCocycleDefectIn {1, diagonalGaugeElement (-1) (-1)} → 0 ≤ ε →
    1 / C ≤ (S.metric.frameGeometry.frameVolumeMeasure univ).toReal → 0 < lam → lam ≤ 1 → ε + v ≤ η * lam →
    S.metric.HasPhaseTransitionCost Ω ζ lam → S.metric.IsConformalRescaling M' S.conformalFactor →
  ∃ (B₂ : LiftedPrincipalBundle bifundamentalDoubletSecondRep 𝒜) (M₂ : ℝ → CompatibleMetric B₂) (c₁ c₂ : ℝ → GaugeFactor 2 2 → ℝ),
    IsComparisonPath B₁ B₂ (fun _ => M') M₂ c₁ c₂ ∧ c₁ 1 = firstRepCouplings

end MonopoleEquations
