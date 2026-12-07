import MonopoleEquations.ThinTubeGluing.TubeFieldFamilies
import MonopoleEquations.APrioriEstimates.GeometryAndDegreeReduction
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
structure TubeCoveringChart (M : CompatibleMetric B) (Ω : Set X) (L : DeckLattice) (ρ : ℝ) where
  coveringMap : RealFourSpace → X
  frameChange : Fin 𝒜.numCharts → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)
  continuousOn_coveringMap : ContinuousOn coveringMap (tube ρ)
  isLocalIsometry : ∀ b, branchedCoverMetric.orthonormalFrame.IsLocalIsometry (tube ρ ∩ coveringMap ⁻¹' (𝒜.chart b).source) (M.frame b) (𝒜.chartTarget b) (𝒜.chart b ∘ coveringMap) (frameChange b)
  det_frameChange_pos : ∀ b, ∀ x ∈ tube ρ ∩ coveringMap ⁻¹' (𝒜.chart b).source, 0 < (frameChange b x).det
  eq_iff_exists_deckTransform : ∀ x ∈ tube ρ, ∀ y ∈ tube ρ, coveringMap x = coveringMap y ↔ ∃ a b : ℤ, y = L.deckTransform a b x
  mem_of_one_lt_threeHalvesRadius : ∀ x ∈ tube ρ, 1 < threeHalvesRadius x → coveringMap x ∈ Ω
  normalizesComplexStructure_of_one_lt_threeHalvesRadius : ∀ b, ∀ x ∈ tube ρ ∩ coveringMap ⁻¹' (𝒜.chart b).source, 1 < threeHalvesRadius x →
    NormalizesComplexStructure (frameChange b x ∘L leftRightMulCLM (spinFrameChange (planeComplexCoord x)).1 (spinFrameChange (planeComplexCoord x)).2.1)

structure IsThinTubeEnd [MeasurableSpace X] (S : ConformalStructureData B) (Ω : Set X) (C R θ : ℝ) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart S.metric Ω L ρ)
    (ζ : X → ℝ) (W ε v : ℝ) : Prop where
  one_div_add_four_le_length : 1 / θ + 4 ≤ ρ
  mesh_le : L.mesh ≤ θ
  quantitativeControl : S.QuantitativeControl Ω {p | S.depth p ≤ R} ζ C R W ε v
  width_pos_le_one_and_area_le : 0 < W ∧ W ≤ 1 ∧ L.area ≤ θ * W
  eps_nonneg_and_le_area : 0 ≤ ε ∧ ε ≤ L.area
  conformalFactor_eventuallyEq_const : ∀ p, S.depth p ≤ R - 2 → S.conformalFactor =ᶠ[𝓝 p] fun _ => S.conformalFactor p
  depth_bounds_on_tube : ∀ x ∈ tube ρ, S.depth (T.coveringMap x) ≤ 2 ∧ (threeHalvesRadius x ≤ 1 / θ → S.depth (T.coveringMap x) ≤ -4) ∧ (ρ - 2 ≤ threeHalvesRadius x → 0 ≤ S.depth (T.coveringMap x))
  cutoff_values_on_tube : ∀ x ∈ tube ρ, (4 ≤ threeHalvesRadius x → ζ (T.coveringMap x) = 1) ∧ (threeHalvesRadius x ≤ 1 → S.cutoff (T.coveringMap x) = 0)
  depth_nonneg_of_notMem_image : ∀ p, p ∉ T.coveringMap '' tube ρ → 0 ≤ S.depth p ∧ p ∈ Ω ∧ (S.depth p ≤ R → ζ p = 1)

def HasThinTubeEnd : TubeCondition := fun _ _ _ _ _ _ S Ω C R θ =>
  ∃ (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart S.metric Ω L ρ) (ζ : _ → ℝ) (W ε v : ℝ), IsThinTubeEnd S Ω C R θ L ρ T ζ W ε v
end

end MonopoleEquations
