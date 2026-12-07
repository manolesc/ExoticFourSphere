import MonopoleEquations.BubbleTreeModels.ParallelTransportDistEstimates
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.CoordinateDistControl
open MonopoleEquations.MomentDistControlledDependence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

structure DistControlledTreeFamilyData (B : LiftedPrincipalBundle P 𝒜) (p : ThickeningChoice 𝒜 r s V) where
  numElements : ℕ
  paramDim : ℕ
  domain : Set (StandardInnerSpace paramDim)
  bundleClass : B.EquivalentOffFinite
  numVertices : ℕ
  parent : Fin numVertices → Option (Fin numVertices)
  chart : Fin numVertices → Fin 𝒜.numCharts
  clutching : Fin numVertices → RealFourSpace → GaugeAmbientAlgebra r s
  thickenedPoint : StandardInnerSpace paramDim → StabilizedConfiguration 𝒜 r s V p.numWords
  basePoint : StandardInnerSpace paramDim → Fin numVertices → X
  attachPoint : StandardInnerSpace paramDim → Fin numVertices → RealFourSpace
  vertexData : StandardInnerSpace paramDim → Fin numVertices → TwoChartConnection r s
  rootElement : StandardInnerSpace paramDim → Fin numElements → ThickenedTargetSpace 𝒜 V p.numWords
  vertexElement : StandardInnerSpace paramDim → Fin numElements → Fin numVertices → RealFourSpace → V

namespace DistControlledTreeFamilyData
variable {p : ThickeningChoice 𝒜 r s V} (F : DistControlledTreeFamilyData B p)
abbrev tree (x : StandardInnerSpace F.paramDim) : BubbleTree B p.numWords F.numElements := treeAt p.numWords F.numElements F.bundleClass F.parent F.chart F.thickenedPoint F.basePoint F.attachPoint F.vertexData F.rootElement F.vertexElement x
abbrev time (x : StandardInnerSpace F.paramDim) : ℝ := (F.thickenedPoint x).time
structure Hypotheses [MeasurableSpace X] (𝒟 : DeformationPath B) (ε₀ : ℝ) : Prop where
  tolerance_pos : 0 < ε₀
  distControlled : DistControlledTreeFamily F.domain F.bundleClass F.numVertices F.parent F.chart F.clutching F.thickenedPoint F.basePoint F.attachPoint F.vertexData F.rootElement F.vertexElement
  tree_isAdmissible : ∀ x ∈ F.domain, (F.tree x).IsAdmissible 𝒟 ε₀
end DistControlledTreeFamilyData

def CoordinateLocallyDistControlled {p : ThickeningChoice 𝒜 r s V} (𝒟 : DeformationPath B) (F : DistControlledTreeFamilyData B p) (ε₀ : ℝ) (C : ChartCutoffs 𝒜) (x₀ : StandardInnerSpace F.paramDim) (σ : BubbleTreeShape 𝒜)
    (as : Fin σ.numNodes → Option (Fin F.numVertices)) (K : Set (σ.ParameterSpace r s)) (c : FrameInvariantCoordinate σ r s V) : Prop :=
  ∃ U ∈ 𝓝[F.domain] x₀, ∃ L : ℝ, ∀ x ∈ U, ∀ x' ∈ U, ∀ θ ∈ K,
    (F.tree x).weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 → (F.tree x').weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 →
    |(F.tree x).evalCoordinate 𝒟.metric C σ as θ c - (F.tree x').evalCoordinate 𝒟.metric C σ as θ c| ≤ L * dist x x'

end MonopoleEquations.CoordinateDistControl
