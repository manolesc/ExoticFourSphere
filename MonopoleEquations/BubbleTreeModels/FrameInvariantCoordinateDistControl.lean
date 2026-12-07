import MonopoleEquations.BubbleTreeModels.TransitionPairingDistControl
import MonopoleEquations.BubbleTreeModels.VertexPairingDistControl
import MonopoleEquations.BubbleTreeModels.FootPointDistControl
import MonopoleEquations.BubbleTreeModels.GluingPairingDistControl
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.CoordinateDistControl
open MonopoleEquations.MomentDistControlledDependence

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {F : DistControlledTreeFamilyData B p} {ε₀ : ℝ} {C : ChartCutoffs 𝒜} {x₀ : StandardInnerSpace F.paramDim} {σ : BubbleTreeShape 𝒜}
  {as : Fin σ.numNodes → Option (Fin F.numVertices)} {K : Set (σ.ParameterSpace r s)}

theorem coordinateLocallyDistControlled_of_const {c : FrameInvariantCoordinate σ r s V} (h : ∀ x x' θ, (F.tree x).evalCoordinate 𝒟.metric C σ as θ c = (F.tree x').evalCoordinate 𝒟.metric C σ as θ c) :
    CoordinateLocallyDistControlled 𝒟 F ε₀ C x₀ σ as K c :=
  ⟨univ, univ_mem, 0, fun x _ x' _ θ _ _ _ => by rw [h x x' θ, sub_self, abs_zero, zero_mul]⟩

theorem frameInvariantCoordinate_locallyDistControlled [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] [Fact AtlasPropertiesHold] [Fact LeftRightMulIsDoubleCover] [Fact TwoChartConnectionProperties] [Fact TransportFromInfinityLocallyBounded] (hS : StandingHypotheses 𝒟) (hH : F.Hypotheses 𝒟 ε₀) (hx₀ : x₀ ∈ F.domain) (hσ : σ.IsAdmissible) (hK : IsCompact K)
    (hKp : ∀ θ ∈ K, ∀ i, 0 < (θ.2 i).2.1) (c : FrameInvariantCoordinate σ r s V) (hc : c.IsAdmissible) : CoordinateLocallyDistControlled 𝒟 F ε₀ C x₀ σ as K c := by
  cases c with
  | baseCoord a m => exact coordinateLocallyDistControlled_of_const fun x x' θ => by simp only [BubbleTree.evalCoordinate]
  | scaleRatio i => exact coordinateLocallyDistControlled_of_const fun x x' θ => by simp only [BubbleTree.evalCoordinate, BubbleTree.scaleRatio, BubbleTree.parentVertex]; rfl
  | chartPairing a φ ℓ => exact coordinateLocallyDistControlled_chartPairing hS hH hx₀ a φ ℓ hc
  | vertexPairing i φ ℓ => exact coordinateLocallyDistControlled_vertexPairing hS hH hx₀ hK i φ ℓ hc
  | transition a b φ ℓ => exact coordinateLocallyDistControlled_transitionPairing hS hH hx₀ a b φ ℓ hc.1 hc.2
  | fieldPairing a φ v => exact coordinateLocallyDistControlled_fieldPairing hS hH hx₀ a φ v hc
  | position i m => exact coordinateLocallyDistControlled_position hH hx₀ hσ hK hKp i m
  | gluingPairing i φ ℓ => exact coordinateLocallyDistControlled_gluingPairing hS hH hx₀ hσ hK hKp i φ ℓ hc

end MonopoleEquations.CoordinateDistControl
