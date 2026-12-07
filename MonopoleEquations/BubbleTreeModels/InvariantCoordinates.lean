import MonopoleEquations.BubbleTreeModels.ThickenedRegion
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

abbrev GaugeGroup (r s : ℕ) : Type := unitary (GaugeAmbientAlgebra r s)
instance instMeasurableSpaceGaugeGroup : MeasurableSpace (GaugeGroup r s) := borel _
instance instOpenGeneratedMeasurableGaugeGroup : BorelSpace (GaugeGroup r s) := ⟨rfl⟩
structure InvariantProbabilityMeasures (r s : ℕ) where
  gaugeGroupMeasure : Measure (GaugeGroup r s)
  unitQuaternionMeasure : Measure (GaugeGroup 1 0)
  gaugeGroupMeasure_isInvariant_isProbability : gaugeGroupMeasure.IsHaarMeasure ∧ IsProbabilityMeasure gaugeGroupMeasure
  unitQuaternionMeasure_isInvariant_isProbability : unitQuaternionMeasure.IsHaarMeasure ∧ IsProbabilityMeasure unitQuaternionMeasure
def smoothStepDown (a b x : ℝ) : ℝ := Real.smoothTransition ((b - x) / (b - a))
def unitBallBump (w : RealFourSpace) : ℝ := smoothStepDown 1 4 (‖w‖ ^ 2)

structure ChartCutoffs (𝒜 : FiniteAtlas X) where
  innerCutoff : 𝒜.LocalFamily ℝ
  outerCutoff : 𝒜.LocalFamily ℝ
  contDiff_innerCutoff_outerCutoff : ∀ a, ContDiff ℝ ∞ (innerCutoff a) ∧ ContDiff ℝ ∞ (outerCutoff a)
  hasCompactSupport_outerCutoff : ∀ a, HasCompactSupport (outerCutoff a) ∧ tsupport (outerCutoff a) ⊆ 𝒜.chartTarget a
  cutoffs_nonneg_le_one : ∀ a x, 0 ≤ innerCutoff a x ∧ innerCutoff a x ≤ 1 ∧ 0 ≤ outerCutoff a x ∧ outerCutoff a x ≤ 1
  outerCutoff_eventually_eq_one : ∀ a, ∀ᶠ x in 𝓝ˢ (tsupport (innerCutoff a)), outerCutoff a x = 1
  exists_innerCutoff_pos : ∀ a, (∃ x, x ∈ 𝒜.chartTarget a) → ∃ x, 0 < innerCutoff a x
  exists_mem_source_innerCutoff_pos : ∀ q, ∃ a, q ∈ (𝒜.chart a).source ∧ 0 < innerCutoff a (𝒜.chart a q)

structure ChartPotentialData (r s : ℕ) (V : Type) (k : ℕ) where
  potential : GaugePotential r s
  frame : Frame
  innerCutoff : RealFourSpace → ℝ
  outerCutoff : RealFourSpace → ℝ
  energyFunctional : (RealFourSpace → ℝ) → ℝ
  localSections : Fin k → RealFourSpace → V
abbrev BubbleParameters (r s : ℕ) : Type := RealFourSpace × ℝ × GaugeGroup 1 0 × GaugeGroup r s
namespace ChartPotentialData
variable {k : ℕ} (Λ : ChartPotentialData r s V k)
def linearPart (ξ : BubbleParameters r s) : RealFourSpace →L[ℝ] RealFourSpace := ξ.2.1 • (Λ.frame ξ.1 ∘L leftRightMulCLM (ξ.2.2.1.1.1 0) 1)
def affineChart (ξ : BubbleParameters r s) (z : RealFourSpace) : RealFourSpace := ξ.1 + Λ.linearPart ξ z
def radialGauge (y : RealFourSpace) (g : GaugeGroup r s) (u : RealFourSpace) : GaugeAmbientAlgebra r s := segmentParallelTransport Λ.potential y u * g.1
def rescaledCoord (y : RealFourSpace) (lam : ℝ) (u : RealFourSpace) : RealFourSpace := lam⁻¹ • (Λ.frame y).inverse (u - y)
def localMass (y : RealFourSpace) (lam : ℝ) : ℝ := Λ.energyFunctional fun u => unitBallBump (Λ.rescaledCoord y lam u)
def energySpread (y : RealFourSpace) (lam : ℝ) : ℝ :=
  Λ.localMass y lam * Λ.energyFunctional (fun u => unitBallBump (Λ.rescaledCoord y lam u) * ‖Λ.rescaledCoord y lam u‖ ^ 2) -
    ∑ m, Λ.energyFunctional (fun u => unitBallBump (Λ.rescaledCoord y lam u) * Λ.rescaledCoord y lam u m) ^ 2
def holonomyPairing (y : RealFourSpace) (g : GaugeGroup r s) (κ : RealFourSpace → RealFourSpace) (φ : RealFourSpace × RealFourSpace → ℝ) (ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ) : ℝ :=
  ∫ w : RealFourSpace × RealFourSpace, φ w * (Λ.outerCutoff (κ w.1) * Λ.outerCutoff (κ w.2) *
    ℓ (star (Λ.radialGauge y g (κ w.2)) * segmentParallelTransport Λ.potential (κ w.1) (κ w.2) * Λ.radialGauge y g (κ w.1)))
def sectionPairing (P : QuaternionicRepresentation r s V) (y : RealFourSpace) (g : GaugeGroup r s) (κ : RealFourSpace → RealFourSpace) (c : ℝ) (u : RealFourSpace → V) (φ : RealFourSpace → ℝ) (v : V) : ℝ :=
  ∫ z, φ z * (c * Λ.outerCutoff (κ z) * ⟪v, P.groupAction (star (Λ.radialGauge y g (κ z))) (u (κ z))⟫)
end ChartPotentialData

structure BubbleTreeShape (𝒜 : FiniteAtlas X) where
  numNodes : ℕ
  parent : Fin numNodes → Option (Fin numNodes)
  chartIndex : Fin numNodes → Fin 𝒜.numCharts
  bound : ℝ
def BubbleTreeShape.IsAdmissible (σ : BubbleTreeShape 𝒜) : Prop := 1 ≤ σ.bound ∧ ∀ i j, σ.parent i = some j → j < i ∧ σ.chartIndex i = σ.chartIndex j
abbrev BubbleTreeShape.ParameterSpace (σ : BubbleTreeShape 𝒜) (r s : ℕ) : Type := (Fin 𝒜.numCharts → RealFourSpace × GaugeGroup r s) × (Fin σ.numNodes → BubbleParameters r s)
def BubbleTreeShape.parameterMeasure (σ : BubbleTreeShape 𝒜) (H : InvariantProbabilityMeasures r s) : Measure (σ.ParameterSpace r s) :=
  (Measure.pi fun _ => volume.prod H.gaugeGroupMeasure).prod
    (Measure.pi fun _ => volume.prod ((volume.restrict (Ioi 0)).prod (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure)))
inductive FrameInvariantCoordinate (σ : BubbleTreeShape 𝒜) (r s : ℕ) (V : Type) : Type
  | chartPairing (a : Fin 𝒜.numCharts) (φ : RealFourSpace × RealFourSpace → ℝ) (ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ)
  | vertexPairing (i : Fin σ.numNodes) (φ : RealFourSpace × RealFourSpace → ℝ) (ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ)
  | baseCoord (a : Fin 𝒜.numCharts) (m : Fin 4)
  | transition (a b : Fin 𝒜.numCharts) (φ : RealFourSpace → ℝ) (ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ)
  | fieldPairing (a : Fin 𝒜.numCharts) (φ : RealFourSpace → ℝ) (v : V)
  | scaleRatio (i : Fin σ.numNodes)
  | position (i : Fin σ.numNodes) (m : Fin 4)
  | gluingPairing (i : Fin σ.numNodes) (φ : RealFourSpace → ℝ) (ℓ : GaugeAmbientAlgebra r s →L[ℝ] ℝ)
def IsContinuousTestFunction {E : Type} [TopologicalSpace E] (φ : E → ℝ) : Prop := Continuous φ ∧ HasCompactSupport φ
def IsSmoothTestFunction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : E → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ
def FrameInvariantCoordinate.IsAdmissible {σ : BubbleTreeShape 𝒜} : FrameInvariantCoordinate σ r s V → Prop
  | .chartPairing _ φ _ | .vertexPairing _ φ _ => IsSmoothTestFunction φ
  | .transition a b φ _ => IsSmoothTestFunction φ ∧ tsupport φ ⊆ 𝒜.overlap a b
  | .fieldPairing _ φ _ => IsSmoothTestFunction φ
  | .gluingPairing _ φ _ => IsSmoothTestFunction φ ∧ tsupport φ ⊆ annulus 0 1 2
  | _ => True
inductive LinearCoordinate (σ : BubbleTreeShape 𝒜) (V : Type) (N : ℕ) : Type
  | chartPairing (a : Fin 𝒜.numCharts) (φ : RealFourSpace → ℝ) (v : V)
  | vertexPairing (i : Fin σ.numNodes) (φ : RealFourSpace → ℝ) (v : V)
  | fstCoord (j : Fin N)
  | sndCoord (j : Fin N)
def LinearCoordinate.IsAdmissible {σ : BubbleTreeShape 𝒜} {N : ℕ} : LinearCoordinate σ V N → Prop
  | .chartPairing _ φ _ | .vertexPairing _ φ _ => IsSmoothTestFunction φ
  | _ => True

namespace BubbleTree
variable {B : LiftedPrincipalBundle P 𝒜} {N k : ℕ} (T : BubbleTree B N k) (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜)
def descendantEnergy (c : Fin T.numVertices) : ℝ := by
  classical exact ∑ w, if Relation.ReflTransGen (fun a b => T.parent a = some b) w c then (T.bubble w).energy else 0
def chartTransition (a : Fin 𝒜.numCharts) (v : Fin T.numVertices) : SpinGaugeMonoid r s := T.bundle.1.liftedTransition (T.chartIndex v) a (𝒜.chart (T.chartIndex v) (T.basePoint v))
open Classical in
def localModel (a : Fin 𝒜.numCharts) : Option (Fin T.numVertices) → ChartPotentialData r s V k
  | none =>
    { potential := coordinatePotential ((M T.configuration.time).frame a) (T.configuration.configuration.potential a), frame := (M T.configuration.time).frame a, innerCutoff := C.innerCutoff a, outerCutoff := C.outerCutoff a
      energyFunctional := fun φ => (∫ u, φ u * (C.outerCutoff a u * antiSelfDualEnergyDensity ((M T.configuration.time).frame a) (T.configuration.configuration.potential a) u * ((M T.configuration.time).frame a).volumeDensity u)) +
        ∑ c, if T.parent c = none ∧ T.basePoint c ∈ (𝒜.chart a).source then
          T.descendantEnergy c * (C.outerCutoff a (𝒜.chart a (T.basePoint c)) * φ (𝒜.chart a (T.basePoint c))) else 0
      localSections := fun i => (T.baseComponent i).1 a }
  | some v =>
    { potential := (T.bubble v).potential
      frame := fun _ => leftRightMulCLM ((T.spinFrame v).1 * (T.chartTransition a v).1) ((T.spinFrame v).2 * (T.chartTransition a v).2.1)
      innerCutoff := fun _ => if T.basePoint v ∈ (𝒜.chart a).source then C.innerCutoff a (𝒜.chart a (T.basePoint v)) else 0
      outerCutoff := fun _ => 1
      energyFunctional := fun φ => (∫ u, φ u * (T.bubble v).energyDensity u) + ∑ c, if T.parent c = some v then T.descendantEnergy c * φ (T.attachingPoint c) else 0
      localSections := fun i y => P.quaternionMul (star ((T.spinFrame v).2 * (T.chartTransition a v).2.1)) (T.bubbleComponent i v y) }
def attachingPointInChart (a : Fin 𝒜.numCharts) (v : Fin T.numVertices) : RealFourSpace := if T.parent v = none then 𝒜.chart a (T.basePoint v) else T.attachingPoint v
def gaugeIdentificationInChart (a : Fin 𝒜.numCharts) (v : Fin T.numVertices) : GaugeAmbientAlgebra r s := if T.parent v = none then star (T.chartTransition a v).2.2 * T.gaugeIdentification v else T.gaugeIdentification v

variable (σ : BubbleTreeShape 𝒜) (as : Fin σ.numNodes → Option (Fin T.numVertices)) (θ : σ.ParameterSpace r s)
def parentVertex (i : Fin σ.numNodes) : Option (Fin T.numVertices) := (σ.parent i).bind as
def parentBasePoint (i : Fin σ.numNodes) : RealFourSpace := ((σ.parent i).map fun j => (θ.2 j).1).getD (θ.1 (σ.chartIndex i)).1
def parentFrame (i : Fin σ.numNodes) : GaugeGroup r s := ((σ.parent i).map fun j => (θ.2 j).2.2.2).getD (θ.1 (σ.chartIndex i)).2
def parentScale (i : Fin σ.numNodes) : ℝ := ((σ.parent i).map fun j => (θ.2 j).2.1).getD 1
def parentInverseChart (i : Fin σ.numNodes) (u : RealFourSpace) : RealFourSpace := ((σ.parent i).map fun j =>
  ((T.localModel M C (σ.chartIndex i) (as j)).linearPart (θ.2 j)).inverse (u - (θ.2 j).1)).getD u
def neckCrossingVertex (i : Fin σ.numNodes) : Option (Fin T.numVertices) := if as i = T.parentVertex σ as i then none else as i
def IsParentCompatible : Prop := ∀ i, as i = T.parentVertex σ as i ∨ ∃ c, as i = some c ∧ T.parent c = T.parentVertex σ as i
def scaleRatio (i : Fin σ.numNodes) : ℝ := if as i = T.parentVertex σ as i then (θ.2 i).2.1 / parentScale σ θ i else 0
def footPoint (i : Fin σ.numNodes) : RealFourSpace := ((T.neckCrossingVertex σ as i).map (T.attachingPointInChart (σ.chartIndex i))).getD (θ.2 i).1
def neckEnergy (i : Fin σ.numNodes) : ℝ :=
  (T.localModel M C (σ.chartIndex i) (T.parentVertex σ as i)).localMass (T.footPoint σ as θ i) (parentScale σ θ i / σ.bound) -
    (T.localModel M C (σ.chartIndex i) (as i)).localMass (θ.2 i).1 (σ.bound * (θ.2 i).2.1)
def neckGaugeTransition (i : Fin σ.numNodes) (z : RealFourSpace) : GaugeAmbientAlgebra r s :=
  let Λ := T.localModel M C (σ.chartIndex i) (as i)
  let Λp := T.localModel M C (σ.chartIndex i) (T.parentVertex σ as i)
  match T.neckCrossingVertex σ as i with
  | none =>
    let u := Λ.affineChart (θ.2 i) (√(parentScale σ θ i / (θ.2 i).2.1) • z)
    Λ.outerCutoff u • (star (Λ.radialGauge (θ.2 i).1 (θ.2 i).2.2.2 u) * Λ.radialGauge (parentBasePoint σ θ i) (parentFrame σ θ i) u)
  | some c => star (θ.2 i).2.2.2.1 *
      (T.bubble c).transportFromInfinity (θ.2 i).1 (‖z‖⁻¹ • Λ.frame 0 (leftRightMulCLM ((θ.2 i).2.2.1.1.1 0) 1 z)) * star (T.gaugeIdentificationInChart (σ.chartIndex i) c) *
      Λp.radialGauge (parentBasePoint σ θ i) (parentFrame σ θ i) (T.attachingPointInChart (σ.chartIndex i) c)
def evalCoordinate : FrameInvariantCoordinate σ r s V → ℝ
  | .chartPairing a φ ℓ => (T.localModel M C a none).holonomyPairing (θ.1 a).1 (θ.1 a).2 id φ ℓ
  | .vertexPairing i φ ℓ => let Λ := T.localModel M C (σ.chartIndex i) (as i); Λ.holonomyPairing (θ.2 i).1 (θ.2 i).2.2.2 (Λ.affineChart (θ.2 i)) φ ℓ
  | .baseCoord a m => (θ.1 a).1 m
  | .transition a b φ ℓ => ∫ u, φ u * ℓ (star ((T.localModel M C a none).radialGauge (θ.1 a).1 (θ.1 a).2 u) *
      SpinGaugeMonoid.gaugePart (T.bundle.1.liftedTransition a b) u * (T.localModel M C b none).radialGauge (θ.1 b).1 (θ.1 b).2 (𝒜.transition a b u))
  | .fieldPairing a φ v => (T.localModel M C a none).sectionPairing P (θ.1 a).1 (θ.1 a).2 id 1 (T.configuration.configuration.matterField a) φ v
  | .scaleRatio i => T.scaleRatio σ as θ i
  | .position i m => T.parentInverseChart M C σ as θ i (T.footPoint σ as θ i) m
  | .gluingPairing i φ ℓ => ∫ z, φ z * ℓ (T.neckGaugeTransition M C σ as θ i z)
def evalSampleFunctional (j : Fin k) : LinearCoordinate σ V N → ℝ
  | .chartPairing a φ v => let Λ := T.localModel M C a none; Λ.sectionPairing P (θ.1 a).1 (θ.1 a).2 id 1 (Λ.localSections j) φ v
  | .vertexPairing i φ v => let Λ := T.localModel M C (σ.chartIndex i) (as i)
      Λ.sectionPairing P (θ.2 i).1 (θ.2 i).2.2.2 (Λ.affineChart (θ.2 i)) ((θ.2 i).2.1 ^ 2) (Λ.localSections j) φ v
  | .fstCoord m => (T.baseComponent j).2.1 m
  | .sndCoord m => (T.baseComponent j).2.2 m
open Classical in
def weightDensity (ε₀ : ℝ) : ℝ := if T.IsParentCompatible σ as then
  (∏ a, if (∃ x, x ∈ 𝒜.chartTarget a) then C.innerCutoff a (θ.1 a).1 else unitBallBump (θ.1 a).1) * ∏ i,
    let Λ := T.localModel M C (σ.chartIndex i) (as i)
    Λ.innerCutoff (θ.2 i).1 * (Λ.frame.volumeDensity (θ.2 i).1 / (θ.2 i).2.1 ^ 5) *
      (1 - smoothStepDown 1 2 (σ.bound * Λ.energySpread (θ.2 i).1 (θ.2 i).2.1)) * smoothStepDown (1 / 4) (1 / 2) (T.scaleRatio σ as θ i) *
      unitBallBump (σ.bound⁻¹ • T.parentInverseChart M C σ as θ i (T.footPoint σ as θ i)) * smoothStepDown (ε₀ / 4) (ε₀ / 2) (T.neckEnergy M C σ as θ i)
  else 0
end BubbleTree

structure MomentFunctionalIndex (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) (N : ℕ) where
  shape : BubbleTreeShape 𝒜
  numCoordinates : ℕ
  coordinate : Fin numCoordinates → FrameInvariantCoordinate shape r s V
  testFunction : StandardInnerSpace numCoordinates → ℝ
  numSampleFunctionals : ℕ
  sampleFunctional : Fin numSampleFunctionals → LinearCoordinate shape V N
  momentOrder : ℕ
  well_formed : shape.IsAdmissible ∧ (∀ j, (coordinate j).IsAdmissible) ∧ IsSmoothTestFunction testFunction ∧ (∀ x, 0 ≤ testFunction x) ∧ ∀ l, (sampleFunctional l).IsAdmissible
namespace BubbleTree
variable {B : LiftedPrincipalBundle P 𝒜} {N k : ℕ} (T : BubbleTree B N k) (M : ℝ → CompatibleMetric B) (C : ChartCutoffs 𝒜) (H : InvariantProbabilityMeasures r s) (ε₀ : ℝ)
  (α : MomentFunctionalIndex 𝒜 r s V N)
def weight (as : Fin α.shape.numNodes → Option (Fin T.numVertices)) (θ : α.shape.ParameterSpace r s) : ℝ :=
  T.weightDensity M C α.shape as θ ε₀ * α.testFunction (WithLp.toLp 2 fun j => T.evalCoordinate M C α.shape as θ (α.coordinate j))
def samples (as : Fin α.shape.numNodes → Option (Fin T.numVertices)) (θ : α.shape.ParameterSpace r s) : FrameSamples k α.numSampleFunctionals :=
  WithLp.toLp 2 fun q => T.evalSampleFunctional M C α.shape as θ q.1 (α.sampleFunctional q.2)
def momentFunctional : MomentSpaceUpToOrder k α.numSampleFunctionals α.momentOrder :=
  ∑ as, ∫ θ, T.weight M C ε₀ α as θ • FrameSamples.moments α.momentOrder (T.samples M C α as θ) ∂(α.shape.parameterMeasure H)
end BubbleTree
def BubbleTree.ofStabilizedConfiguration {B : LiftedPrincipalBundle P 𝒜} {N k : ℕ} (B' : B.EquivalentOffFinite) (z : StabilizedConfiguration 𝒜 r s V N) (χ : Fin k → ThickenedTargetSpace 𝒜 V N) : BubbleTree B N k :=
  ⟨B', z, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, χ,
    fun _ => Fin.elim0⟩

end MonopoleEquations
