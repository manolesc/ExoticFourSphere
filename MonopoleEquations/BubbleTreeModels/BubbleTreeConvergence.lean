import MonopoleEquations.BubbleTreeModels.InvariantCoordinates
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

def TendstoIntegralOfContinuousConvergence : Prop := ∀ (ι Θ E : Type) [TopologicalSpace Θ] [T2Space Θ] [SecondCountableTopology Θ]
  [LocallyCompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] (μ : Measure Θ) [IsFiniteMeasureOnCompacts μ] (l : Ultrafilter ι) (K G : Set Θ)
  (f : ι → Θ → E) (f₀ : Θ → E) (C : ℝ), IsCompact K → IsOpen G → μ (K \ G) = 0 → ContinuousOn f₀ (K ∩ G) →
  (∀ᶠ n in (l : Filter ι), AEStronglyMeasurable (f n) (μ.restrict K) ∧ ∀ θ ∈ K, ‖f n θ‖ ≤ C) →
  (∀ (θ : ι → Θ) (θ₀ : Θ), θ₀ ∈ K ∩ G → (∀ n, θ n ∈ K) → Tendsto θ l (𝓝 θ₀) →
    Tendsto (fun n => f n (θ n)) l (𝓝 (f₀ θ₀))) →
  Tendsto (fun n => ∫ θ in K, f n θ ∂μ) l (𝓝 (∫ θ in K, f₀ θ ∂μ))

def SegmentParallelTransportProperties : Prop := ∀ r s : ℕ,
  (∀ (A A' : GaugePotential r s) (x y x' y' : RealFourSpace) (c : ℝ), ContinuousOn A (segment ℝ x y) →
    ContinuousOn A' (segment ℝ x' y') → (∀ σ ∈ Icc (0 : ℝ) 1,
      ‖∑ m, (y - x) m • A (x + σ • (y - x)) m - ∑ m, (y' - x') m • A' (x' + σ • (y' - x')) m‖ ≤ c) →
    ‖segmentParallelTransport A x y - segmentParallelTransport A' x' y'‖ ≤ 2 * c ∧ segmentParallelTransport A x y ∈ unitary (GaugeAmbientAlgebra r s)) ∧
  (∀ (A : GaugePotential r s) (b : RealFourSpace) (L : RealFourSpace →L[ℝ] RealFourSpace) (x y : RealFourSpace),
    segmentParallelTransport (pullbackPotential A (fun u => b + L u) fun _ => L) x y = segmentParallelTransport A (b + L x) (b + L y)) ∧
  (∀ (e : Frame) (A : GaugePotential r s) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) (y : RealFourSpace), ‖pq.1‖ = 1 → ‖pq.2‖ = 1 →
    (e z).IsInvertible → (e (rescalingMap e z lam pq y)).IsInvertible →
    coordinatePotential (rescaledFrame e z lam pq) (rescaledPotential e A z lam pq) y = pullbackPotential (coordinatePotential e A) (rescalingMap e z lam pq)
      (fun _ => lam • (e z ∘L leftRightMulCLM (star pq.1) (star pq.2))) y) ∧
  (∀ (ι : Type) (l : Filter ι) (O : Set RealFourSpace) (e : ι → Frame) (e' : Frame) (A : ι → GaugePotential r s) (A' : GaugePotential r s)
    (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (x y : ι → RealFourSpace) (x₀ y₀ : RealFourSpace), e'.IsSmoothOn O → TendstoSmoothLocally l O e e' →
    TendstoSmoothLocally l O (fun n => gaugeTransform (e n) (g n) (A n)) A' → EventuallyUnitaryLocally l g O → segment ℝ x₀ y₀ ⊆ O →
    Tendsto x l (𝓝 x₀) → Tendsto y l (𝓝 y₀) →
    Tendsto (fun n => g n (y n) * segmentParallelTransport (coordinatePotential (e n) (A n)) (x n) (y n) * star (g n (x n))) l
      (𝓝 (segmentParallelTransport (coordinatePotential e' A') x₀ y₀))) ∧
  (∀ (F : Set RealFourSpace), F.Finite → (∀ y ∉ F, IsOpen {u | Disjoint (segment ℝ y u) F} ∧
      volume {u | Disjoint (segment ℝ y u) F}ᶜ = 0) ∧
    IsOpen {w : RealFourSpace × RealFourSpace | Disjoint (segment ℝ w.1 w.2) F} ∧
    volume {w : RealFourSpace × RealFourSpace | Disjoint (segment ℝ w.1 w.2) F}ᶜ = 0)

structure TendstoBubbleTreeInAllCharts [MeasurableSpace X] {ι : Type} (l : Filter ι) {B : LiftedPrincipalBundle P 𝒜} (hB : GaugeEquivalentOffFinite B B)
    (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V) (ε₀ : ℝ) {k : ℕ} (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords)
    (χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords) (T : BubbleTree B p.numWords k) (S : Finset X) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s))
    (m : X → GaugeFactor r s → ℕ) (lam : Fin T.numVertices → ι → ℝ) (ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts)
    (zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace) (gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s) : Prop where
  threshold_pos : 0 < ε₀
  tree_isAdmissible : T.IsAdmissible 𝒟 ε₀
  eventually_trivialTree_isAdmissible : ∀ᶠ n in l, (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).IsAdmissible 𝒟 ε₀
  exists_eventually_matterField_bound : ∃ b, ∀ᶠ n in l, (z n).MatterFieldNormLt b
  chartChoice_spec : ∀ a, T.IsChartAssignment (ch a) ∧ ∀ v, T.basePoint v ∈ (𝒜.chart a).source → ch a v = a
  tendsto_changeCharts : ∀ a, TendstoBubbleTree l hB 𝒟 p z χ (T.changeCharts (ch a)) S g m (zv a) lam (gv a)

section
variable {ι : Type} (l : Filter ι) {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) {p : ThickeningChoice 𝒜 r s V} {k : ℕ}
  (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords) (T : BubbleTree B p.numWords k) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (lam : Fin T.numVertices → ι → ℝ)
  (ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts) (zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace)
  (gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s)
def TendstoBubbleParameters (a : Fin 𝒜.numCharts) (ξ : ι → BubbleParameters r s) (ξ₀ : BubbleParameters r s) : Option (Fin T.numVertices) → Prop
  | none => 0 < ξ₀.2.1 ∧ Tendsto (fun n => ((ξ n).1, (ξ n).2.1, (ξ n).2.2.1)) l (𝓝 (ξ₀.1, ξ₀.2.1, ξ₀.2.2.1)) ∧
      Tendsto (fun n => g n a (ξ n).1 * (ξ n).2.2.2.1) l (𝓝 ξ₀.2.2.2.1)
  | some v => T.basePoint v ∈ (𝒜.chart a).source ∧ 0 < ξ₀.2.1 ∧ ∃ Y : ι → RealFourSpace,
      (∀ᶠ n in l, (ξ n).1 = rescalingMap ((𝒟.metric (z n).time).frame a) (zv a v n) (lam v n) ((T.changeCharts (ch a)).spinFrame v) (Y n)) ∧
      Tendsto (fun n => (Y n, (ξ n).2.1 / lam v n, (ξ n).2.2.1)) l (𝓝 (ξ₀.1, ξ₀.2.1, ξ₀.2.2.1)) ∧
      Tendsto (fun n => gv a v n (Y n) * (ξ n).2.2.2.1) l (𝓝 ξ₀.2.2.2.1)
def TendstoShapeParameters (σ : BubbleTreeShape 𝒜) (as : Fin σ.numNodes → Option (Fin T.numVertices)) (θ : ι → σ.ParameterSpace r s) (θ₀ : σ.ParameterSpace r s) : Prop :=
  (∀ a, Tendsto (fun n => ((θ n).1 a).1) l (𝓝 (θ₀.1 a).1) ∧ ((θ₀.1 a).1 ∈ 𝒜.chartTarget a →
    Tendsto (fun n => g n a ((θ n).1 a).1 * ((θ n).1 a).2.1) l (𝓝 (θ₀.1 a).2.1))) ∧
  ∀ i, TendstoBubbleParameters l 𝒟 z T g lam ch zv gv (σ.chartIndex i) (fun n => (θ n).2 i) (θ₀.2 i) (as i)
def rescalingVolumeFactor (σ : BubbleTreeShape 𝒜) (as : Fin σ.numNodes → Option (Fin T.numVertices)) (n : ι) : ℝ :=
  ∏ i, ((as i).map fun v => lam v n ^ 5 * |((𝒟.metric (z n).time).frame (σ.chartIndex i) (zv (σ.chartIndex i) v n)).det|).getD 1
end
def BubbleTree.atoms {B : LiftedPrincipalBundle P 𝒜} {N k : ℕ} (T : BubbleTree B N k) (a : Fin 𝒜.numCharts) : Option (Fin T.numVertices) → Set RealFourSpace
  | none => {u | ∃ v, T.basePoint v ∈ (𝒜.chart a).source ∧ u = 𝒜.chart a (T.basePoint v)}
  | some v => T.attachingPoint '' {c | T.parent c = some v}
def BubbleTree.IsGenericParameter {B : LiftedPrincipalBundle P 𝒜} {N k : ℕ} (T : BubbleTree B N k) (σ : BubbleTreeShape 𝒜) (as : Fin σ.numNodes → Option (Fin T.numVertices))
    (θ : σ.ParameterSpace r s) : Prop :=
  (∀ a, (θ.1 a).1 ∉ T.atoms a none) ∧ (∀ i, (θ.2 i).1 ∉ T.atoms (σ.chartIndex i) (as i)) ∧
  ∀ i c, T.neckCrossingVertex σ as i = some c → ∀ w ∈ segment ℝ (BubbleTree.parentBasePoint σ θ i) (T.attachingPointInChart (σ.chartIndex i) c),
    w ∈ T.atoms (σ.chartIndex i) (T.parentVertex σ as i) → w = T.attachingPointInChart (σ.chartIndex i) c

def ContinuousWeightDensityOnTree : Prop := ForallDeformationPathWithSetup fun r s V _ _ _ _ _ _ _ 𝒜 B _ 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ε₀ : ℝ) (k : ℕ)
  (C : ChartCutoffs 𝒜) (T : BubbleTree B p.numWords k), 0 < ε₀ → T.IsAdmissible 𝒟 ε₀ → ∀ σ : BubbleTreeShape 𝒜, σ.IsAdmissible → ∀ as,
  (∃ K : Set (σ.ParameterSpace r s), IsCompact K ∧ (∀ θ ∈ K, ∀ i, 0 < (θ.2 i).2.1) ∧
    ∀ θ : σ.ParameterSpace r s, (∀ i, 0 < (θ.2 i).2.1) → T.weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 → θ ∈ K) ∧
  ContinuousOn (fun θ => T.weightDensity 𝒟.metric C σ as θ ε₀) {θ | ∀ i, 0 < (θ.2 i).2.1} ∧
  (∀ θ : σ.ParameterSpace r s, (∀ i, 0 < (θ.2 i).2.1) → 0 ≤ T.weightDensity 𝒟.metric C σ as θ ε₀) ∧
  ∀ θ₀ : σ.ParameterSpace r s, (∀ i, 0 < (θ₀.2 i).2.1) →
    θ₀ ∈ closure {θ : σ.ParameterSpace r s | (∀ i, 0 < (θ.2 i).2.1) ∧ T.weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0} →
    (∀ c : FrameInvariantCoordinate σ r s V, c.IsAdmissible → ContinuousAt (fun θ => T.evalCoordinate 𝒟.metric C σ as θ c) θ₀) ∧
    ∀ j (c : LinearCoordinate σ V p.numWords), c.IsAdmissible → ContinuousAt (fun θ => T.evalSampleFunctional 𝒟.metric C σ as θ j c) θ₀
def SampleFunctionalsBounded : Prop := ForallDeformationPathWithSetup fun r s V _ _ _ _ _ _ _ 𝒜 B _ 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (C : ChartCutoffs 𝒜)
  (σ : BubbleTreeShape 𝒜) (c : LinearCoordinate σ V p.numWords) (R : ℝ), c.IsAdmissible → ∃ b, ∀ (ε₀ : ℝ) (k : ℕ) (T : BubbleTree B p.numWords k),
  T.IsAdmissible 𝒟 ε₀ → |T.configuration.time| ≤ R →
  ∀ as (θ : σ.ParameterSpace r s) j, (∀ i, 0 < (θ.2 i).2.1) → T.weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 → |T.evalSampleFunctional 𝒟.metric C σ as θ j c| ≤ b
def TendstoEnergyMoments : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ε₀ : ℝ) (k : ℕ)
  (C : ChartCutoffs 𝒜) (ι : Type) (l : Ultrafilter ι) (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords) (χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords)
  (T : BubbleTree B p.numWords k) (S : Finset X) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ)
  (lam : Fin T.numVertices → ι → ℝ) (ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts) (zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace)
  (gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s),
  TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv →
  (∀ (a : Fin 𝒜.numCharts) (o : Option (Fin T.numVertices)) (ξ : ι → BubbleParameters r s) (ξ₀ : BubbleParameters r s)
  (φ : RealFourSpace → ℝ), IsContinuousTestFunction φ → (∀ᶠ n in (l : Filter ι), C.innerCutoff a (ξ n).1 ≠ 0) →
  (match o with
    | none => 0 < ξ₀.2.1 ∧ Tendsto (fun n => ((ξ n).1, (ξ n).2.1)) l (𝓝 (ξ₀.1, ξ₀.2.1))
    | some v => T.basePoint v ∈ (𝒜.chart a).source ∧ 0 < ξ₀.2.1 ∧ ∃ Y : ι → RealFourSpace, (∀ᶠ n in (l : Filter ι),
        (ξ n).1 = rescalingMap ((𝒟.metric (z n).time).frame a) (zv a v n) (lam v n) ((T.changeCharts (ch a)).spinFrame v) (Y n)) ∧
        Tendsto (fun n => (Y n, (ξ n).2.1 / lam v n)) l (𝓝 (ξ₀.1, ξ₀.2.1))) →
  Tendsto (fun n => let Λ := (BubbleTree.ofStabilizedConfiguration (⟨B, hB⟩ : LiftedPrincipalBundle.EquivalentOffFinite B) (z n) (χ n)).localModel 𝒟.metric C a none;
      Λ.energyFunctional fun u => φ (Λ.rescaledCoord (ξ n).1 (ξ n).2.1 u)) l
    (𝓝 (let Λ := T.localModel 𝒟.metric C a o; Λ.energyFunctional fun u => φ (Λ.rescaledCoord ξ₀.1 ξ₀.2.1 u))))
def TendstoWeightDensity : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ε₀ : ℝ) (k : ℕ)
  (C : ChartCutoffs 𝒜) (ι : Type) (l : Ultrafilter ι) (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords) (χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords)
  (T : BubbleTree B p.numWords k) (S : Finset X) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ)
  (lam : Fin T.numVertices → ι → ℝ) (ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts) (zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace)
  (gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s),
  TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv →
  (∀ σ : BubbleTreeShape 𝒜, σ.IsAdmissible → ∀ as (θ : ι → σ.ParameterSpace r s) (θ₀ : σ.ParameterSpace r s),
  TendstoShapeParameters l 𝒟 z T g lam ch zv gv σ as θ θ₀ →
  Tendsto (fun n => rescalingVolumeFactor 𝒟 z T lam zv σ as n *
      (BubbleTree.ofStabilizedConfiguration (⟨B, hB⟩ : LiftedPrincipalBundle.EquivalentOffFinite B) (z n) (χ n)).weightDensity 𝒟.metric C σ (fun _ => none) (θ n) ε₀) l
    (𝓝 (T.weightDensity 𝒟.metric C σ as θ₀ ε₀)))
def TendstoCoordinates : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ε₀ : ℝ) (k : ℕ)
  (C : ChartCutoffs 𝒜) (ι : Type) (l : Ultrafilter ι) (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords) (χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords)
  (T : BubbleTree B p.numWords k) (S : Finset X) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ)
  (lam : Fin T.numVertices → ι → ℝ) (ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts) (zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace)
  (gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s),
  TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv →
  (∀ σ : BubbleTreeShape 𝒜, σ.IsAdmissible → ∀ as (θ : ι → σ.ParameterSpace r s) (θ₀ : σ.ParameterSpace r s),
  TendstoShapeParameters l 𝒟 z T g lam ch zv gv σ as θ θ₀ → T.IsGenericParameter σ as θ₀ → T.weightDensity 𝒟.metric C σ as θ₀ ε₀ ≠ 0 →
  ∀ c : FrameInvariantCoordinate σ r s V, c.IsAdmissible → (∀ i φ ℓ, c ≠ .gluingPairing i φ ℓ) →
  Tendsto (fun n => (BubbleTree.ofStabilizedConfiguration (⟨B, hB⟩ : LiftedPrincipalBundle.EquivalentOffFinite B) (z n) (χ n)).evalCoordinate 𝒟.metric C σ (fun _ => none) (θ n) c) l
    (𝓝 (T.evalCoordinate 𝒟.metric C σ as θ₀ c)))
def TendstoLinkCoordinates : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ε₀ : ℝ) (k : ℕ)
  (C : ChartCutoffs 𝒜) (ι : Type) (l : Ultrafilter ι) (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords) (χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords)
  (T : BubbleTree B p.numWords k) (S : Finset X) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ)
  (lam : Fin T.numVertices → ι → ℝ) (ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts) (zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace)
  (gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s),
  TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv →
  (∀ σ : BubbleTreeShape 𝒜, σ.IsAdmissible → ∀ as (θ : ι → σ.ParameterSpace r s) (θ₀ : σ.ParameterSpace r s),
  TendstoShapeParameters l 𝒟 z T g lam ch zv gv σ as θ θ₀ → T.IsGenericParameter σ as θ₀ → T.weightDensity 𝒟.metric C σ as θ₀ ε₀ ≠ 0 →
  ∀ i φ ℓ, (FrameInvariantCoordinate.gluingPairing i φ ℓ : FrameInvariantCoordinate σ r s V).IsAdmissible →
  Tendsto (fun n => (BubbleTree.ofStabilizedConfiguration (⟨B, hB⟩ : LiftedPrincipalBundle.EquivalentOffFinite B) (z n) (χ n)).evalCoordinate 𝒟.metric C σ (fun _ => none) (θ n)
      (.gluingPairing i φ ℓ)) l
    (𝓝 (T.evalCoordinate 𝒟.metric C σ as θ₀ (.gluingPairing i φ ℓ))))
def TendstoSampleFunctionals : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ε₀ : ℝ) (k : ℕ)
  (C : ChartCutoffs 𝒜) (ι : Type) (l : Ultrafilter ι) (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords) (χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords)
  (T : BubbleTree B p.numWords k) (S : Finset X) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ)
  (lam : Fin T.numVertices → ι → ℝ) (ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts) (zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace)
  (gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s),
  TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv →
  (∀ σ : BubbleTreeShape 𝒜, σ.IsAdmissible → ∀ as (θ : ι → σ.ParameterSpace r s) (θ₀ : σ.ParameterSpace r s),
  TendstoShapeParameters l 𝒟 z T g lam ch zv gv σ as θ θ₀ → T.IsGenericParameter σ as θ₀ → T.weightDensity 𝒟.metric C σ as θ₀ ε₀ ≠ 0 →
  ∀ j (c : LinearCoordinate σ V p.numWords), c.IsAdmissible →
  Tendsto (fun n => (BubbleTree.ofStabilizedConfiguration (⟨B, hB⟩ : LiftedPrincipalBundle.EquivalentOffFinite B) (z n) (χ n)).evalSampleFunctional 𝒟.metric C σ (fun _ => none) (θ n) j c) l
    (𝓝 (T.evalSampleFunctional 𝒟.metric C σ as θ₀ j c)))
def SpreadEnergyTight : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ε₀ : ℝ) (k : ℕ)
  (C : ChartCutoffs 𝒜) (ι : Type) (l : Ultrafilter ι) (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords) (χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords)
  (T : BubbleTree B p.numWords k) (S : Finset X) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ)
  (lam : Fin T.numVertices → ι → ℝ) (ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts) (zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace)
  (gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s),
  TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv →
  (∀ (a : Fin 𝒜.numCharts) (δ : ℝ), 0 < δ → ∃ R : ℝ, 1 < R ∧ ∀ᶠ n in (l : Filter ι),
  ∀ (y : RealFourSpace) (μ : ℝ), 0 < μ → C.innerCutoff a y ≠ 0 →
    δ ≤ ((BubbleTree.ofStabilizedConfiguration (⟨B, hB⟩ : LiftedPrincipalBundle.EquivalentOffFinite B) (z n) (χ n)).localModel 𝒟.metric C a none).energySpread y μ →
    R⁻¹ ≤ μ ∨ ∃ v, T.basePoint v ∈ (𝒜.chart a).source ∧ μ / lam v n ∈ Icc R⁻¹ R ∧ ∃ Y ∈ closedBall (0 : RealFourSpace) R,
      y = rescalingMap ((𝒟.metric (z n).time).frame a) (zv a v n) (lam v n) ((T.changeCharts (ch a)).spinFrame v) Y)
def VertexRegionsEventuallyDisjoint : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ε₀ : ℝ) (k : ℕ)
  (C : ChartCutoffs 𝒜) (ι : Type) (l : Ultrafilter ι) (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords) (χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords)
  (T : BubbleTree B p.numWords k) (S : Finset X) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ)
  (lam : Fin T.numVertices → ι → ℝ) (ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts) (zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace)
  (gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s),
  TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv →
  (∀ (a : Fin 𝒜.numCharts) (R : ℝ) (v w : Fin T.numVertices), v ≠ w → T.basePoint v ∈ (𝒜.chart a).source →
  T.basePoint w ∈ (𝒜.chart a).source → ∀ᶠ n in (l : Filter ι), ∀ μ : ℝ, ∀ Y ∈ closedBall (0 : RealFourSpace) R,
  ∀ Y' ∈ closedBall (0 : RealFourSpace) R, μ / lam v n ∈ Icc R⁻¹ R → μ / lam w n ∈ Icc R⁻¹ R → 0 < R →
    rescalingMap ((𝒟.metric (z n).time).frame a) (zv a v n) (lam v n) ((T.changeCharts (ch a)).spinFrame v) Y ≠
      rescalingMap ((𝒟.metric (z n).time).frame a) (zv a w n) (lam w n) ((T.changeCharts (ch a)).spinFrame w) Y')
def TendstoMoments : Prop := ForallDeformationPathWithSetup fun r s V _ _ X _ _ _ P 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (ε₀ : ℝ) (k : ℕ)
  (C : ChartCutoffs 𝒜) (ι : Type) (l : Ultrafilter ι) (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords) (χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords)
  (T : BubbleTree B p.numWords k) (S : Finset X) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ)
  (lam : Fin T.numVertices → ι → ℝ) (ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts) (zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace)
  (gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s),
  TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv →
  (∀ (H : InvariantProbabilityMeasures r s) (α : MomentFunctionalIndex 𝒜 r s V p.numWords),
  Tendsto (fun n => (BubbleTree.ofStabilizedConfiguration (⟨B, hB⟩ : LiftedPrincipalBundle.EquivalentOffFinite B) (z n) (χ n)).momentFunctional 𝒟.metric C H ε₀ α) l
    (𝓝 (T.momentFunctional 𝒟.metric C H ε₀ α)))
def TendstoTreeOfConvergesWithoutBubbles : Prop := ForallDeformationPathWithSetup fun r s V _ _ _ _ _ _ _ 𝒜 B hB 𝒟 => ∀ (p : ThickeningChoice 𝒜 r s V) (k : ℕ) (ι : Type)
  (l : Ultrafilter ι) (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords) (χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords) (z₀ : StabilizedConfiguration 𝒜 r s V p.numWords)
  (χ₀ : Fin k → ThickenedTargetSpace 𝒜 V p.numWords), (∀ᶠ n in (l : Filter ι), (𝒟.metric (z n).time).IsSmoothConfiguration (z n).configuration) →
  TendstoModGaugeOffFinite l 𝒟.metric (fun _ => ⟨B, hB⟩) (fun n => (z n).time) (fun n => (z n).configuration) ⟨B, hB⟩ z₀.time z₀.configuration ∅ (fun _ _ _ => 1) →
  (∀ i, TendstoSectionsModGauge l ∅ (fun _ _ _ => (1 : GaugeAmbientAlgebra r s)) (fun _ w => w) (fun n => (χ n i).1) (χ₀ i).1 ∧
    Tendsto (fun n => (χ n i).2) l (𝓝 (χ₀ i).2)) →
  ∀ ch', TendstoBubbleTree l hB 𝒟 p z χ ((BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ z₀ χ₀).changeCharts ch') ∅ (fun _ _ _ => 1) (fun _ _ => 0)
    Fin.elim0 Fin.elim0 Fin.elim0

end MonopoleEquations
