import MonopoleEquations.BubbleTreeModels.StandingHypotheses
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def IsSegmentParallelTransport (A : GaugePotential r s) (x y : RealFourSpace) (T : ℝ → GaugeAmbientAlgebra r s) : Prop := T 0 = 1 ∧ ∀ σ ∈ Icc (0 : ℝ) 1,
  HasDerivWithinAt T (-(InfinitesimalGaugeAlgebra.toGaugeAlgebra (∑ m, (y - x) m • A (x + σ • (y - x)) m)) * T σ) (Icc 0 1) σ
def segmentParallelTransport (A : GaugePotential r s) (x y : RealFourSpace) : GaugeAmbientAlgebra r s := Classical.epsilon (IsSegmentParallelTransport A x y) 1
def antiSelfDualEnergyDensity (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) : ℝ := ‖antiSelfDualFieldStrength e A x‖ ^ 2

structure TwoChartConnection (r s : ℕ) where
  clutchingMap : RealFourSpace → GaugeAmbientAlgebra r s
  potential : GaugePotential r s
  potentialAtInfinity : GaugePotential r s
namespace TwoChartConnection
variable (v : TwoChartConnection r s) (P : QuaternionicRepresentation r s V)
structure IsSmoothAntiSelfDual : Prop where
  isClutchingMap : IsClutchingMap v.clutchingMap
  contDiff_potential : ContDiff ℝ ∞ v.potential
  contDiff_potentialAtInfinity : ContDiff ℝ ∞ v.potentialAtInfinity
  potential_eq_gaugeTransform_pullback_of_ne_zero : ∀ y, y ≠ 0 → v.potential y = gaugeTransform Frame.flat v.clutchingMap (pullbackPotential v.potentialAtInfinity quaternionNegInv (fderiv ℝ quaternionNegInv)) y
  selfDualFieldStrength_eq_zero : ∀ y, selfDualFieldStrength Frame.flat v.potential y = 0
def energyDensity : RealFourSpace → ℝ := antiSelfDualEnergyDensity Frame.flat v.potential
def energy : ℝ := ∫ y, v.energyDensity y
def chiralAdjointL2Kernel : Set (RealFourSpace → V) := {ψ | ContDiff ℝ ∞ ψ ∧ (∀ y, P.chiralOperatorAdjoint Frame.flat v.potential ψ y = 0) ∧
  Integrable fun y => ‖ψ y‖ ^ 2}
def codiffSelfDualL2Kernel : Set (RealFourSpace → CotangentTensor (InfinitesimalGaugeAlgebra r s)) := {α | ContDiff ℝ ∞ α ∧
  (∀ y, codiffSelfDualOperator Frame.flat (adjointConnection v.potential) α y = 0) ∧ Integrable fun y => ‖α y‖ ^ 2}
def codiffSelfDualKernelDim : ℕ := Module.finrank ℝ (Submodule.span ℝ v.codiffSelfDualL2Kernel)
def transportFromInfinity (Y θ : RealFourSpace) : GaugeAmbientAlgebra r s := limUnder atTop fun R : ℝ => segmentParallelTransport v.potential (Y + R • θ) Y * v.clutchingMap (Y + R • θ)
def framedAntiSelfDualFieldStrength (y : RealFourSpace) : SelfDualTensor (InfinitesimalGaugeAlgebra r s) := selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction (star (v.transportFromInfinity y (‖y‖⁻¹ • y)))) (antiSelfDualFieldStrength Frame.flat v.potential y)
end TwoChartConnection

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

structure BubbleTree (B : LiftedPrincipalBundle P 𝒜) (N k : ℕ) where
  bundle : B.EquivalentOffFinite
  configuration : StabilizedConfiguration 𝒜 r s V N
  numVertices : ℕ
  parent : Fin numVertices → Option (Fin numVertices)
  basePoint : Fin numVertices → X
  chartIndex : Fin numVertices → Fin 𝒜.numCharts
  spinFrame : Fin numVertices → ℍ × ℍ
  attachingPoint : Fin numVertices → RealFourSpace
  bubble : Fin numVertices → TwoChartConnection r s
  gaugeIdentification : Fin numVertices → GaugeAmbientAlgebra r s
  baseComponent : Fin k → ThickenedTargetSpace 𝒜 V N
  bubbleComponent : Fin k → Fin numVertices → RealFourSpace → V

namespace BubbleTree
variable {B : LiftedPrincipalBundle P 𝒜} {p : ThickeningChoice 𝒜 r s V} {k : ℕ} (T : BubbleTree B p.numWords k)
def DescendsFrom (w v : Fin T.numVertices) : Prop := Relation.ReflTransGen (fun a b => T.parent a = some b) w v
open Classical in
def subtreeEnergy (v : Fin T.numVertices) : ℝ := ∑ w, if T.DescendsFrom w v then (T.bubble w).energy else 0
def componentInner [MeasurableSpace X] (M : ℝ → CompatibleMetric B) (i j : Fin k) : ℝ :=
  ThickeningChoice.spinorParameterInner (T.bundle.metric M T.configuration.time) (T.baseComponent i) (T.baseComponent j) + ∑ v, ∫ y, ⟪T.bubbleComponent i v y, T.bubbleComponent j v y⟫
def stabilizedSectionCoords [MeasurableSpace X] (M : ℝ → CompatibleMetric B) : StandardInnerSpace k :=
  WithLp.toLp 2 fun i => ThickeningChoice.spinorParameterInner (T.bundle.metric M T.configuration.time) (T.configuration.stabilizedSection (T.bundle.metric M)) (T.baseComponent i)
structure IsAdmissible [MeasurableSpace X] (𝒟 : DeformationPath B) (ε₀ : ℝ) : Prop where
  isSolution : T.configuration.IsSolution (T.bundle.metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation
  parent_lt_and_basePoint_eq : ∀ v u, T.parent v = some u → u < v ∧ T.basePoint v = T.basePoint u ∧ T.chartIndex v = T.chartIndex u ∧ (T.spinFrame v).2 = (T.spinFrame u).2
  basePoint_mem_chart_source : ∀ v, T.basePoint v ∈ (𝒜.chart (T.chartIndex v)).source ∧ (T.parent v = none → T.attachingPoint v = 𝒜.chart (T.chartIndex v) (T.basePoint v))
  norm_spinFrame_eq_one_and_unitary : ∀ v, ‖(T.spinFrame v).1‖ = 1 ∧ ‖(T.spinFrame v).2‖ = 1 ∧ T.gaugeIdentification v ∈ unitary (GaugeAmbientAlgebra r s)
  siblings_separated : ∀ v w, v ≠ w → T.parent v = T.parent w →
    (T.parent v = none → T.basePoint v ≠ T.basePoint w) ∧ (T.parent v ≠ none → T.attachingPoint v ≠ T.attachingPoint w)
  bubble_isInstanton : ∀ v, (T.bubble v).IsSmoothAntiSelfDual
  le_energy_or_flat_with_two_children : ∀ v, ε₀ ≤ (T.bubble v).energy ∨ ((∀ y, (T.bubble v).energyDensity y = 0) ∧
    ∃ c c', c ≠ c' ∧ T.parent c = some v ∧ T.parent c' = some v)
  component_mem : ∀ i, T.baseComponent i ∈ p.chiralAdjointSolutionSet (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration ∧ ∀ v, T.bubbleComponent i v ∈ (T.bubble v).chiralAdjointL2Kernel P
  componentInner_eq_ite : ∀ i j, T.componentInner 𝒟.metric i j = if i = j then 1 else 0
  exists_eq_sum_components : ∀ ξ ∈ p.chiralAdjointSolutionSet (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration, ∀ ψ : Fin T.numVertices → RealFourSpace → V, (∀ v, ψ v ∈ (T.bubble v).chiralAdjointL2Kernel P) →
    ∃ c : Fin k → ℝ, ξ = ∑ i, c i • T.baseComponent i ∧ ∀ v, ψ v = ∑ i, c i • T.bubbleComponent i v
structure IsNormalized : Prop where
  spinFrame_snd_eq_one : ∀ v, (T.spinFrame v).2 = 1
  centered_and_scaled_of_energy_pos : ∀ v, 0 < (T.bubble v).energy → (∫ y, (T.bubble v).energyDensity y • y) = 0 ∧
    (∫ y, (T.bubble v).energyDensity y * ‖y‖ ^ 2) = (T.bubble v).energy
  exists_two_children_of_mass_eq_zero : ∀ v, (T.bubble v).energy = 0 → ∃ c c', T.parent c = some v ∧ T.parent c' = some v ∧ T.attachingPoint c = 0 ∧
    T.attachingPoint c' = EuclideanSpace.single 0 1
def changeCharts (ch' : Fin T.numVertices → Fin 𝒜.numCharts) : BubbleTree B p.numWords k :=
  let κ : Fin T.numVertices → SpinGaugeMonoid r s := fun v => T.bundle.1.liftedTransition (T.chartIndex v) (ch' v) (𝒜.chart (T.chartIndex v) (T.basePoint v))
  { T with
    chartIndex := ch'
    spinFrame := fun v => ((T.spinFrame v).1 * (κ v).1, (T.spinFrame v).2 * (κ v).2.1)
    attachingPoint := fun v => if T.parent v = none then 𝒜.chart (ch' v) (T.basePoint v) else T.attachingPoint v
    gaugeIdentification := fun v => if T.parent v = none then star (κ v).2.2 * T.gaugeIdentification v else T.gaugeIdentification v }
def IsChartAssignment (ch' : Fin T.numVertices → Fin 𝒜.numCharts) : Prop :=
  ∀ v, T.basePoint v ∈ (𝒜.chart (ch' v)).source ∧ ∀ u, T.parent v = some u → ch' v = ch' u
def childAttachPoints (v : Fin T.numVertices) : Set RealFourSpace := T.attachingPoint '' {c | T.parent c = some v}
end BubbleTree

def rescalingMap (e : Frame) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) (y : RealFourSpace) : RealFourSpace :=
  z + lam • e z (leftRightMulCLM (star pq.1) (star pq.2) y)
def rescaledPotential (e : Frame) (A : GaugePotential r s) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) : GaugePotential r s := fun y =>
  lam • pullbackPotential A (rescalingMap e z lam pq) (fun _ => leftRightMulCLM (star pq.1) (star pq.2)) y
def rescaledFrame (e : Frame) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) : Frame := fun y =>
  (e z ∘L leftRightMulCLM (star pq.1) (star pq.2)).inverse ∘L e (rescalingMap e z lam pq y) ∘L leftRightMulCLM (star pq.1) (star pq.2)

structure TendstoBubbleTree [MeasurableSpace X] {ι : Type} (l : Filter ι) {B : LiftedPrincipalBundle P 𝒜} (hB : GaugeEquivalentOffFinite B B)
    (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V) {k : ℕ} (z : ι → StabilizedConfiguration 𝒜 r s V p.numWords) (χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords)
    (T : BubbleTree B p.numWords k) (S : Finset X) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ)
    (zv : Fin T.numVertices → ι → RealFourSpace) (lam : Fin T.numVertices → ι → ℝ) (gv : Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s) : Prop where
  tendsto_base : TendstoModGaugeOffFinite l 𝒟.metric (fun _ => ⟨B, hB⟩) (fun n => (z n).time) (fun n => (z n).configuration) T.bundle T.configuration.time T.configuration.configuration S g
  energy_atoms : EnergyConcentration l 𝒟.metric (fun n => (z n).time) (fun n => (z n).configuration) T.configuration.time T.configuration.configuration S m
  mem_iff_exists_vertex : ∀ x, x ∈ S ↔ ∃ v, T.basePoint v = x
  scale_pos_and_tendsto : ∀ v, (∀ n, 0 < lam v n) ∧ Tendsto (lam v) l (𝓝 0) ∧
    Tendsto (zv v) l (𝓝 (𝒜.chart (T.chartIndex v) (T.basePoint v)))
  child_scale_and_centre : ∀ v u, T.parent v = some u → Tendsto (fun n => lam v n / lam u n) l (𝓝 0) ∧
    ∃ y : ι → RealFourSpace, Tendsto y l (𝓝 (T.attachingPoint v)) ∧
      ∀ᶠ n in l, zv v n = rescalingMap ((𝒟.metric (z n).time).frame (T.chartIndex v)) (zv u n) (lam u n) (T.spinFrame u) (y n)
  gauge_unitNear : ∀ v, EventuallyUnitaryLocally l (gv v) (T.childAttachPoints v)ᶜ
  tendsto_rescaled_potential : ∀ v, TendstoSmoothLocally l (T.childAttachPoints v)ᶜ (fun n =>
    gaugeTransform (rescaledFrame ((𝒟.metric (z n).time).frame (T.chartIndex v)) (zv v n) (lam v n) (T.spinFrame v)) (gv v n)
      (rescaledPotential ((𝒟.metric (z n).time).frame (T.chartIndex v)) ((z n).configuration.potential (T.chartIndex v)) (zv v n) (lam v n) (T.spinFrame v))) (T.bubble v).potential
  tendsto_rescaled_energy : ∀ v (φ : RealFourSpace → ℝ), Continuous φ → HasCompactSupport φ → Tendsto (fun n => ∫ y, φ y *
    (lam v n ^ 4 * antiSelfDualEnergyDensity ((𝒟.metric (z n).time).frame (T.chartIndex v)) ((z n).configuration.potential (T.chartIndex v))
      (rescalingMap ((𝒟.metric (z n).time).frame (T.chartIndex v)) (zv v n) (lam v n) (T.spinFrame v) y))) l
    (𝓝 ((∫ y, φ y * (T.bubble v).energyDensity y) + ∑ c, if T.parent c = some v then T.subtreeEnergy c * φ (T.attachingPoint c) else 0))
  root_energy_eq_sum_multiplicities : ∀ v, T.parent v = none → T.subtreeEnergy v = ∑ f, 8 * Real.pi ^ 2 * m (T.basePoint v) f
  exists_single_atom_of_far : ∀ (l' : Ultrafilter ι), (l' : Filter ι) ≤ l → ∀ (a : Fin 𝒜.numCharts) (y : ι → RealFourSpace) (μ : ι → ℝ) (y₀ : RealFourSpace),
    y₀ ∈ 𝒜.chartTarget a → Tendsto y l' (𝓝 y₀) → (∀ n, 0 < μ n) → Tendsto μ l' (𝓝 0) →
    (∀ v, (𝒜.chart a).symm y₀ = T.basePoint v → Tendsto (fun n => |Real.log (μ n / lam v n)| +
      ‖𝒜.transition a (T.chartIndex v) (y n) - zv v n‖ / lam v n) l' atTop) →
    ∃ (c : ℝ) (w : RealFourSpace), ∀ φ : RealFourSpace → ℝ, Continuous φ → HasCompactSupport φ → Tendsto (fun n => ∫ u, φ u *
      (μ n ^ 4 * antiSelfDualEnergyDensity ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a)
        (rescalingMap ((𝒟.metric (z n).time).frame a) (y n) (μ n) (1, 1) u))) l' (𝓝 (c * φ w))
  tendsto_base_sections : ∀ i, TendstoSectionsModGauge l S g (fun h w => P.groupAction h w) (fun n => (χ n i).1) (T.baseComponent i).1 ∧
    Tendsto (fun n => (χ n i).2) l (𝓝 (T.baseComponent i).2)
  tendsto_bubble_sections : ∀ i v, TendstoSmoothLocally l (T.childAttachPoints v)ᶜ (fun n y => lam v n ^ 2 • P.groupAction (gv v n y)
    (P.quaternionMul (T.spinFrame v).2 ((χ n i).1 (T.chartIndex v) (rescalingMap ((𝒟.metric (z n).time).frame (T.chartIndex v)) (zv v n) (lam v n) (T.spinFrame v) y))))
    (T.bubbleComponent i v)
  tendsto_neck_transport : ∀ v u, T.parent v = some u → ∀ (Y Y' θ : ι → RealFourSpace) (μ : ι → ℝ) (Y₀ Y₀' θ₀ : RealFourSpace), ‖θ₀‖ = 1 →
    Tendsto Y l (𝓝 Y₀) → Tendsto Y' l (𝓝 Y₀') → Tendsto θ l (𝓝 θ₀) →
    Tendsto (fun n => μ n / lam v n) l atTop → Tendsto (fun n => μ n / lam u n) l (𝓝 0) →
    (∀ σ : ℝ, 0 ≤ σ → Y₀ + σ • θ₀ ∉ T.childAttachPoints v) → Y₀' ≠ T.attachingPoint v →
    (∀ w ∈ segment ℝ Y₀' (T.attachingPoint v), w ∈ T.childAttachPoints u → w = T.attachingPoint v) →
    (∀ σ : ℝ, 0 ≤ σ → leftRightMulCLM (star (T.spinFrame v).1) (star (T.spinFrame v).2) θ₀ +
      σ • leftRightMulCLM (star (T.spinFrame u).1) (star (T.spinFrame u).2) (Y₀' - T.attachingPoint v) ≠ 0) →
    Tendsto (fun n =>
      let e := (𝒟.metric (z n).time).frame (T.chartIndex v)
      let tendsto_rescaled_potential := coordinatePotential e ((z n).configuration.potential (T.chartIndex v))
      let y := rescalingMap e (zv v n) (lam v n) (T.spinFrame v) (Y n)
      let w := rescalingMap e y (μ n) (T.spinFrame v) (θ n)
      gv v n (Y n) * segmentParallelTransport tendsto_rescaled_potential w y * segmentParallelTransport tendsto_rescaled_potential (rescalingMap e (zv u n) (lam u n) (T.spinFrame u) (Y' n)) w * star (gv u n (Y' n)))
      l (𝓝 ((T.bubble v).transportFromInfinity Y₀ θ₀ * star (T.gaugeIdentification v) * segmentParallelTransport (T.bubble u).potential Y₀' (T.attachingPoint v)))
  tendsto_root_neck_transport : ∀ v, T.parent v = none → ∀ (Y Y' θ : ι → RealFourSpace) (μ : ι → ℝ) (Y₀ Y₀' θ₀ : RealFourSpace), ‖θ₀‖ = 1 →
    Tendsto Y l (𝓝 Y₀) → Tendsto Y' l (𝓝 Y₀') → Tendsto θ l (𝓝 θ₀) →
    Tendsto (fun n => μ n / lam v n) l atTop → Tendsto μ l (𝓝 0) →
    (∀ σ : ℝ, 0 ≤ σ → Y₀ + σ • θ₀ ∉ T.childAttachPoints v) → Y₀' ≠ T.attachingPoint v → Y₀' ∈ 𝒜.chartTarget (T.chartIndex v) →
    (∀ w ∈ segment ℝ Y₀' (T.attachingPoint v), (𝒜.chart (T.chartIndex v)).symm w ∈ S → w = T.attachingPoint v) →
    (∀ σ : ℝ, 0 ≤ σ → (𝒟.metric T.configuration.time).frame (T.chartIndex v) (T.attachingPoint v)
      (leftRightMulCLM (star (T.spinFrame v).1) (star (T.spinFrame v).2) θ₀) + σ • (Y₀' - T.attachingPoint v) ≠ 0) →
    Tendsto (fun n =>
      let e := (𝒟.metric (z n).time).frame (T.chartIndex v)
      let tendsto_rescaled_potential := coordinatePotential e ((z n).configuration.potential (T.chartIndex v))
      let y := rescalingMap e (zv v n) (lam v n) (T.spinFrame v) (Y n)
      let w := rescalingMap e y (μ n) (T.spinFrame v) (θ n)
      gv v n (Y n) * segmentParallelTransport tendsto_rescaled_potential w y * segmentParallelTransport tendsto_rescaled_potential (Y' n) w * star (g n (T.chartIndex v) (Y' n)))
      l (𝓝 ((T.bubble v).transportFromInfinity Y₀ θ₀ * star (T.gaugeIdentification v) *
        segmentParallelTransport (coordinatePotential ((𝒟.metric T.configuration.time).frame (T.chartIndex v)) (T.configuration.configuration.potential (T.chartIndex v))) Y₀' (T.attachingPoint v)))

end MonopoleEquations
