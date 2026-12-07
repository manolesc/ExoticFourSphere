import MonopoleEquations.ConnectionsAndCurvature.SelfDualTensorsAndGaugeFields
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations

structure FiniteAtlas (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] where
  numCharts : ℕ
  chart : Fin numCharts → OpenPartialHomeomorph X RealFourSpace
  chart_mem_maximalAtlas : ∀ a, chart a ∈ IsManifold.maximalAtlas (𝓡 4) ∞ X
  exists_mem_chart_source : ∀ p, ∃ a, p ∈ (chart a).source

variable {X X' : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]
  [TopologicalSpace X'] [ChartedSpace RealFourSpace X']
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

namespace FiniteAtlas
variable (𝒜 : FiniteAtlas X)
def chartTarget (a : Fin 𝒜.numCharts) : Set RealFourSpace := (𝒜.chart a).target
def overlap (a b : Fin 𝒜.numCharts) : Set RealFourSpace := (𝒜.chart a).target ∩ (𝒜.chart a).symm ⁻¹' (𝒜.chart b).source
def transition (a b : Fin 𝒜.numCharts) : RealFourSpace → RealFourSpace := 𝒜.chart b ∘ (𝒜.chart a).symm
def chartIndex (p : X) : Fin 𝒜.numCharts := (𝒜.exists_mem_chart_source p).choose
abbrev LocalFamily (α : Type) : Type := Fin 𝒜.numCharts → RealFourSpace → α
def globalize {α : Type} (f : 𝒜.LocalFamily α) (p : X) : α := f (𝒜.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p)
def localize {α : Type} (f : X → α) : 𝒜.LocalFamily α := fun a => f ∘ (𝒜.chart a).symm
def IsCompatible {α : Type} (f : 𝒜.LocalFamily α) : Prop := ∀ a b, ∀ x ∈ 𝒜.overlap a b, f a x = f b (𝒜.transition a b x)
def IsSmooth {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : 𝒜.LocalFamily A) : Prop :=
  ∀ a, ContDiffOn ℝ ∞ (f a) (𝒜.chartTarget a)
def EqOnTargets {α : Type} (f g : 𝒜.LocalFamily α) : Prop := ∀ a, Set.EqOn (f a) (g a) (𝒜.chartTarget a)
def indicatorTarget {α : Type} [Zero α] (f : 𝒜.LocalFamily α) : 𝒜.LocalFamily α := fun a => (𝒜.chartTarget a).indicator (f a)
def disjointPiece (a : Fin 𝒜.numCharts) : Set X := (𝒜.chart a).source \ ⋃ b ∈ Set.Iio a, (𝒜.chart b).source
def mapOverlap (𝒜' : FiniteAtlas X') (f : X → X') (Ω : Set X) (a : Fin 𝒜.numCharts) (b : Fin 𝒜'.numCharts) : Set RealFourSpace :=
  (𝒜.chart a).target ∩ (𝒜.chart a).symm ⁻¹' (Ω ∩ f ⁻¹' (𝒜'.chart b).source)
def mapInCoords (𝒜' : FiniteAtlas X') (f : X → X') (a : Fin 𝒜.numCharts) (b : Fin 𝒜'.numCharts) : RealFourSpace → RealFourSpace :=
  𝒜'.chart b ∘ f ∘ (𝒜.chart a).symm
end FiniteAtlas

structure OrthonormalFrameMetric (𝒜 : FiniteAtlas X) where
  frame : Fin 𝒜.numCharts → Frame
  transitionRotation : Fin 𝒜.numCharts → Fin 𝒜.numCharts → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)
  frame_isSmoothOn : ∀ a, (frame a).IsSmoothOn (𝒜.chartTarget a)
  frame_isLocalIsometry : ∀ a b, (frame a).IsLocalIsometry (𝒜.overlap a b) (frame b) (𝒜.chartTarget b) (𝒜.transition a b) (transitionRotation a b)

namespace OrthonormalFrameMetric
variable {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜)
def frameVolumeMeasure [MeasurableSpace X] : Measure X :=
  ∑ a, Measure.map (𝒜.chart a).symm
    ((volume.restrict (𝒜.chartTarget a ∩ (𝒜.chart a).symm ⁻¹' 𝒜.disjointPiece a)).withDensity
      fun x => ENNReal.ofReal ((G.frame a).volumeDensity x))
def integral [MeasurableSpace X] (f : 𝒜.LocalFamily ℝ) : ℝ := ∫ p, 𝒜.globalize f p ∂G.frameVolumeMeasure
def metricInner (p : X) (v w : TangentSpace (𝓡 4) p) : ℝ :=
  ⟪(G.frame (𝒜.chartIndex p)).coframe (𝒜.chart (𝒜.chartIndex p) p) (mfderiv (𝓡 4) (𝓡 4) (𝒜.chart (𝒜.chartIndex p)) p v),
    (G.frame (𝒜.chartIndex p)).coframe (𝒜.chart (𝒜.chartIndex p) p) (mfderiv (𝓡 4) (𝓡 4) (𝒜.chart (𝒜.chartIndex p)) p w)⟫
def scalarCurvature : 𝒜.LocalFamily ℝ := fun a => (G.frame a).scalarCurvature
end OrthonormalFrameMetric

abbrev TransitionCocycle (𝒜 : FiniteAtlas X) (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] :=
  Fin 𝒜.numCharts → Fin 𝒜.numCharts → RealFourSpace → (W →L[ℝ] W)

namespace TransitionCocycle
variable {𝒜 : FiniteAtlas X} (κ : TransitionCocycle 𝒜 W)
structure IsOrthogonalCocycle : Prop where
  contDiffOn : ∀ a b, ContDiffOn ℝ ∞ (κ a b) (𝒜.overlap a b)
  norm_apply_eq : ∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ v, ‖κ a b x v‖ = ‖v‖
  apply_self_eq_one : ∀ a, ∀ x ∈ 𝒜.chartTarget a, κ a a x = 1
  mul_comp_eq : ∀ a b c, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.overlap a c, κ a b x * κ b c (𝒜.transition a b x) = κ a c x
def IsSection (u : 𝒜.LocalFamily W) : Prop := ∀ a b, ∀ x ∈ 𝒜.overlap a b, u a x = κ a b x (u b (𝒜.transition a b x))
def IsSmoothSection (u : 𝒜.LocalFamily W) : Prop := 𝒜.IsSmooth u ∧ κ.IsSection u
structure IsMetricConnection (G : OrthonormalFrameMetric 𝒜) (Γ : Fin 𝒜.numCharts → Connection W) : Prop where
  isMetricOn : ∀ a, (Γ a).IsMetricOn (𝒜.chartTarget a)
  isParallel_pullback : ∀ a b, IsParallel (G.frame a) (𝒜.overlap a b) ((Γ b).pullback (𝒜.transition a b) (G.transitionRotation a b)) (Γ a) (κ a b)
def trivial (𝒜 : FiniteAtlas X) (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] : TransitionCocycle 𝒜 W :=
  fun _ _ _ => 1
def cotangentTensor (G : OrthonormalFrameMetric 𝒜) : TransitionCocycle 𝒜 (CotangentTensor W) := fun a b x => pullbackTensorMap (G.transitionRotation a b x) (κ a b x)
def cotangentTensorPow (G : OrthonormalFrameMetric 𝒜) (k : ℕ) : TransitionCocycle 𝒜 (CotangentTensorPow k W) := fun a b x => iteratedTensorMap k (G.transitionRotation a b x) (κ a b x)
def orthogonalSum (κ' : TransitionCocycle 𝒜 W') : TransitionCocycle 𝒜 (OrthogonalSum W W') := fun a b x =>
  orthogonalSumProd (κ a b x ∘L orthogonalSumFst W W') (κ' a b x ∘L orthogonalSumSnd W W')
end TransitionCocycle

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure LiftedPrincipalBundle (P : QuaternionicRepresentation r s V) (𝒜 : FiniteAtlas X) where
  liftedTransition : Fin 𝒜.numCharts → Fin 𝒜.numCharts → RealFourSpace → SpinGaugeMonoid r s
  contDiffOn_liftedTransition : ∀ a b, ContDiffOn ℝ ∞ (liftedTransition a b) (𝒜.overlap a b)
  liftedTransition_mem_unitary : ∀ a b, ∀ x ∈ 𝒜.overlap a b, liftedTransition a b x ∈ unitary (SpinGaugeMonoid r s)
  exists_isIneffectiveCentral_mul_eq : ∀ a b c, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.overlap a c, ∃ z, P.IsIneffectiveCentral z ∧
    ∀ᶠ y in 𝓝 x, liftedTransition a b y * liftedTransition b c (𝒜.transition a b y) = z * liftedTransition a c y

namespace LiftedPrincipalBundle
variable {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} (B : LiftedPrincipalBundle P 𝒜)
def HasCocycleDefectIn (K : Set (SpinGaugeMonoid r s)) : Prop :=
  ∀ a b c, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.overlap a c, ∃ z ∈ K, B.liftedTransition a b x * B.liftedTransition b c (𝒜.transition a b x) = z * B.liftedTransition a c x
def positiveActionCocycle : TransitionCocycle 𝒜 V := fun a b x => P.positiveAction (B.liftedTransition a b x)
def negativeActionCocycle : TransitionCocycle 𝒜 V := fun a b x => P.negativeAction (B.liftedTransition a b x)
def adjointCocycle : TransitionCocycle 𝒜 (InfinitesimalGaugeAlgebra r s) := fun a b x => InfinitesimalGaugeAlgebra.adjointAction (SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x)
def selfDualCocycle (κ : TransitionCocycle 𝒜 W) : TransitionCocycle 𝒜 (SelfDualTensor W) := fun a b x => selfDualTensorMap (B.liftedTransition a b x).1 (κ a b x)
def antiSelfDualCocycle (κ : TransitionCocycle 𝒜 W) : TransitionCocycle 𝒜 (SelfDualTensor W) := fun a b x => selfDualTensorMap (B.liftedTransition a b x).2.1 (κ a b x)
structure IsGaugeTransformation (g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) : Prop where
  smooth : 𝒜.IsSmooth g
  mem_unitary : ∀ a, ∀ x ∈ 𝒜.chartTarget a, g a x ∈ unitary (GaugeAmbientAlgebra r s)
  mul_gaugePart_eq : ∀ a b, ∀ x ∈ 𝒜.overlap a b,
    g a x * SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x = SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x * g b (𝒜.transition a b x)
end LiftedPrincipalBundle

structure CompatibleMetric {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} (B : LiftedPrincipalBundle P 𝒜) where
  frame : Fin 𝒜.numCharts → Frame
  frame_isSmoothOn : ∀ a, (frame a).IsSmoothOn (𝒜.chartTarget a)
  isTransition : ∀ a b, IsTransition (frame a) (𝒜.overlap a b) (frame b) (𝒜.chartTarget b) (𝒜.transition a b) (B.liftedTransition a b)

structure Configuration (𝒜 : FiniteAtlas X) (r s : ℕ) (V : Type) where
  potential : Fin 𝒜.numCharts → GaugePotential r s
  matterField : 𝒜.LocalFamily V

namespace CompatibleMetric
variable {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)
def frameGeometry : OrthonormalFrameMetric 𝒜 := ⟨M.frame, fun a b => SpinGaugeMonoid.frameChange (B.liftedTransition a b), M.frame_isSmoothOn, fun a b => (M.isTransition a b).isLocalIsometry⟩
structure IsConnection (A : Fin 𝒜.numCharts → GaugePotential r s) : Prop where
  smooth : 𝒜.IsSmooth A
  eq_transitionPotential : ∀ a b, ∀ x ∈ 𝒜.overlap a b, A a x = transitionPotential (M.frame a) (𝒜.transition a b) (B.liftedTransition a b) (A b) x
structure IsSmoothConfiguration (c : Configuration 𝒜 r s V) : Prop where
  isConnection : M.IsConnection c.potential
  isSmoothSection : B.positiveActionCocycle.IsSmoothSection c.matterField
structure IsSolution (t : GaugeFactor r s → ℝ) (η : 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) (c : Configuration 𝒜 r s V) : Prop where
  isSmoothConfiguration : M.IsSmoothConfiguration c
  isSolutionOn : ∀ a, P.IsSolutionOn t (M.frame a) (𝒜.chartTarget a) (η a) (c.potential a) (c.matterField a)
def applyGauge (g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (c : Configuration 𝒜 r s V) : Configuration 𝒜 r s V :=
  ⟨fun a => gaugeTransform (M.frame a) (g a) (c.potential a), fun a x => P.groupAction (g a x) (c.matterField a x)⟩
def IsGaugeEquivalent (c c' : Configuration 𝒜 r s V) : Prop :=
  ∃ g, B.IsGaugeTransformation g ∧ 𝒜.EqOnTargets c'.potential (M.applyGauge g c).potential ∧ 𝒜.EqOnTargets c'.matterField (M.applyGauge g c).matterField
def UnperturbedModuliSpace (t : GaugeFactor r s → ℝ) : Type :=
  Quot fun c c' : {c : Configuration 𝒜 r s V // M.IsSolution t 0 c} => M.IsGaugeEquivalent c.1 c'.1
def topologicalCharge [MeasurableSpace X] (f : GaugeFactor r s) (A : Fin 𝒜.numCharts → GaugePotential r s) : ℝ :=
  M.frameGeometry.integral (fun a x => topologicalChargeDensity f (fieldStrength (M.frame a) (A a) x)) / (8 * Real.pi ^ 2)
end CompatibleMetric

def CompatibleMetric.IsSmoothFamily {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : ℝ → CompatibleMetric B) : Prop :=
  ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (M z.1).frame a z.2) (Set.univ ×ˢ 𝒜.chartTarget a)

structure IsometricBundleMap {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {𝒜' : FiniteAtlas X'} {B' : LiftedPrincipalBundle P 𝒜'}
    (M' : CompatibleMetric B') (f : X → X') (Ω : Set X) (h : Fin 𝒜.numCharts → Fin 𝒜'.numCharts → RealFourSpace → SpinGaugeMonoid r s) : Prop where
  isOpen : IsOpen Ω
  continuousOn : ContinuousOn f Ω
  isTransition : ∀ a b, IsTransition (M.frame a) (𝒜.mapOverlap 𝒜' f Ω a b) (M'.frame b) (𝒜'.chartTarget b) (𝒜.mapInCoords 𝒜' f a b) (h a b)
  compatible_sourceTransition : ∀ a a' b, ∀ x ∈ 𝒜.overlap a a' ∩ 𝒜.mapOverlap 𝒜' f Ω a b, ∃ z, P.IsIneffectiveCentral z ∧
    ∀ᶠ y in 𝓝 x, B.liftedTransition a a' y * h a' b (𝒜.transition a a' y) = z * h a b y
  compatible_targetTransition : ∀ a b b', ∀ x ∈ 𝒜.mapOverlap 𝒜' f Ω a b ∩ 𝒜.mapOverlap 𝒜' f Ω a b', ∃ z, P.IsIneffectiveCentral z ∧
    ∀ᶠ y in 𝓝 x, h a b y * B'.liftedTransition b b' (𝒜.mapInCoords 𝒜' f a b y) = z * h a b' y

def IsPullback {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (𝒜' : FiniteAtlas X') (f : X → X')
    (Ω : Set X) (h : Fin 𝒜.numCharts → Fin 𝒜'.numCharts → RealFourSpace → SpinGaugeMonoid r s) (c : Configuration 𝒜 r s V) (c' : Configuration 𝒜' r s V) :
    Prop :=
  ∀ a b, ∀ x ∈ 𝒜.mapOverlap 𝒜' f Ω a b,
    c.potential a x = transitionPotential (M.frame a) (𝒜.mapInCoords 𝒜' f a b) (h a b) (c'.potential b) x ∧
      c.matterField a x = P.positiveAction (h a b x) (c'.matterField b (𝒜.mapInCoords 𝒜' f a b x))

end MonopoleEquations
