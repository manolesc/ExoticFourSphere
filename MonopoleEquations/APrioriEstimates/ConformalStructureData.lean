import MonopoleEquations.GaugeRepresentations.ConjugationLiftsAndKernels
import MonopoleEquations.ConnectionsAndCurvature.TwistedConnectionCutoffEstimates
import MonopoleEquations.BubblingCompactness.EllipticRegularityStatements
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set
noncomputable section
namespace MonopoleEquations

abbrev RepresentationSpace : Type := QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)

def diagonalGaugeElement (p q : ℍ) : SpinGaugeMonoid 2 2 := (p, q, (![p, p], 1))

def Frame.twistAntiSelfDualCurvature (e : Frame) (θ : RealFourSpace → RealFourSpace) (x : RealFourSpace) : SelfDualTensor ℝ :=
  antiSelfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv e (Connection.cotangentTensor 0 e) (fun y => e.connectionFormICoeff y + θ y) x))

def unitSelfDualI : SelfDualTensor ℝ := WithLp.toLp 2 ![1, 0, 0]

def Frame.IsApproxParallelComplexStructureAt (e : Frame) (f : RealFourSpace → ℝ) (ε : ℝ) (x : RealFourSpace) : Prop :=
  ‖e.connectionFormJKPart x‖ ≤ ε ∧ ‖e.twistSelfDualCurvature (e.scaledComplexGradient (1 / 4) f) x - unitSelfDualI‖ ≤ ε ∧ ‖e.twistAntiSelfDualCurvature (e.scaledComplexGradient (1 / 4) f) x‖ ≤ ε

def NormalizesComplexStructure (O : RealFourSpace →L[ℝ] RealFourSpace) : Prop := (∀ v, O (complexStructure v) = complexStructure (O v)) ∨ ∀ v, O (complexStructure v) = -complexStructure (O v)

def IteratedFDerivBoundedOn (u : RealFourSpace → ℝ) (S : Set RealFourSpace) (k : ℕ) (K : ℝ) : Prop :=
  ∀ x ∈ S, ∀ j ≤ k, ‖iteratedFDeriv ℝ j u x‖ ≤ K

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

def LiftedPrincipalBundle.HasDiagonalTransitions {P : QuaternionicRepresentation 2 2 RepresentationSpace} (B : LiftedPrincipalBundle P 𝒜) : Prop :=
  ∀ a b, ∀ x ∈ 𝒜.overlap a b, B.liftedTransition a b x = diagonalGaugeElement (B.liftedTransition a b x).1 (B.liftedTransition a b x).2.1

structure IsometricBallChart (G : OrthonormalFrameMetric 𝒜) (Ω : Set X) (p : X) where
  map : RealFourSpace → X
  frame : Frame
  frameChange : Fin 𝒜.numCharts → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)
  map_zero : map 0 = p
  continuousOn_map : ContinuousOn map (ball 0 1)
  frame_isSmoothOn : frame.IsSmoothOn (ball 0 1)
  isLocalIsometry : ∀ b, frame.IsLocalIsometry (ball 0 1 ∩ map ⁻¹' (𝒜.chart b).source) (G.frame b) (𝒜.chartTarget b) (𝒜.chart b ∘ map) (frameChange b)
  det_frameChange_pos : ∀ b, ∀ x ∈ ball (0 : RealFourSpace) 1 ∩ map ⁻¹' (𝒜.chart b).source, 0 < (frameChange b x).det
  frameChange_normalizesComplexStructure : ∀ b, ∀ x ∈ ball (0 : RealFourSpace) 1 ∩ map ⁻¹' ((𝒜.chart b).source ∩ Ω), NormalizesComplexStructure (frameChange b x)

def IsometricBallChart.MultiplicityBounded [MeasurableSpace X] {G : OrthonormalFrameMetric 𝒜} {Ω : Set X} {p : X} (Q : IsometricBallChart G Ω p) (W : ℝ) : Prop :=
  ∀ u : X → ℝ, Continuous u → (∀ y, 0 ≤ u y) →
    W * ∫ x in ball (0 : RealFourSpace) 1, u (Q.map x) * Q.frame.volumeDensity x ≤ ∫ y, u y ∂G.frameVolumeMeasure

structure ConformalStructureData {P : QuaternionicRepresentation 2 2 RepresentationSpace} (B : LiftedPrincipalBundle P 𝒜) where
  metric : CompatibleMetric B
  conformalFactor : X → ℝ
  cutoff : X → ℝ
  depth : X → ℝ

namespace ConformalStructureData
variable {P : QuaternionicRepresentation 2 2 RepresentationSpace} {B : LiftedPrincipalBundle P 𝒜} (S : ConformalStructureData B)

def ChartBounded {Ω : Set X} {p : X} (Q : IsometricBallChart S.metric.frameGeometry Ω p) (C : ℝ) : Prop :=
  FrameBoundedOn Q.frame (ball 0 1) 12 C ∧ IteratedFDerivBoundedOn (S.conformalFactor ∘ Q.map) (ball 0 1) 12 C ∧ IteratedFDerivBoundedOn (S.cutoff ∘ Q.map) (ball 0 1) 12 C

def GradNormLeOn (u : X → ℝ) (Y : Set X) (c : ℝ) : Prop :=
  ∀ a, ∀ x ∈ 𝒜.chartTargetOver Y a, ‖covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize u a) x‖ ≤ c

structure Admissible (Ω : Set X) : Prop where
  isOpen : IsOpen Ω
  hasDiagonalTransitions : B.HasDiagonalTransitions
  normalizesImagIOn : B.NormalizesImagIOn Ω
  contMDiff_conformalFactor : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ S.conformalFactor
  contMDiff_cutoff : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ S.cutoff
  contMDiff_depth : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ S.depth
  cutoff_mem_Icc : ∀ p, 0 ≤ S.cutoff p ∧ S.cutoff p ≤ 1
  tsupport_cutoff_subset : tsupport S.cutoff ⊆ Ω
  cutoff_eq_one_of_neg_one_le_depth : ∀ p, -1 ≤ S.depth p → S.cutoff p = 1

structure QuantitativeControl [MeasurableSpace X] (Ω Y : Set X) (ζ : X → ℝ) (C R W ε v : ℝ) : Prop where
  qualitative : S.Admissible Ω
  sublevel_subset : ∀ p, S.depth p ≤ R → p ∈ Y
  contMDiff_cutoff : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ζ
  cutoff_nonneg_and_le_one : ∀ p, 0 ≤ ζ p ∧ ζ p ≤ 1
  seedCutoff_eventuallyEq_one : ∀ p ∈ tsupport ζ, S.cutoff =ᶠ[𝓝 p] fun _ => 1
  cutoff_eq_one_of_depth_ge : ∀ p, -2 ≤ S.depth p → ζ p = 1
  norm_deriv_cutoff_le : S.GradNormLeOn ζ univ C
  norm_deriv_depth_le_one : S.GradNormLeOn S.depth {p | -3 ≤ S.depth p ∧ S.depth p ≤ R} 1
  approx_logPotential_on_support : ∀ a, ∀ x ∈ 𝒜.chartTargetOver (tsupport ζ ∩ Y) a, (S.metric.frame a).IsApproxParallelComplexStructureAt (𝒜.localize S.conformalFactor a) ε x
  volume_cutoff_ne_one_le : (S.metric.frameGeometry.frameVolumeMeasure {p | ζ p ≠ 1}).toReal ≤ v
  volume_le : (S.metric.frameGeometry.frameVolumeMeasure Y).toReal ≤ C
  exists_boundedChart : ∀ p ∈ Y, ∃ Q : IsometricBallChart S.metric.frameGeometry Ω p, S.ChartBounded Q C ∧ (-2 ≤ S.depth p → Q.MultiplicityBounded W ∧
    ∀ x ∈ ball (0 : RealFourSpace) 1, |min (S.depth (Q.map x)) R - min (S.depth p) R| ≤ 1 / 2)
end ConformalStructureData

def IsSmoothStructureFamily {P : QuaternionicRepresentation 2 2 RepresentationSpace} {B : LiftedPrincipalBundle P 𝒜} (S : ℝ → ConformalStructureData B) : Prop :=
  CompatibleMetric.IsSmoothFamily (fun s => (S s).metric) ∧
  ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × X => (S z.1).conformalFactor z.2) ∧
  ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × X => (S z.1).cutoff z.2) ∧
  ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun z : ℝ × X => (S z.1).depth z.2

structure ControlledStructureFamily [MeasurableSpace X] {P : QuaternionicRepresentation 2 2 RepresentationSpace} {B : LiftedPrincipalBundle P 𝒜} (S : ℝ → ConformalStructureData B) (Ω : Set X)
    (C R η : ℝ) : Prop where
  isSmoothStructureFamily : IsSmoothStructureFamily S
  hasCocycleDefectIn_diag : B.HasCocycleDefectIn {1, diagonalGaugeElement (-1) (-1)}
  exists_depth_nonneg : ∀ s ∈ Icc (0 : ℝ) 1, ∃ p, 0 ≤ (S s).depth p
  qualitative : ∀ s, (S s).Admissible Ω
  exists_quantitativeControl_univ_zero : ∃ ζ W ε v, 0 < W ∧ W ≤ 1 ∧ 0 ≤ ε ∧ ε + v ≤ η * W ∧ (∀ R', (S 0).QuantitativeControl Ω univ ζ C R' W ε v) ∧
    1 / C ≤ ((S 0).metric.frameGeometry.frameVolumeMeasure univ).toReal
  exists_quantitativeControl_sublevel : ∀ s ∈ Icc (0 : ℝ) 1, ∃ ζ W ε v, 0 < W ∧ W ≤ 1 ∧ 0 ≤ ε ∧ ε + v ≤ η * W ∧
    (S s).QuantitativeControl Ω {p | (S s).depth p ≤ R} ζ C R W ε v

end MonopoleEquations
