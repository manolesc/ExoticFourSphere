import MonopoleEquations.APrioriEstimates.ConformalStructureData
import MonopoleEquations.PhaseTransitionEnergy.PhaseTransitionCutoffData
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology ENNReal
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations

def complexPairToRealFourSpace (z : ℂ × ℂ) : RealFourSpace := WithLp.toLp 2 ![z.1.re, z.1.im, z.2.re, z.2.im]
def realFourSpaceToComplexPair (x : RealFourSpace) : ℂ × ℂ := (⟨x 0, x 1⟩, ⟨x 2, x 3⟩)

def IsOrientedOrthogonalNormalizingIf (O : RealFourSpace →L[ℝ] RealFourSpace) (nj : Prop) : Prop := (∀ v, ‖O v‖ = ‖v‖) ∧ 0 < O.det ∧ (nj → NormalizesComplexStructure O)

def frameChangeDerivative (e e' : Frame) (φ : RealFourSpace → RealFourSpace) (u : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace :=
  e'.coframe (φ u) ∘L fderiv ℝ φ u ∘L e u

def IsSmoothNear {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (φ : A → B) (u : A) : Prop := ∀ᶠ y in 𝓝 u, ContDiffAt ℝ ∞ φ y

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

def FrameRelatedGerms (Ω : Set X) (π π' : RealFourSpace → X) (e e' : ℝ → Frame) (u v : RealFourSpace) : Prop :=
  ∃ φ : RealFourSpace → RealFourSpace, φ u = v ∧ IsSmoothNear φ u ∧ π' ∘ φ =ᶠ[𝓝 u] π ∧ ∀ s, IsOrientedOrthogonalNormalizingIf (frameChangeDerivative (e s) (e' s) φ u) (π u ∈ Ω)

structure LocalFrameSystem (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] (ι : Type) where
  domain : ι → Set RealFourSpace
  parametrization : ι → RealFourSpace → X
  frame : ι → ℝ → Frame
  isOpen_domain : ∀ i, IsOpen (domain i)
  isLocalDiffeomorphAt : ∀ i, ∀ u ∈ domain i, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (parametrization i) u
  contDiffOn_frame : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => frame i z.1 z.2) (univ ×ˢ domain i)
  frame_isInvertible : ∀ i s, ∀ u ∈ domain i, (frame i s u).IsInvertible
  exists_mem_domain_eq : ∀ p, ∃ i, ∃ u ∈ domain i, parametrization i u = p

namespace LocalFrameSystem
variable {ι : Type} (F : LocalFrameSystem X ι) (Ω : Set X)
def PointsFrameRelated (a b : ι × RealFourSpace) : Prop :=
  a.2 ∈ F.domain a.1 ∧ b.2 ∈ F.domain b.1 ∧ FrameRelatedGerms Ω (F.parametrization a.1) (F.parametrization b.1) (F.frame a.1) (F.frame b.1) a.2 b.2
def IsCompatible : Prop := ∀ i j, ∀ u ∈ F.domain i, ∀ v ∈ F.domain j, F.parametrization i u = F.parametrization j v → F.PointsFrameRelated Ω (i, u) (j, v)
def IsAdaptedLocalIsometry (s : ℝ) (W : Set RealFourSpace) (ψ : RealFourSpace → X) (e : Frame) : Prop :=
  e.IsSmoothOn W ∧ ∀ u ∈ W, ∃ i, ∃ v ∈ F.domain i, FrameRelatedGerms Ω ψ (F.parametrization i) (fun _ => e) (fun _ => F.frame i s) u v
def AgreesOnOverlaps (g : ι → RealFourSpace → ℝ) : Prop :=
  ∀ i j, ∀ u ∈ F.domain i, ∀ v ∈ F.domain j, F.parametrization i u = F.parametrization j v → g i u = g j v
def VolumeLe (s : ℝ) (S : Set X) (v : ℝ) : Prop := 0 ≤ v ∧
  ∃ (n : ℕ) (W D : Fin n → Set RealFourSpace) (ψ : Fin n → RealFourSpace → X) (e : Fin n → Frame),
    (∀ j, F.IsAdaptedLocalIsometry Ω s (W j) (ψ j) (e j) ∧ MeasurableSet (D j) ∧ D j ⊆ W j) ∧ S ⊆ ⋃ j, ψ j '' D j ∧
    ∑ j, ∫⁻ x in D j, ENNReal.ofReal ((e j).volumeDensity x) ≤ ENNReal.ofReal v
def TotalVolumeGe (s : ℝ) (v : ℝ) : Prop := ∃ (W D : Set RealFourSpace) (ψ : RealFourSpace → X) (e : Frame),
  F.IsAdaptedLocalIsometry Ω s W ψ e ∧ MeasurableSet D ∧ D ⊆ W ∧ InjOn ψ D ∧
    ENNReal.ofReal v ≤ ∫⁻ x in D, ENNReal.ofReal (e.volumeDensity x)
end LocalFrameSystem

def MultiplicityLe {Y : Type} (ψ : RealFourSpace → Y) (D : Set RealFourSpace) (m : ℕ) : Prop := ∀ y, (D ∩ ψ ⁻¹' {y}).encard ≤ m

structure OrthonormalFrameMetric.IsLocalIsometry {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜) (Ω : Set X) (W : Set RealFourSpace) (ψ : RealFourSpace → X) (e : Frame)
    (O : Fin 𝒜.numCharts → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) : Prop where
  continuousOn : ContinuousOn ψ W
  frame_isSmoothOn : e.IsSmoothOn W
  isLocalIsometry_chart : ∀ b, e.IsLocalIsometry (W ∩ ψ ⁻¹' (𝒜.chart b).source) (G.frame b) (𝒜.chartTarget b) (𝒜.chart b ∘ ψ) (O b)
  det_pos : ∀ b, ∀ x ∈ W ∩ ψ ⁻¹' (𝒜.chart b).source, 0 < (O b x).det
  normalizesComplexStructure : ∀ b, ∀ x ∈ W ∩ ψ ⁻¹' ((𝒜.chart b).source ∩ Ω), NormalizesComplexStructure (O b x)

structure RealizesFrameSystem {ι : Type} (F : LocalFrameSystem X ι) (Ω : Set X) {P : QuaternionicRepresentation 2 2 RepresentationSpace} {𝒜 : FiniteAtlas X} (B : LiftedPrincipalBundle P 𝒜)
    (M : ℝ → CompatibleMetric B) : Prop where
  hasDiagonalTransitions : B.HasDiagonalTransitions
  hasCocycleDefectIn : B.HasCocycleDefectIn {1, diagonalGaugeElement (-1) (-1)}
  normalizesImagIOn : B.NormalizesImagIOn Ω
  isSmoothFamily : CompatibleMetric.IsSmoothFamily M
  convex_chartTarget : ∀ a, Convex ℝ (𝒜.chartTarget a)
  isLocalIsometry : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∃ O, (M s).frameGeometry.IsLocalIsometry Ω (F.domain i) (F.parametrization i) (F.frame i s) O

structure IsAdmissibleInCharts {ι : Type} (F : LocalFrameSystem X ι) (Ω Y : Set X) (s : ℝ) (f ρ τ ζ : X → ℝ)
    (C R W ε v : ℝ) : Prop where
  cutoff_nonneg_le_one : ∀ p, 0 ≤ ρ p ∧ ρ p ≤ 1
  tsupport_cutoff_subset : tsupport ρ ⊆ Ω
  cutoff_eq_one_of_le : ∀ p, -1 ≤ τ p → ρ p = 1
  mem_of_le : ∀ p, τ p ≤ R → p ∈ Y
  contMDiff_innerCutoff : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ζ
  innerCutoff_mem_Icc : ∀ p, 0 ≤ ζ p ∧ ζ p ≤ 1
  cutoff_eventuallyEq_one_of_mem_tsupport : ∀ p ∈ tsupport ζ, ρ =ᶠ[𝓝 p] fun _ => 1
  innerCutoff_eq_one_of_neg_two_le_height : ∀ p, -2 ≤ τ p → ζ p = 1
  volLe_innerCutoff_ne_one : F.VolumeLe Ω s {p | ζ p ≠ 1} v
  volLe_chartCenters : F.VolumeLe Ω s Y C
  exists_adaptedChart_of_mem : ∀ p ∈ Y, ∃ (ψ : RealFourSpace → X) (e : Frame), F.IsAdaptedLocalIsometry Ω s (ball 0 1) ψ e ∧ ψ 0 = p ∧
    FrameBoundedOn e (ball 0 1) 12 C ∧ IteratedFDerivBoundedOn (f ∘ ψ) (ball 0 1) 12 C ∧ IteratedFDerivBoundedOn (ρ ∘ ψ) (ball 0 1) 12 C ∧
    ‖fderiv ℝ (ζ ∘ ψ) 0‖ ≤ C ∧ (p ∈ tsupport ζ → e.IsApproxParallelComplexStructureAt (f ∘ ψ) ε 0) ∧
    (-3 ≤ τ p → τ p ≤ R → ‖covariantDeriv e (0 : Connection ℝ) (τ ∘ ψ) 0‖ ≤ 1) ∧
    (-2 ≤ τ p → (∃ m : ℕ, MultiplicityLe ψ (ball 0 1) m ∧ W * m ≤ 1) ∧
      ∀ x ∈ ball (0 : RealFourSpace) 1, |min (τ (ψ x)) R - min (τ p) R| ≤ 1 / 2)

structure AdmissibleMetricPath {ι : Type} (F : LocalFrameSystem X ι) (Ω : Set X) (f ρ τ : ℝ → X → ℝ) (C R η : ℝ) : Prop where
  isOpen_domain : IsOpen Ω
  compat : F.IsCompatible Ω
  one_le_const : 1 ≤ C
  radius_nonneg : 0 ≤ R
  contMDiff_uncurry_potential : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun z : ℝ × X => f z.1 z.2
  contMDiff_uncurry_cutoff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun z : ℝ × X => ρ z.1 z.2
  contMDiff_uncurry_height : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun z : ℝ × X => τ z.1 z.2
  exists_admissible_at_zero : ∃ ζ W ε v, 0 < W ∧ W ≤ 1 ∧ 0 ≤ ε ∧ ε + v ≤ η * W ∧
    (∀ R', IsAdmissibleInCharts F Ω univ 0 (f 0) (ρ 0) (τ 0) ζ C R' W ε v) ∧ F.TotalVolumeGe Ω 0 (1 / C)
  exists_admissible_of_mem_Icc : ∀ s ∈ Icc (0 : ℝ) 1, ∃ ζ W ε v, 0 < W ∧ W ≤ 1 ∧ 0 ≤ ε ∧ ε + v ≤ η * W ∧
    IsAdmissibleInCharts F Ω {p | τ s p ≤ R} s (f s) (ρ s) (τ s) ζ C R W ε v

end MonopoleEquations
