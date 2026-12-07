import MonopoleEquations.NeckMetricEstimates.ComplexSecondDerivative
import MonopoleEquations.PhaseTransitionEnergy.SignReversingLineFamily
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology ENNReal
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations

structure LocalOrientationReversingLoop {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {I : Type} (F : LocalFrameSystem X I) (Ω : Set X)
    (s : ℝ) (ζ : X → ℝ) (K₀ K : Set RealFourSpace) (C l : ℝ) where
  centralDomain : Set RealFourSpace
  centralChart : RealFourSpace → X
  centralFrame : Frame
  central_isAdaptedLocalIsometry : F.IsAdaptedLocalIsometry Ω s centralDomain centralChart centralFrame
  subset_centralDomain : K ⊆ centralDomain
  centralChart_mem : ∀ z ∈ centralDomain, centralChart z ∈ Ω
  central_bounds : ∀ z ∈ K, ζ (centralChart z) = 1 ∧ ‖centralFrame.coframe z‖ ≤ C ∧ 1 ≤ C * centralFrame.volumeDensity z
  injOn_centralChart : InjOn centralChart K
  neckDomain : Set RealFourSpace
  lineRegion : Set RealFourSpace
  neckChart : RealFourSpace → X
  neckFrame : Frame
  neck_isAdaptedLocalIsometry : F.IsAdaptedLocalIsometry Ω s neckDomain neckChart neckFrame
  neckChart_mem : ∀ z ∈ neckDomain, neckChart z ∈ Ω
  measurableSet_lineRegion : MeasurableSet lineRegion
  lineRegion_subset : lineRegion ⊆ neckDomain
  injOn_neckChart_lineRegion : InjOn neckChart lineRegion
  ParameterSpace : Type
  parameterMeasurableSpace : MeasurableSpace ParameterSpace
  parameterMeasure : @Measure ParameterSpace parameterMeasurableSpace
  isProbabilityMeasure : @IsProbabilityMeasure ParameterSpace parameterMeasurableSpace parameterMeasure
  lineLength : ℝ
  two_le_lineLength : 2 ≤ lineLength
  lineFamily : ℝ × ParameterSpace → RealFourSpace
  contDiffOn_lineFamily : ∀ y, ContDiffOn ℝ 1 (fun h => lineFamily (h, y)) (Ioo 0 lineLength)
  lineFamily_mem_and_cutoff_eq_one : ∀ h ∈ Ioo (0 : ℝ) lineLength, ∀ y, lineFamily (h, y) ∈ lineRegion ∧ ζ (neckChart (lineFamily (h, y))) = 1 ∧
    ‖neckFrame.coframe (lineFamily (h, y)) (deriv (fun h => lineFamily (h, y)) h)‖ ≤ C
  aemeasurable_lineFamily : AEMeasurable lineFamily ((volume.restrict (Ioo 0 lineLength)).prod parameterMeasure)
  map_lineFamily_le : Measure.map lineFamily ((volume.restrict (Ioo 0 lineLength)).prod parameterMeasure) ≤
    ENNReal.ofReal (C / l) • (volume.restrict lineRegion).withDensity fun x => ENNReal.ofReal (neckFrame.volumeDensity x)
  startSlab : ℝ × ParameterSpace → RealFourSpace
  endSlab : ℝ × ParameterSpace → RealFourSpace
  aemeasurable_startSlab : AEMeasurable startSlab ((volume.restrict (Ioo 0 1)).prod parameterMeasure)
  aemeasurable_endSlab : AEMeasurable endSlab ((volume.restrict (Ioo (lineLength - 1) lineLength)).prod parameterMeasure)
  map_startSlab_le : Measure.map startSlab ((volume.restrict (Ioo 0 1)).prod parameterMeasure) ≤ ENNReal.ofReal C • volume
  map_endSlab_le : Measure.map endSlab ((volume.restrict (Ioo (lineLength - 1) lineLength)).prod parameterMeasure) ≤ ENNReal.ofReal C • volume
  sign : ℝ
  sign_eq_one_or_neg_one : sign = 1 ∨ sign = -1
  startSlab_mem_and_exists_map : ∀ h ∈ Ioo (0 : ℝ) 1, ∀ y, startSlab (h, y) ∈ K₀ ∧ ∃ φ : RealFourSpace → RealFourSpace, φ (lineFamily (h, y)) = startSlab (h, y) ∧
    IsSmoothNear φ (lineFamily (h, y)) ∧ centralChart ∘ φ =ᶠ[𝓝 (lineFamily (h, y))] neckChart ∧ complexStructureSign (frameChangeDerivative neckFrame centralFrame φ (lineFamily (h, y))) = sign
  endSlab_mem_and_exists_map : ∀ h ∈ Ioo (lineLength - 1) lineLength, ∀ y, endSlab (h, y) ∈ K₀ ∧ ∃ φ : RealFourSpace → RealFourSpace, φ (lineFamily (h, y)) = endSlab (h, y) ∧
    IsSmoothNear φ (lineFamily (h, y)) ∧ centralChart ∘ φ =ᶠ[𝓝 (lineFamily (h, y))] neckChart ∧ complexStructureSign (frameChangeDerivative neckFrame centralFrame φ (lineFamily (h, y))) = -sign

def SignReversingLineFamilyOfChartLevel : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {I : Type} (F : LocalFrameSystem X I) (Ω : Set X) {P : QuaternionicRepresentation 2 2 RepresentationSpace} {𝒜 : FiniteAtlas X}
    {B : LiftedPrincipalBundle P 𝒜} (M : ℝ → CompatibleMetric B) (ζ : X → ℝ) (K₀ K : Set RealFourSpace) (C l : ℝ), IsOpen Ω → RealizesFrameSystem F Ω B M →
  IsCompact K → K₀ ⊆ K → 0 < C → ∀ s ∈ Icc (0 : ℝ) 1, Nonempty (LocalOrientationReversingLoop F Ω s ζ K₀ K C l) →
    Nonempty ((M s).SignReversingLineFamily Ω ζ K₀ K C l)

def FrameChangeSignEqCoframeSign : Prop := ∀ {θ H θ' H' : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {φ : RealFourSpace → RealFourSpace} {x : RealFourSpace} (A : RealFourSpace →L[ℝ] RealFourSpace),
  (θ x).IsInvertible → (θ' (φ x)).IsInvertible → H x ∈ posDefComplexLinearOperators → H' (φ x) ∈ posDefComplexLinearOperators →
  θ' (φ x) ∘L fderiv ℝ φ x = A ∘L θ x → (∀ v w, ⟪H' (φ x) (A v), A w⟫ = ⟪H x v, w⟫) →
  ((∀ v, A (complexStructure v) = complexStructure (A v)) → complexStructureSign (frameChangeDerivative (frameOfMetric θ H) (frameOfMetric θ' H') φ x) = 1) ∧
  ((∀ v, A (complexStructure v) = -complexStructure (A v)) → complexStructureSign (frameChangeDerivative (frameOfMetric θ H) (frameOfMetric θ' H') φ x) = -1)

def realMatrixActionCLM (A : Matrix (Fin 2) (Fin 2) ℝ) : RealFourSpace →L[ℝ] RealFourSpace :=
  piLpCLM ![A 0 0 • piLpProj ℝ 0 + A 0 1 • piLpProj ℝ 2, A 0 0 • piLpProj ℝ 1 + A 0 1 • piLpProj ℝ 3,
    A 1 0 • piLpProj ℝ 0 + A 1 1 • piLpProj ℝ 2, A 1 0 • piLpProj ℝ 1 + A 1 1 • piLpProj ℝ 3]

structure MultiplicityCalculus : Prop where
  realMatrixActionCLM_spec : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ, (∀ v, realMatrixActionCLM A (complexStructure v) = complexStructure (realMatrixActionCLM A v)) ∧ (realMatrixActionCLM A).det = A.det ^ 2 ∧
    realMatrixActionCLM (A * B) = realMatrixActionCLM A ∘L realMatrixActionCLM B ∧ realMatrixActionCLM 1 = 1 ∧ (A.det ≠ 0 → (realMatrixActionCLM A).IsInvertible) ∧
    ∀ v, realFourSpaceToComplexPair (realMatrixActionCLM A v) = (A 0 0 * (realFourSpaceToComplexPair v).1 + A 0 1 * (realFourSpaceToComplexPair v).2, A 1 0 * (realFourSpaceToComplexPair v).1 + A 1 1 * (realFourSpaceToComplexPair v).2)
  multiplicityLe_card_of_finset_transforms : ∀ {Y κ : Type} (ψ : RealFourSpace → Y) (D : Set RealFourSpace) (T : Finset κ) (t : κ → RealFourSpace → RealFourSpace),
    (∀ x ∈ D, ∀ x' ∈ D, ψ x = ψ x' → ∃ k ∈ T, x' = t k x) → MultiplicityLe ψ D T.card
  multiplicityLe_of_integer_translates : ∀ {Y κ : Type} [Fintype κ] (ψ : RealFourSpace → Y) (D : Set RealFourSpace) (a b : ℝ) (t : κ → ℤ → ℤ → RealFourSpace → RealFourSpace), 0 ≤ a → 0 ≤ b →
    (∀ x ∈ D, ∀ x' ∈ D, ψ x = ψ x' → ∃ k, ∃ m n : ℤ, |(m : ℝ)| ≤ a ∧ |(n : ℝ)| ≤ b ∧ x' = t k m n x) →
    ∃ N : ℕ, MultiplicityLe ψ D N ∧ (N : ℝ) ≤ Fintype.card κ * (2 * a + 1) * (2 * b + 1)
  injOn_iff_multiplicityLe_one : ∀ {Y : Type} (ψ : RealFourSpace → Y) (D : Set RealFourSpace), InjOn ψ D ↔ MultiplicityLe ψ D 1
  multiplicityLe_comp : ∀ {Y : Type} (ψ : RealFourSpace → Y) (φ : RealFourSpace → RealFourSpace) (D D' : Set RealFourSpace) (m n : ℕ), MapsTo φ D D' →
    MultiplicityLe φ D m → MultiplicityLe ψ D' n → MultiplicityLe (ψ ∘ φ) D (m * n)

structure LIntegralProductFormulas : Prop where
  lintegral_complexPair_mul_eq_mul : ∀ G G' : ℂ → ℝ≥0∞, Measurable G → Measurable G' →
    ∫⁻ x : RealFourSpace, G (realFourSpaceToComplexPair x).1 * G' (realFourSpaceToComplexPair x).2 = (∫⁻ z, G z) * ∫⁻ z, G' z
  lintegral_re_mul_im_eq_mul : ∀ g h : ℝ → ℝ≥0∞, Measurable g → Measurable h → ∫⁻ z : ℂ, g z.re * h z.im = (∫⁻ t, g t) * ∫⁻ t, h t
  lintegral_mul_interleaved_coord_pairs : ∀ G G' : ℝ × ℝ → ℝ≥0∞, Measurable G → Measurable G' →
    ∫⁻ x : RealFourSpace, G (x 0, x 2) * G' (x 1, x 3) = (∫⁻ z, G z) * ∫⁻ z, G' z
  measurePreserving_realFourSpaceToComplexPair : MeasurePreserving realFourSpaceToComplexPair volume volume ∧ MeasurePreserving complexPairToRealFourSpace volume volume
  lintegral_Ici_inv_sq : ∀ a : ℝ, 0 < a → ∫⁻ t in Ici a, ENNReal.ofReal (1 / t ^ 2) = ENNReal.ofReal (1 / a)
  lintegral_Icc_inv : ∀ a b : ℝ, 0 < a → a ≤ b → ∫⁻ t in Icc a b, ENNReal.ofReal (1 / t) = ENNReal.ofReal (Real.log (b / a))
  lintegral_ball_cusp_density : ∀ r : ℝ, 0 < r → r < 1 → ∫⁻ z in ball (0 : ℂ) r, ENNReal.ofReal (1 / (‖z‖ ^ 2 * Real.log ‖z‖ ^ 2)) =
    ENNReal.ofReal (2 * Real.pi / -Real.log r)

def VolumeLeCalculus : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {I : Type} (F : LocalFrameSystem X I)
    (Ω : Set X) (s : ℝ),
  F.VolumeLe Ω s ∅ 0 ∧ (∀ S S' v v', F.VolumeLe Ω s S v → S' ⊆ S → v ≤ v' → F.VolumeLe Ω s S' v') ∧
  (∀ S S' v v', F.VolumeLe Ω s S v → F.VolumeLe Ω s S' v' → F.VolumeLe Ω s (S ∪ S') (v + v')) ∧
  (∀ (κ : Type) (T : Finset κ) (S : κ → Set X) (v : κ → ℝ), (∀ k ∈ T, F.VolumeLe Ω s (S k) (v k)) →
    F.VolumeLe Ω s (⋃ k ∈ T, S k) (∑ k ∈ T, v k)) ∧
  (∀ W ψ e D (g : RealFourSpace → ℝ≥0∞) v, F.IsAdaptedLocalIsometry Ω s W ψ e → MeasurableSet D → D ⊆ W → 0 ≤ v →
    (∀ x ∈ D, ENNReal.ofReal (e.volumeDensity x) ≤ g x) → ∫⁻ x in D, g x ≤ ENNReal.ofReal v → F.VolumeLe Ω s (ψ '' D) v) ∧
  ∀ (ψ : RealFourSpace → X) (e : Frame) (c : ℝ), F.IsAdaptedLocalIsometry Ω s (ball 0 1) ψ e → InjOn ψ (ball 0 1) → 0 ≤ c →
    (∀ x ∈ ball (0 : RealFourSpace) 1, c ≤ e.volumeDensity x) → F.TotalVolumeGe Ω s c

end MonopoleEquations
