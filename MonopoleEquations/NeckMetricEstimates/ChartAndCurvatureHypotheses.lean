import MonopoleEquations.NeckMetricEstimates.LocalFrameSystem
import MonopoleEquations.ConnectionsAndCurvature.SpinCoverLiftAndCocycles
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology ENNReal
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations

def pullbackFrame (e : Frame) (φ : RealFourSpace → RealFourSpace) : Frame := fun x => (fderiv ℝ φ x).inverse ∘L e (φ x)

def complexStructureSign (O : RealFourSpace →L[ℝ] RealFourSpace) : ℝ := ⟪O (complexStructure (EuclideanSpace.single 0 1)), complexStructure (O (EuclideanSpace.single 0 1))⟫

structure OrthogonalComplexStructureFacts : Prop where
  complexStructure_complexPairToRealFourSpace : ∀ z : ℂ × ℂ, complexStructure (complexPairToRealFourSpace z) = complexPairToRealFourSpace (Complex.I • z)
  complexStructure_complexStructure : ∀ v, complexStructure (complexStructure v) = -v
  norm_complexStructure : ∀ v, ‖complexStructure v‖ = ‖v‖
  exists_continuousLinearEquiv_complexPair : ∃ L : (ℂ × ℂ) ≃L[ℝ] RealFourSpace, (L : ℂ × ℂ → RealFourSpace) = complexPairToRealFourSpace ∧ (L.symm : RealFourSpace → ℂ × ℂ) = realFourSpaceToComplexPair
  isOrientedOrthogonalNormalizingIf_one : ∀ p, IsOrientedOrthogonalNormalizingIf 1 p
  isOrientedOrthogonalNormalizingIf_comp : ∀ {O O' p}, IsOrientedOrthogonalNormalizingIf O p → IsOrientedOrthogonalNormalizingIf O' p → IsOrientedOrthogonalNormalizingIf (O ∘L O') p
  isOrientedOrthogonalNormalizingIf_inverse : ∀ {O p}, IsOrientedOrthogonalNormalizingIf O p → O.IsInvertible ∧ IsOrientedOrthogonalNormalizingIf O.inverse p
  det_pos_of_normalizesComplexStructure : ∀ {O : RealFourSpace →L[ℝ] RealFourSpace}, O.IsInvertible → NormalizesComplexStructure O → 0 < O.det
  commute_or_anticommute_complexStructure : ∀ {O}, IsOrientedOrthogonalNormalizingIf O True → (complexStructureSign O = 1 ∧ ∀ v, O (complexStructure v) = complexStructure (O v)) ∨ (complexStructureSign O = -1 ∧ ∀ v, O (complexStructure v) = -complexStructure (O v))
  complexStructureSign_comp : ∀ {O O'}, IsOrientedOrthogonalNormalizingIf O True → IsOrientedOrthogonalNormalizingIf O' True → complexStructureSign (O ∘L O') = complexStructureSign O * complexStructureSign O'
  isOrientedOrthogonalNormalizingIf_quaternionAction : ∀ p q : ℍ, ‖p‖ = 1 → ‖q‖ = 1 → IsOrientedOrthogonalNormalizingIf (leftRightMulCLM p q) False ∧ (NormalizesComplexStructure (leftRightMulCLM p q) ↔ NormalizesImagI p) ∧
    (NormalizesImagI p ↔ NormalizesImagI (star p)) ∧ (NormalizesImagI p → complexStructureSign (leftRightMulCLM p q) = conjImagISign p ∧ conjImagISign (star p) = conjImagISign p)
  isIneffectiveCentral_representationSpace : bifundamentalDoubletFirstRep.IsIneffectiveCentral 1 ∧ bifundamentalDoubletFirstRep.IsIneffectiveCentral (diagonalGaugeElement (-1) (-1)) ∧ bifundamentalDoubletSecondRep.IsIneffectiveCentral 1 ∧ bifundamentalDoubletSecondRep.IsIneffectiveCentral (diagonalGaugeElement (-1) (-1))

def LinkEquivalenceAdaptedLocalIsometryProperties : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
    {ι : Type} (F : LocalFrameSystem X ι) (Ω : Set X),
  (∀ i, ∀ u ∈ F.domain i, F.PointsFrameRelated Ω (i, u) (i, u)) ∧ (∀ a b, F.PointsFrameRelated Ω a b → F.PointsFrameRelated Ω b a) ∧
  (∀ a b c, F.PointsFrameRelated Ω a b → F.PointsFrameRelated Ω b c → F.PointsFrameRelated Ω a c) ∧
  (∀ a b, F.PointsFrameRelated Ω a b → F.parametrization a.1 a.2 = F.parametrization b.1 b.2) ∧
  (∀ s i, F.IsAdaptedLocalIsometry Ω s (F.domain i) (F.parametrization i) (F.frame i s)) ∧
  (∀ s W ψ e W', F.IsAdaptedLocalIsometry Ω s W ψ e → IsOpen W' → W' ⊆ W → F.IsAdaptedLocalIsometry Ω s W' ψ e) ∧
  (∀ s W ψ e, F.IsAdaptedLocalIsometry Ω s W ψ e → ∀ u ∈ W, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ ψ u) ∧
  (∀ s W ψ e W' (φ : RealFourSpace → RealFourSpace), F.IsAdaptedLocalIsometry Ω s W ψ e → IsOpen W' → ContDiffOn ℝ ∞ φ W' → MapsTo φ W' W →
    (∀ x ∈ W', (fderiv ℝ φ x).IsInvertible) → F.IsAdaptedLocalIsometry Ω s W' (ψ ∘ φ) (pullbackFrame e φ)) ∧
  (∀ s W ψ e (e' : Frame), F.IsAdaptedLocalIsometry Ω s W ψ e → e'.IsSmoothOn W →
    (∀ x ∈ W, IsOrientedOrthogonalNormalizingIf (e.coframe x ∘L e' x) (ψ x ∈ Ω)) → F.IsAdaptedLocalIsometry Ω s W ψ e') ∧
  (∀ s W (ψ : RealFourSpace → X) (e : Frame), e.IsSmoothOn W →
    (∀ u ∈ W, ∃ W' ψ' e' v, F.IsAdaptedLocalIsometry Ω s W' ψ' e' ∧ v ∈ W' ∧
      FrameRelatedGerms Ω ψ ψ' (fun _ => e) (fun _ => e') u v) → F.IsAdaptedLocalIsometry Ω s W ψ e) ∧
  (F.IsCompatible Ω → ∀ s W ψ e W' ψ' e', F.IsAdaptedLocalIsometry Ω s W ψ e → F.IsAdaptedLocalIsometry Ω s W' ψ' e' → ∀ u ∈ W, ∀ v ∈ W', ψ u = ψ' v →
    FrameRelatedGerms Ω ψ ψ' (fun _ => e) (fun _ => e') u v)

def ExistsGluedFunction : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
    {ι : Type} (F : LocalFrameSystem X ι) (g : ℝ → ι → RealFourSpace → ℝ), (∀ s, F.AgreesOnOverlaps (g s)) →
  ∃ f : ℝ → X → ℝ, (∀ s i, ∀ u ∈ F.domain i, f s (F.parametrization i u) = g s i u) ∧
    (∀ s, (∀ i, ContDiffOn ℝ ∞ (g s i) (F.domain i)) → ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (f s)) ∧
    ((∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => g z.1 i z.2) (univ ×ˢ F.domain i)) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun z : ℝ × X => f z.1 z.2)

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

def OrthonormalFrameMetric.HasOrientedNormalizingTransitionsOn {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜) (Ω : Set X) : Prop :=
  ∀ a b, ∀ x ∈ 𝒜.overlap a b, IsOrientedOrthogonalNormalizingIf (G.transitionRotation a b x) ((𝒜.chart a).symm x ∈ Ω)

def OrthonormalFrameMetric.IsSmoothPath {𝒜 : FiniteAtlas X} (G : ℝ → OrthonormalFrameMetric 𝒜) : Prop :=
  ∀ a, ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => (G z.1).frame a z.2) (univ ×ˢ 𝒜.chartTarget a)
end

def ExistsFrameMetricPathOfSystem : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] {ι : Type} (F : LocalFrameSystem X ι) (Ω : Set X), F.IsCompatible Ω →
  ∃ (𝒜 : FiniteAtlas X) (G : ℝ → OrthonormalFrameMetric 𝒜), OrthonormalFrameMetric.IsSmoothPath G ∧ (∀ s, (G s).HasOrientedNormalizingTransitionsOn Ω) ∧
    ∀ s i, ∃ O, (G s).IsLocalIsometry Ω (F.domain i) (F.parametrization i) (F.frame i s) O

def ExistsPathWithFixedTransitions : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} (G : ℝ → OrthonormalFrameMetric 𝒜) (Ω : Set X), OrthonormalFrameMetric.IsSmoothPath G → (∀ s, (G s).HasOrientedNormalizingTransitionsOn Ω) →
  ∃ G' : ℝ → OrthonormalFrameMetric 𝒜, OrthonormalFrameMetric.IsSmoothPath G' ∧ (∀ s, (G' s).transitionRotation = (G 0).transitionRotation) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ a, ∀ x ∈ 𝒜.chartTarget a,
      IsOrientedOrthogonalNormalizingIf (((G' s).frame a).coframe x ∘L (G s).frame a x) ((𝒜.chart a).symm x ∈ Ω)

def LocalIsometryChangeOfFrames : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} (G G' : OrthonormalFrameMetric 𝒜) (Ω : Set X),
  (∀ a, ∀ x ∈ 𝒜.chartTarget a, IsOrientedOrthogonalNormalizingIf ((G'.frame a).coframe x ∘L G.frame a x) ((𝒜.chart a).symm x ∈ Ω)) →
  ∀ W ψ e O, G.IsLocalIsometry Ω W ψ e O → ∃ O', G'.IsLocalIsometry Ω W ψ e O'

def ExistsSpinLiftOfRefinement : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} (G : ℝ → OrthonormalFrameMetric 𝒜) (Ω : Set X) (P : QuaternionicRepresentation 2 2 RepresentationSpace),
  P.IsIneffectiveCentral 1 → P.IsIneffectiveCentral (diagonalGaugeElement (-1) (-1)) → OrthonormalFrameMetric.IsSmoothPath G → (G 0).HasOrientedNormalizingTransitionsOn Ω → (∀ s, (G s).transitionRotation = (G 0).transitionRotation) →
  ∃ (𝒜' : FiniteAtlas X) (B : LiftedPrincipalBundle P 𝒜') (M : ℝ → CompatibleMetric B), B.HasDiagonalTransitions ∧ B.HasCocycleDefectIn {1, diagonalGaugeElement (-1) (-1)} ∧
    B.NormalizesImagIOn Ω ∧ CompatibleMetric.IsSmoothFamily M ∧ (∀ a, Convex ℝ (𝒜'.chartTarget a)) ∧
    ∀ s W ψ e O, (G s).IsLocalIsometry Ω W ψ e O → ∃ O', (M s).frameGeometry.IsLocalIsometry Ω W ψ e O'

def ExistsRealisingBundleAndMetrics : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] {ι : Type} (F : LocalFrameSystem X ι) (Ω : Set X) (P : QuaternionicRepresentation 2 2 RepresentationSpace),
  P.IsIneffectiveCentral 1 → P.IsIneffectiveCentral (diagonalGaugeElement (-1) (-1)) → F.IsCompatible Ω →
  ∃ (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle P 𝒜) (M : ℝ → CompatibleMetric B), RealizesFrameSystem F Ω B M

def AdaptedIsLocalIsometry : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] {ι : Type} (F : LocalFrameSystem X ι) (Ω : Set X) {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜) (s : ℝ),
  (∀ i, ∃ O, G.IsLocalIsometry Ω (F.domain i) (F.parametrization i) (F.frame i s) O) →
  ∀ W ψ e, F.IsAdaptedLocalIsometry Ω s W ψ e → ∃ O, G.IsLocalIsometry Ω W ψ e O

def CurvatureQuantitiesIsometryInvariant : Prop := ∀ {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)}
    {f' : RealFourSpace → ℝ}, e.IsLocalIsometry U e' U' ψ O → ContDiffOn ℝ ∞ f' U' → ∀ x ∈ U,
  ‖covariantDeriv e (0 : Connection ℝ) (f' ∘ ψ) x‖ = ‖covariantDeriv e' (0 : Connection ℝ) f' (ψ x)‖ ∧ e.scalarCurvature x = e'.scalarCurvature (ψ x) ∧
  ((∀ᶠ y in 𝓝 x, IsOrientedOrthogonalNormalizingIf (O y) True) → ‖e.connectionFormJKPart x‖ = ‖e'.connectionFormJKPart (ψ x)‖ ∧
    ‖e.twistSelfDualCurvature (e.scaledComplexGradient (1 / 4) (f' ∘ ψ)) x - unitSelfDualI‖ = ‖e'.twistSelfDualCurvature (e'.scaledComplexGradient (1 / 4) f') (ψ x) - unitSelfDualI‖ ∧
    ‖e.twistAntiSelfDualCurvature (e.scaledComplexGradient (1 / 4) (f' ∘ ψ)) x‖ = ‖e'.twistAntiSelfDualCurvature (e'.scaledComplexGradient (1 / 4) f') (ψ x)‖)

def CurvatureConditionIsLocal : Prop := ∀ {e e' : Frame} {f f' : RealFourSpace → ℝ} {x : RealFourSpace} (ε : ℝ), e =ᶠ[𝓝 x] e' → f =ᶠ[𝓝 x] f' →
  (e.IsApproxParallelComplexStructureAt f ε x ↔ e'.IsApproxParallelComplexStructureAt f' ε x)

def AreaFormulaInequalities : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜) (Ω : Set X) W ψ e O, G.IsLocalIsometry Ω W ψ e O →
  ∀ D, MeasurableSet D → D ⊆ W →
  G.frameVolumeMeasure (ψ '' D) ≤ ∫⁻ x in D, ENNReal.ofReal (e.volumeDensity x) ∧
  ∀ (m : ℕ) (u : X → ℝ≥0∞), Measurable u → MultiplicityLe ψ D m →
    ∫⁻ x in D, u (ψ x) * ENNReal.ofReal (e.volumeDensity x) ≤ m * ∫⁻ p, u p ∂G.frameVolumeMeasure

def QuantitativeControlOfChartsAtTime : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {ι : Type} (F : LocalFrameSystem X ι) (Ω Y : Set X) {P : QuaternionicRepresentation 2 2 RepresentationSpace} {𝒜 : FiniteAtlas X}
    {B : LiftedPrincipalBundle P 𝒜} (S : ConformalStructureData B) (s : ℝ) (ζ : X → ℝ) (C R W ε v : ℝ), IsOpen Ω → B.HasDiagonalTransitions → B.NormalizesImagIOn Ω →
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ S.conformalFactor → ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ S.cutoff → ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ S.depth →
    1 ≤ C → (0 ≤ R ∨ Y = univ) → 0 ≤ W → (∀ i, ∃ O, S.metric.frameGeometry.IsLocalIsometry Ω (F.domain i) (F.parametrization i) (F.frame i s) O) →
  (IsAdmissibleInCharts F Ω Y s S.conformalFactor S.cutoff S.depth ζ C R W ε v → S.QuantitativeControl Ω Y ζ (2 * C ^ 2) R W ε v) ∧
  (∀ T c, F.VolumeLe Ω s T c → (S.metric.frameGeometry.frameVolumeMeasure T).toReal ≤ c) ∧
  ∀ c, F.TotalVolumeGe Ω s c → c ≤ (S.metric.frameGeometry.frameVolumeMeasure univ).toReal

end MonopoleEquations
