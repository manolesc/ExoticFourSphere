import MonopoleEquations.PhaseTransitionEnergy.PhaseTransitionCutoffData
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

structure LiftedPrincipalBundle.IsContinuousSignBranch {Z : Type} [TopologicalSpace Z] (B : LiftedPrincipalBundle P 𝒜) (ψ : Z → X) (Q : Set Z)
    (σ : Fin 𝒜.numCharts → Z → ℝ) : Prop where
  eq_one_or_eq_neg_one : ∀ a, ∀ z ∈ Q, ψ z ∈ (𝒜.chart a).source → σ a z = 1 ∨ σ a z = -1
  continuousOn : ∀ a, ContinuousOn (σ a) (Q ∩ ψ ⁻¹' (𝒜.chart a).source)
  eq_mul_conjImagISign : ∀ a b, ∀ z ∈ Q, ψ z ∈ (𝒜.chart a).source → ψ z ∈ (𝒜.chart b).source →
    σ b z = σ a z * conjImagISign (B.liftedTransition a b (𝒜.chart a (ψ z))).1

structure CompatibleMetric.IsControlledMap {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (M : CompatibleMetric B) (Ω : Set X) (ζ : X → ℝ)
    (ψ : Z → X) (Q K : Set Z) (C : ℝ) : Prop where
  isOpen : IsOpen Q
  subset : K ⊆ Q
  continuousOn : ContinuousOn ψ Q
  mapsTo : ∀ z ∈ Q, ψ z ∈ Ω
  cutoff_eq_one : ∀ z ∈ K, ζ (ψ z) = 1
  contDiffOn_chart_comp : ∀ a, ContDiffOn ℝ 1 (𝒜.chart a ∘ ψ) (Q ∩ ψ ⁻¹' (𝒜.chart a).source)
  norm_coframe_fderiv_le : ∀ a, ∀ z ∈ K, ψ z ∈ (𝒜.chart a).source → ∀ v,
    ‖(M.frame a).coframe (𝒜.chart a (ψ z)) (fderiv ℝ (𝒜.chart a ∘ ψ) z v)‖ ≤ C * ‖v‖

structure CompatibleMetric.SignReversingLineFamily [MeasurableSpace X] (M : CompatibleMetric B) (Ω : Set X) (ζ : X → ℝ) (K₀ K : Set RealFourSpace) (C l : ℝ) where
  baseMap : RealFourSpace → X
  embeddingDomain : Set RealFourSpace
  embeddingSign : Fin 𝒜.numCharts → RealFourSpace → ℝ
  fit_embedding : M.IsControlledMap Ω ζ baseMap embeddingDomain K C
  branch_embedding : B.IsContinuousSignBranch baseMap embeddingDomain embeddingSign
  map_embedding_le_smul_volume : Measure.map baseMap (volume.restrict K) ≤ ENNReal.ofReal C • M.frameGeometry.frameVolumeMeasure
  ParamSpace : Type
  paramMeasurableSpace : MeasurableSpace ParamSpace
  paramMeasure : @Measure ParamSpace paramMeasurableSpace
  isProbabilityMeasure_paramMeasure : @IsProbabilityMeasure ParamSpace paramMeasurableSpace paramMeasure
  length : ℝ
  two_le_length : 2 ≤ length
  lines : ℝ × ParamSpace → X
  lineSign : Fin 𝒜.numCharts → ℝ × ParamSpace → ℝ
  fit_lines : ∀ y, M.IsControlledMap Ω ζ (fun h => lines (h, y)) (Ioo 0 length) (Ioo 0 length) C
  branch_lines : ∀ y, B.IsContinuousSignBranch (fun h => lines (h, y)) (Ioo 0 length) fun a h => lineSign a (h, y)
  aemeasurable_lines : AEMeasurable lines ((volume.restrict (Ioo 0 length)).prod paramMeasure)
  map_lines_le_smul_volume : Measure.map lines ((volume.restrict (Ioo 0 length)).prod paramMeasure) ≤ ENNReal.ofReal (C / l) • M.frameGeometry.frameVolumeMeasure
  startCoord : ℝ × ParamSpace → RealFourSpace
  endCoord : ℝ × ParamSpace → RealFourSpace
  aemeasurable_startCoord : AEMeasurable startCoord ((volume.restrict (Ioo 0 1)).prod paramMeasure)
  aemeasurable_endCoord : AEMeasurable endCoord ((volume.restrict (Ioo (length - 1) length)).prod paramMeasure)
  map_startCoord_le_smul_volume : Measure.map startCoord ((volume.restrict (Ioo 0 1)).prod paramMeasure) ≤ ENNReal.ofReal C • volume
  map_endCoord_le_smul_volume : Measure.map endCoord ((volume.restrict (Ioo (length - 1) length)).prod paramMeasure) ≤ ENNReal.ofReal C • volume
  startCoord_mem_and_sign_eq : ∀ h ∈ Ioo (0 : ℝ) 1, ∀ y, startCoord (h, y) ∈ K₀ ∧ lines (h, y) = baseMap (startCoord (h, y)) ∧
    ∀ a, lines (h, y) ∈ (𝒜.chart a).source → lineSign a (h, y) = embeddingSign a (startCoord (h, y))
  endCoord_mem_and_sign_neg : ∀ h ∈ Ioo (length - 1) length, ∀ y, endCoord (h, y) ∈ K₀ ∧ lines (h, y) = baseMap (endCoord (h, y)) ∧
    ∀ a, lines (h, y) ∈ (𝒜.chart a).source → lineSign a (h, y) = -embeddingSign a (endCoord (h, y))

def FiniteAtlas.signedPullback {Z : Type} (𝒜 : FiniteAtlas X) (ψ : Z → X) (σ : Fin 𝒜.numCharts → Z → ℝ) (U : 𝒜.LocalFamily ℝ) (z : Z) : ℝ :=
  σ (𝒜.chartIndex (ψ z)) z * 𝒜.globalize U (ψ z)
end

def BallL1OscillationBound : Prop := ∀ (x : RealFourSpace) (ρ : ℝ), 0 < ρ → ∃ C : ℝ, 0 < C ∧ ∀ (W' : Set RealFourSpace) (u : RealFourSpace → ℝ),
  IsOpen W' → Metric.closedBall x ρ ⊆ W' → ContDiffOn ℝ 1 u W' →
  ∫ y in Metric.closedBall x ρ, ∫ z in Metric.closedBall x ρ, |u y - u z| ≤
    C * ∫ y in Metric.closedBall x ρ, ‖fderiv ℝ u y‖

def BallSignApproximation : Prop := ∀ (x : RealFourSpace) (ρ : ℝ), 0 < ρ → ∃ C : ℝ, 0 < C ∧ ∀ (W' : Set RealFourSpace) (u : RealFourSpace → ℝ),
  IsOpen W' → Metric.closedBall x ρ ⊆ W' → ContDiffOn ℝ 1 u W' → (∀ y ∈ Metric.closedBall x ρ, |u y| ≤ 1) →
  ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∫ y in Metric.closedBall x ρ, |u y - s| ≤
    C * ∫ y in Metric.closedBall x ρ, (‖fderiv ℝ u y‖ + (1 - u y ^ 2))

def SignApproximationOn (K₀ K : Set RealFourSpace) (C : ℝ) : Prop := ∀ (W' : Set RealFourSpace) (u : RealFourSpace → ℝ),
  IsOpen W' → K ⊆ W' → ContDiffOn ℝ 1 u W' → (∀ y ∈ K, |u y| ≤ 1) →
  ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∫ y in K₀, |u y - s| ≤ C * ∫ y in K, (‖fderiv ℝ u y‖ + (1 - u y ^ 2))

def ExistsSignApproximationEnlargement : Prop := ∀ W K₀ : Set RealFourSpace, IsOpen W → IsPreconnected W → IsCompact K₀ → K₀ ⊆ W →
  ∃ (K : Set RealFourSpace) (C : ℝ), IsCompact K ∧ K₀ ⊆ K ∧ K ⊆ W ∧ 0 < C ∧ SignApproximationOn K₀ K C

def SignedPullbackProperties : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {Z : Type} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {Ω : Set X} {ζ : X → ℝ} {ψ : Z → X} {Q K : Set Z} {C : ℝ} {σ : Fin 𝒜.numCharts → Z → ℝ}
    {U : 𝒜.LocalFamily ℝ}, IsOpen Ω → B.NormalizesImagIOn Ω → 0 ≤ C → M.IsControlledMap Ω ζ ψ Q K C → B.IsContinuousSignBranch ψ Q σ → B.IsOddBoundedSmooth Ω U →
  ContDiffOn ℝ 1 (𝒜.signedPullback ψ σ U) Q ∧ (∀ z ∈ Q, |𝒜.signedPullback ψ σ U z| ≤ 1) ∧
    (∀ a, ∀ z ∈ Q, ψ z ∈ (𝒜.chart a).source → 𝒜.signedPullback ψ σ U z = σ a z * U a (𝒜.chart a (ψ z))) ∧
    ∀ z ∈ K, ‖fderiv ℝ (𝒜.signedPullback ψ σ U) z‖ + (1 - 𝒜.signedPullback ψ σ U z ^ 2) ≤
      (C + 1) * 𝒜.globalize (M.cutoffPhaseTransitionDensity ζ U) (ψ z)

def PhaseTransitionCostOfLineFamily : Prop := ∀ (K₀ K : Set RealFourSpace) (C₀ C : ℝ), IsCompact K₀ → IsCompact K → K₀ ⊆ K → 0 < C₀ →
    SignApproximationOn K₀ K C₀ → 0 < C → ∃ c : ℝ, 0 < c ∧
  ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {r s : ℕ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {Ω : Set X} {ζ : X → ℝ}
    {l : ℝ}, IsOpen Ω → B.NormalizesImagIOn Ω → Continuous ζ → tsupport ζ ⊆ Ω → 0 < l → l ≤ 1 →
    Nonempty (M.SignReversingLineFamily Ω ζ K₀ K C l) → M.HasPhaseTransitionCost Ω ζ (c * l)

def CutoffDataDependOnlyOnFrames : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X]
    {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}
    {r' s' : ℕ} {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] {P' : QuaternionicRepresentation r' s' V'}
    {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {B' : LiftedPrincipalBundle P' 𝒜} (M : CompatibleMetric B) (M' : CompatibleMetric B') {Ω : Set X} {ζ f : X → ℝ},
    M'.frame = M.frame → (∀ a b, ∀ x ∈ 𝒜.overlap a b, (B'.liftedTransition a b x).1 = (B.liftedTransition a b x).1) →
  (∀ C β ε ℓ, M.NearlyComplexCutoffData Ω ζ f C β ε ℓ → M'.NearlyComplexCutoffData Ω ζ f C β ε ℓ) ∧
    ∀ lam, M.HasPhaseTransitionCost Ω ζ lam → M'.HasPhaseTransitionCost Ω ζ lam

end MonopoleEquations
