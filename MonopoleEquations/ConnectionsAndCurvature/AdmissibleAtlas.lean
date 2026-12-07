import MonopoleEquations.ConnectionsAndCurvature.FiniteAtlasOrthonormalFrame
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

structure FiniteAtlas.IsPartitionOfUnity (𝒜 : FiniteAtlas X) (χ : Fin 𝒜.numCharts → X → ℝ) : Prop where
  contMDiff : ∀ a, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (χ a)
  nonneg : ∀ a p, 0 ≤ χ a p
  tsupport_subset : ∀ a, tsupport (χ a) ⊆ (𝒜.chart a).source
  sum_eq_one : ∀ p, ∑ a, χ a p = 1

def FiniteAtlas.IsContinuous (𝒜 : FiniteAtlas X) (f : 𝒜.LocalFamily ℝ) : Prop :=
  𝒜.IsCompatible f ∧ ∀ a, ContinuousOn (f a) (𝒜.chartTarget a)

def FiniteAtlas.chartTargetOver (𝒜 : FiniteAtlas X) (Ω : Set X) (a : Fin 𝒜.numCharts) : Set RealFourSpace := 𝒜.chartTarget a ∩ (𝒜.chart a).symm ⁻¹' Ω

def FiniteAtlas.Refines (𝒜' 𝒜 : FiniteAtlas X) (τ : Fin 𝒜'.numCharts → Fin 𝒜.numCharts) : Prop :=
  ∀ j, (𝒜'.chart j).source ⊆ (𝒜.chart (τ j)).source ∧ (𝒜'.chart j : X → RealFourSpace) = 𝒜.chart (τ j) ∧
    ((𝒜'.chart j).symm : RealFourSpace → X) = (𝒜.chart (τ j)).symm

def TransitionCocycle.IsConstantBundleMap {𝒜 : FiniteAtlas X} (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W') (L : W →L[ℝ] W') : Prop :=
  ∀ a b, ∀ x ∈ 𝒜.overlap a b, κ' a b x ∘L L = L ∘L κ a b x

structure FiniteAtlas.IsAdmissible (𝒜 : FiniteAtlas X) : Prop where
  isOpen_chartTarget : ∀ a, IsOpen (𝒜.chartTarget a)
  isOpen_overlap : ∀ a b, IsOpen (𝒜.overlap a b)
  overlap_subset : ∀ a b, 𝒜.overlap a b ⊆ 𝒜.chartTarget a
  overlap_self : ∀ a, 𝒜.overlap a a = 𝒜.chartTarget a
  isOpen_chartImage : ∀ Ω, IsOpen Ω → ∀ a, IsOpen (𝒜.chartTargetOver Ω a)
  contDiffOn_transition : ∀ a b, ContDiffOn ℝ ∞ (𝒜.transition a b) (𝒜.overlap a b)
  transition_mem_overlap : ∀ a b, ∀ x ∈ 𝒜.overlap a b, 𝒜.transition a b x ∈ 𝒜.overlap b a
  transition_mem_overlap_of_mem_inter : ∀ a b c, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.overlap a c, 𝒜.transition a b x ∈ 𝒜.overlap b c
  transition_self : ∀ a, ∀ x ∈ 𝒜.chartTarget a, 𝒜.transition a a x = x
  transition_transition : ∀ a b c, ∀ x ∈ 𝒜.overlap a b, 𝒜.transition b c (𝒜.transition a b x) = 𝒜.transition a c x
  mem_chart_chartIndex_source : ∀ p, p ∈ (𝒜.chart (𝒜.chartIndex p)).source
  globalize_eq_apply_chart : ∀ {α : Type} {f : 𝒜.LocalFamily α}, 𝒜.IsCompatible f → ∀ a, ∀ p ∈ (𝒜.chart a).source,
    𝒜.globalize f p = f a (𝒜.chart a p)
  globalize_chart_symm : ∀ {α : Type} {f : 𝒜.LocalFamily α}, 𝒜.IsCompatible f → ∀ a, ∀ x ∈ 𝒜.chartTarget a,
    𝒜.globalize f ((𝒜.chart a).symm x) = f a x
  globalize_congr : ∀ {α : Type} {f g : 𝒜.LocalFamily α}, 𝒜.EqOnTargets f g → 𝒜.globalize f = 𝒜.globalize g
  isCompatible_localize : ∀ {α : Type} (f : X → α), 𝒜.IsCompatible (𝒜.localize f)
  globalize_localize : ∀ {α : Type} (f : X → α), 𝒜.globalize (𝒜.localize f) = f
  continuous_globalize : ∀ {f : 𝒜.LocalFamily ℝ}, 𝒜.IsContinuous f → Continuous (𝒜.globalize f)
  continuous_localize : ∀ {f : X → ℝ}, Continuous f → 𝒜.IsContinuous (𝒜.localize f)
  isSmooth_localize : ∀ {f : X → ℝ}, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f → 𝒜.IsSmooth (𝒜.localize f)
  contMDiff_globalize : ∀ {f : 𝒜.LocalFamily ℝ}, 𝒜.IsCompatible f → 𝒜.IsSmooth f → ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (𝒜.globalize f)
  exists_isPartitionOfUnity : ∃ χ, 𝒜.IsPartitionOfUnity χ
  isCompact_image_chart : ∀ a, ∀ K, IsClosed K → K ⊆ (𝒜.chart a).source →
    IsCompact (𝒜.chart a '' K) ∧ 𝒜.chart a '' K ⊆ 𝒜.chartTarget a
  exists_compact_shrinking : ∃ K : Fin 𝒜.numCharts → Set RealFourSpace, (∀ a, IsCompact (K a) ∧ K a ⊆ 𝒜.chartTarget a) ∧
    ∀ p, ∃ a, p ∈ (𝒜.chart a).source ∧ 𝒜.chart a p ∈ interior (K a)
  exists_forall_le : ∀ {f : 𝒜.LocalFamily ℝ}, 𝒜.IsContinuous f → ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∃ b, ∃ y ∈ 𝒜.chartTarget b,
    ∀ c, ∀ z ∈ 𝒜.chartTarget c, f c z ≤ f b y

variable [MeasurableSpace X] {𝒜 : FiniteAtlas X}
structure OrthonormalFrameMetric.IntegralProperties (G : OrthonormalFrameMetric 𝒜) : Prop where
  isFiniteMeasure_volume : IsFiniteMeasure G.frameVolumeMeasure
  isOpenPosMeasure_volume : G.frameVolumeMeasure.IsOpenPosMeasure
  integrable_globalize : ∀ {f : 𝒜.LocalFamily ℝ}, 𝒜.IsContinuous f → Integrable (𝒜.globalize f) G.frameVolumeMeasure
  integral_eq_setIntegral_chart_of_tsupport_subset : ∀ a {f : X → ℝ}, Continuous f → tsupport f ⊆ (𝒜.chart a).source →
    ∫ p, f p ∂G.frameVolumeMeasure = ∫ x in 𝒜.chartTarget a, f ((𝒜.chart a).symm x) * (G.frame a).volumeDensity x
  lintegral_eq_lintegral_chart : ∀ a {f : X → ENNReal}, Measurable f → ∀ {S : Set X}, MeasurableSet S →
    S ⊆ (𝒜.chart a).source → ∫⁻ p in S, f p ∂G.frameVolumeMeasure =
      ∫⁻ x in 𝒜.chart a '' S, f ((𝒜.chart a).symm x) * ENNReal.ofReal ((G.frame a).volumeDensity x)
  integral_eq_sum_partitionOfUnity : ∀ {χ}, 𝒜.IsPartitionOfUnity χ → ∀ {f : 𝒜.LocalFamily ℝ}, 𝒜.IsContinuous f →
    G.integral f = ∑ a, ∫ x in 𝒜.chartTarget a, χ a ((𝒜.chart a).symm x) * f a x * (G.frame a).volumeDensity x
  int_eq_setIntegral_chart_of_isCompact : ∀ a {f : 𝒜.LocalFamily ℝ}, 𝒜.IsContinuous f → ∀ {K : Set RealFourSpace}, IsCompact K → K ⊆ 𝒜.chartTarget a →
    (∀ p, p ∉ (𝒜.chart a).symm '' K → 𝒜.globalize f p = 0) →
    G.integral f = ∫ x in 𝒜.chartTarget a, f a x * (G.frame a).volumeDensity x
  integral_congr : ∀ {f g : 𝒜.LocalFamily ℝ}, 𝒜.EqOnTargets f g → G.integral f = G.integral g
  integral_add : ∀ {f g : 𝒜.LocalFamily ℝ}, 𝒜.IsContinuous f → 𝒜.IsContinuous g →
    G.integral (fun a x => f a x + g a x) = G.integral f + G.integral g
  integral_sub : ∀ {f g : 𝒜.LocalFamily ℝ}, 𝒜.IsContinuous f → 𝒜.IsContinuous g →
    G.integral (fun a x => f a x - g a x) = G.integral f - G.integral g
  integral_const_mul : ∀ (c : ℝ) (f : 𝒜.LocalFamily ℝ), G.integral (fun a x => c * f a x) = c * G.integral f
  integral_finset_sum : ∀ {ι : Type} (s : Finset ι) {f : ι → 𝒜.LocalFamily ℝ}, (∀ i ∈ s, 𝒜.IsContinuous (f i)) →
    G.integral (fun a x => ∑ i ∈ s, f i a x) = ∑ i ∈ s, G.integral (f i)
  integral_nonneg : ∀ {f : 𝒜.LocalFamily ℝ}, (∀ a, ∀ x ∈ 𝒜.chartTarget a, 0 ≤ f a x) → 0 ≤ G.integral f
  integral_mono : ∀ {f g : 𝒜.LocalFamily ℝ}, 𝒜.IsContinuous f → 𝒜.IsContinuous g → (∀ a, ∀ x ∈ 𝒜.chartTarget a, f a x ≤ g a x) →
    G.integral f ≤ G.integral g
  eq_zero_of_integral_nonpos : ∀ {f : 𝒜.LocalFamily ℝ}, 𝒜.IsContinuous f → (∀ a, ∀ x ∈ 𝒜.chartTarget a, 0 ≤ f a x) → G.integral f ≤ 0 →
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, f a x = 0
  integral_mul_sq_le_mul_integral_sq : ∀ {f g : 𝒜.LocalFamily ℝ}, 𝒜.IsContinuous f → 𝒜.IsContinuous g →
    G.integral (fun a x => f a x * g a x) ^ 2 ≤
      G.integral (fun a x => f a x ^ 2) * G.integral (fun a x => g a x ^ 2)
end

def AtlasPropertiesHold : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] (𝒜 : FiniteAtlas X), 𝒜.IsAdmissible

def VolumeRestrictChartEq : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜) (a : Fin 𝒜.numCharts),
  G.frameVolumeMeasure.restrict (𝒜.chart a).source = Measure.map (𝒜.chart a).symm
    ((volume.restrict (𝒜.chartTarget a)).withDensity fun x => ENNReal.ofReal ((G.frame a).volumeDensity x))

def IntegralPropertiesHold : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜), G.IntegralProperties

def VolumeScalarCurvatureDependOnMetric : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 𝒜' : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜) (G' : OrthonormalFrameMetric 𝒜'),
  G.metricInner = G'.metricInner →
    (∀ a b, (G.frame a).IsLocalIsometry (𝒜.mapOverlap 𝒜' id Set.univ a b) (G'.frame b) (𝒜'.chartTarget b) (𝒜.mapInCoords 𝒜' id a b)
      fun x => (G'.frame b).coframe (𝒜.mapInCoords 𝒜' id a b x) ∘L fderiv ℝ (𝒜.mapInCoords 𝒜' id a b) x ∘L G.frame a x) ∧
    G.frameVolumeMeasure = G'.frameVolumeMeasure ∧ 𝒜.globalize G.scalarCurvature = 𝒜'.globalize G'.scalarCurvature

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
structure TransitionCocycle.SmoothSectionCalculus (G : OrthonormalFrameMetric 𝒜) (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W') : Prop where
  transitionRotation_self : ∀ a, ∀ x ∈ 𝒜.chartTarget a, G.transitionRotation a a x = 1
  transitionRotation_cocycle : ∀ a b c, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.overlap a c, G.transitionRotation b c (𝒜.transition a b x) * G.transitionRotation a b x = G.transitionRotation a c x
  trivial_isOrthogonalCocycle : (TransitionCocycle.trivial 𝒜 W).IsOrthogonalCocycle
  cotangentTensor_isOrthogonalCocycle : κ.IsOrthogonalCocycle → (κ.cotangentTensor G).IsOrthogonalCocycle
  isOrthogonalCocycle_cotangentTensorPow : κ.IsOrthogonalCocycle → ∀ k, (κ.cotangentTensorPow G k).IsOrthogonalCocycle
  orthogonalSum_isOrthogonalCocycle : κ.IsOrthogonalCocycle → κ'.IsOrthogonalCocycle → (κ.orthogonalSum κ').IsOrthogonalCocycle
  inner_apply_apply_eq : κ.IsOrthogonalCocycle → ∀ a b, ∀ x ∈ 𝒜.overlap a b, ∀ v w, ⟪κ a b x v, κ a b x w⟫ = ⟪v, w⟫
  apply_mul_apply_transition_eq_one : κ.IsOrthogonalCocycle → ∀ a b, ∀ x ∈ 𝒜.overlap a b, κ a b x * κ b a (𝒜.transition a b x) = 1 ∧
    κ b a (𝒜.transition a b x) * κ a b x = 1
  isSmoothSection_zero : κ.IsSmoothSection 0
  isSmoothSection_add : ∀ {u v}, κ.IsSmoothSection u → κ.IsSmoothSection v → κ.IsSmoothSection fun a x => u a x + v a x
  isSmoothSection_sub : ∀ {u v}, κ.IsSmoothSection u → κ.IsSmoothSection v → κ.IsSmoothSection fun a x => u a x - v a x
  isSmoothSection_neg : ∀ {u}, κ.IsSmoothSection u → κ.IsSmoothSection fun a x => -u a x
  isSmoothSection_smul : ∀ {f : 𝒜.LocalFamily ℝ} {u}, 𝒜.IsCompatible f → 𝒜.IsSmooth f → κ.IsSmoothSection u → κ.IsSmoothSection fun a x => f a x • u a x
  isSmoothSection_congr : ∀ {u v}, κ.IsSmoothSection u → 𝒜.EqOnTargets v u → κ.IsSmoothSection v
  isSmoothSection_indicatorTarget : ∀ {u}, κ.IsSmoothSection u → κ.IsSmoothSection (𝒜.indicatorTarget u)
  isSmoothSection_map : ∀ {L u}, κ.IsConstantBundleMap κ' L → κ.IsSmoothSection u → κ'.IsSmoothSection fun a x => L (u a x)
  hom_cotangentTensorMap : ∀ {L}, κ.IsConstantBundleMap κ' L → (κ.cotangentTensor G).IsConstantBundleMap (κ'.cotangentTensor G) (pullbackTensorMap 1 L)
  isSmoothSection_pair : ∀ {u v}, κ.IsSmoothSection u → κ'.IsSmoothSection v →
    (κ.orthogonalSum κ').IsSmoothSection fun a x => WithLp.toLp 2 (u a x, v a x)
  hom_orthogonalSumFst : κ.orthogonalSum κ' |>.IsConstantBundleMap κ (orthogonalSumFst W W')
  hom_orthogonalSumSnd : κ.orthogonalSum κ' |>.IsConstantBundleMap κ' (orthogonalSumSnd W W')
  isSmooth_inner : κ.IsOrthogonalCocycle → ∀ {u v}, κ.IsSmoothSection u → κ.IsSmoothSection v →
    𝒜.IsContinuous (fun a x => ⟪u a x, v a x⟫) ∧ 𝒜.IsSmooth fun a x => ⟪u a x, v a x⟫
  isSmooth_norm_sq : κ.IsOrthogonalCocycle → ∀ {u}, κ.IsSmoothSection u → 𝒜.IsContinuous (fun a x => ‖u a x‖) ∧
    𝒜.IsContinuous (fun a x => ‖u a x‖ ^ 2) ∧ 𝒜.IsSmooth fun a x => ‖u a x‖ ^ 2
  trivial_isSmoothSection_iff : ∀ {f : 𝒜.LocalFamily W}, (TransitionCocycle.trivial 𝒜 W).IsSmoothSection f ↔ 𝒜.IsSmooth f ∧ 𝒜.IsCompatible f
  exists_isSmoothSection_extend_zero : κ.IsOrthogonalCocycle → ∀ a {u : RealFourSpace → W} {K : Set RealFourSpace}, ContDiffOn ℝ ∞ u (𝒜.chartTarget a) → IsCompact K →
    K ⊆ 𝒜.chartTarget a → (∀ x ∈ 𝒜.chartTarget a, x ∉ K → u x = 0) → ∃ s, κ.IsSmoothSection s ∧ Set.EqOn (s a) u (𝒜.chartTarget a) ∧
      ∀ b, ∀ x ∈ 𝒜.chartTarget b, (𝒜.chart b).symm x ∉ (𝒜.chart a).symm '' K → s b x = 0

structure TransitionCocycle.MetricConnectionCalculus (G : OrthonormalFrameMetric 𝒜) (κ : TransitionCocycle 𝒜 W) (Γ : Fin 𝒜.numCharts → Connection W) (κ' : TransitionCocycle 𝒜 W')
    (Γ' : Fin 𝒜.numCharts → Connection W') : Prop where
  cotangentTensor_isMetricConnection : (κ.cotangentTensor G).IsMetricConnection G fun a => (Γ a).cotangentTensor (G.frame a)
  isMetricConnection_cotangentTensorPow : ∀ k, (κ.cotangentTensorPow G k).IsMetricConnection G fun a => (Γ a).cotangentTensorPow (G.frame a) k
  orthogonalSum_isMetricConnection : κ'.IsMetricConnection G Γ' → (κ.orthogonalSum κ').IsMetricConnection G fun a => (Γ a).orthogonalSum (Γ' a)
  isSmoothSection_covariantDeriv : ∀ {u}, κ.IsSmoothSection u → (κ.cotangentTensor G).IsSmoothSection fun a => covariantDeriv (G.frame a) (Γ a) (u a)
  isSmoothSection_secondCovariantDeriv : ∀ {u}, κ.IsSmoothSection u → ((κ.cotangentTensor G).cotangentTensor G).IsSmoothSection fun a => iteratedCovariantDerivTwo (G.frame a) (Γ a) (u a)
  isSmoothSection_iteratedCovariantDerivTensor : ∀ {u}, κ.IsSmoothSection u → ∀ k, (κ.cotangentTensorPow G k).IsSmoothSection fun a => iteratedCovariantDerivTensor (G.frame a) (Γ a) k (u a)
  isSmoothSection_divergence : ∀ {w}, (κ.cotangentTensor G).IsSmoothSection w → κ.IsSmoothSection fun a => divergence (G.frame a) (Γ a) (w a)
  isSmoothSection_traceSecondCovariantDeriv : ∀ {u}, κ.IsSmoothSection u → κ.IsSmoothSection fun a => divCovariantDeriv (G.frame a) (Γ a) (u a)
  isSmoothSection_firstOrderOperator : ∀ {γ : Fin 4 → (W →L[ℝ] W')}, (κ.cotangentTensor G).IsConstantBundleMap κ' (principalSymbol γ) → ∀ {u}, κ.IsSmoothSection u →
    κ'.IsSmoothSection fun a => covariantFirstOrderOperator (G.frame a) (Γ a) γ (u a)
  hom_principalSymbol_adjoint : κ'.IsOrthogonalCocycle → ∀ {γ : Fin 4 → (W →L[ℝ] W')} {γs : Fin 4 → (W' →L[ℝ] W)},
    (∀ i v w, ⟪γ i v, w⟫ = ⟪v, γs i w⟫) → (κ.cotangentTensor G).IsConstantBundleMap κ' (principalSymbol γ) → (κ'.cotangentTensor G).IsConstantBundleMap κ (principalSymbol γs)
  isSmoothSection_curvature : ∀ {u}, κ.IsSmoothSection u → ((κ.cotangentTensor G).cotangentTensor G).IsSmoothSection fun a x =>
    WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => curvature (G.frame a) (Γ a) x i j (u a x)
end

def HasSmoothSectionCalculus : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
    (κ : TransitionCocycle 𝒜 W) (κ' : TransitionCocycle 𝒜 W'), TransitionCocycle.SmoothSectionCalculus G κ κ'

def HasMetricConnectionCalculus : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜),
  (𝒜.IsContinuous G.scalarCurvature ∧ 𝒜.IsSmooth G.scalarCurvature) ∧
  (∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
    (TransitionCocycle.trivial 𝒜 W).IsMetricConnection G 0) ∧
  ∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
    (κ : TransitionCocycle 𝒜 W) (Γ : Fin 𝒜.numCharts → Connection W) (κ' : TransitionCocycle 𝒜 W') (Γ' : Fin 𝒜.numCharts → Connection W'),
    κ.IsOrthogonalCocycle → κ.IsMetricConnection G Γ → TransitionCocycle.MetricConnectionCalculus G κ Γ κ' Γ'

def IntegralDivergenceEqZero : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜) (w : 𝒜.LocalFamily RealFourSpace),
  ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G).IsSmoothSection w → G.integral (fun a => divergence (G.frame a) (0 : Connection ℝ) (w a)) = 0

def IntegrationByPartsIdentities : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (κ : TransitionCocycle 𝒜 W) (Γ : Fin 𝒜.numCharts → Connection W), κ.IsOrthogonalCocycle → κ.IsMetricConnection G Γ →
  (∀ u w, κ.IsSmoothSection u → (κ.cotangentTensor G).IsSmoothSection w →
    G.integral (fun a x => ⟪covariantDeriv (G.frame a) (Γ a) (u a) x, w a x⟫) =
      -G.integral fun a x => ⟪u a x, divergence (G.frame a) (Γ a) (w a) x⟫) ∧
  (∀ u v, κ.IsSmoothSection u → κ.IsSmoothSection v →
    G.integral (fun a x => ⟪divCovariantDeriv (G.frame a) (Γ a) (u a) x, v a x⟫) =
      -G.integral fun a x => ⟪covariantDeriv (G.frame a) (Γ a) (u a) x, covariantDeriv (G.frame a) (Γ a) (v a) x⟫) ∧
  ∀ {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
    (κ' : TransitionCocycle 𝒜 W') (Γ' : Fin 𝒜.numCharts → Connection W') (γ : Fin 4 → (W →L[ℝ] W'))
    (γs : Fin 4 → (W' →L[ℝ] W)), κ'.IsOrthogonalCocycle → κ'.IsMetricConnection G Γ' → (κ.cotangentTensor G).IsConstantBundleMap κ' (principalSymbol γ) →
    (∀ a, HasParallelAnticommutingSymbol (G.frame a) (𝒜.chartTarget a) (Γ a) (Γ' a) γ γs) → ∀ u v, κ.IsSmoothSection u → κ'.IsSmoothSection v →
    G.integral (fun a x => ⟪covariantFirstOrderOperator (G.frame a) (Γ a) γ (u a) x, v a x⟫) =
      -G.integral fun a x => ⟪u a x, covariantFirstOrderOperator (G.frame a) (Γ' a) γs (v a) x⟫

def ExistsFineRefinement : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] (𝒜 : FiniteAtlas X) {ι : Type} (O : ι → Set X),
  (∀ i, IsOpen (O i)) → (∀ p, ∃ i, p ∈ O i) → ∃ (𝒜' : FiniteAtlas X) (τ : Fin 𝒜'.numCharts → Fin 𝒜.numCharts),
    𝒜'.Refines 𝒜 τ ∧ ∀ j, (∃ i, closure (𝒜'.chart j).source ⊆ O i) ∧
      closure (𝒜'.chart j).source ⊆ (𝒜.chart (τ j)).source ∧ ∃ x ρ, 0 < ρ ∧ 𝒜'.chartTarget j = Metric.ball x ρ

def ExistsRefinementSmallOverlaps : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] (𝒜 : FiniteAtlas X) (N : Fin 𝒜.numCharts → Fin 𝒜.numCharts → RealFourSpace → Set RealFourSpace),
  (∀ a b, ∀ x ∈ 𝒜.overlap a b, N a b x ∈ 𝓝 x) → ∃ (𝒜' : FiniteAtlas X) (τ : Fin 𝒜'.numCharts → Fin 𝒜.numCharts),
    𝒜'.Refines 𝒜 τ ∧ ∀ j l, 𝒜'.overlap j l = ∅ ∨ ∃ x ∈ 𝒜.overlap (τ j) (τ l), 𝒜'.overlap j l ⊆ N (τ j) (τ l) x

end MonopoleEquations
