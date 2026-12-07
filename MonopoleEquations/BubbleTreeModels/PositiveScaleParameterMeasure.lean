import MonopoleEquations.BubbleTreeModels.ParameterSeparationBumps
open scoped ContDiff Topology RealInnerProductSpace ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
set_option synthInstance.maxHeartbeats 400000
namespace MonopoleEquations
namespace PositiveScaleParameterMeasure
variable {r s : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

def unrestrictedParameterMeasure (σ : BubbleTreeShape 𝒜) (H : InvariantProbabilityMeasures r s) : Measure (σ.ParameterSpace r s) :=
  (Measure.pi fun _ => volume.prod H.gaugeGroupMeasure).prod (Measure.pi fun _ => volume.prod (volume.prod (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure)))

def positiveScales (σ : BubbleTreeShape 𝒜) : Set (σ.ParameterSpace r s) := {θ | ∀ i, 0 < (θ.2 i).2.1}

theorem opensGenerateMeasurable_bubbleParameters : BorelSpace (BubbleParameters r s) := inferInstance

theorem opensGenerateMeasurable_parameterSpace (σ : BubbleTreeShape 𝒜) : BorelSpace (σ.ParameterSpace r s) := by
  have := opensGenerateMeasurable_bubbleParameters (r := r) (s := s)
  have : BorelSpace (Fin σ.numNodes → BubbleParameters r s) := Pi.borelSpace
  have : BorelSpace (Fin 𝒜.numCharts → RealFourSpace × GaugeGroup r s) := inferInstance
  have : SecondCountableTopology (Fin 𝒜.numCharts → RealFourSpace × GaugeGroup r s) := inferInstance
  exact Prod.borelSpace

theorem sFinite_finiteOnCompacts_openPos_unrestrictedMeasure (σ : BubbleTreeShape 𝒜) (H : InvariantProbabilityMeasures r s) : SFinite (unrestrictedParameterMeasure σ H) ∧ IsFiniteMeasureOnCompacts (unrestrictedParameterMeasure σ H) ∧
    (unrestrictedParameterMeasure σ H).IsOpenPosMeasure := by
  have := H.gaugeGroupMeasure_isInvariant_isProbability.2; have := H.unitQuaternionMeasure_isInvariant_isProbability.2; have := H.gaugeGroupMeasure_isInvariant_isProbability.1; have := H.unitQuaternionMeasure_isInvariant_isProbability.1
  have : SigmaFinite (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure) := inferInstance
  have : IsFiniteMeasureOnCompacts (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure) := inferInstance
  have : (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure).IsOpenPosMeasure := inferInstance
  have : SigmaFinite ((volume : Measure ℝ).prod (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure)) := inferInstance
  have : IsFiniteMeasureOnCompacts ((volume : Measure ℝ).prod (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure)) := inferInstance
  have : ((volume : Measure ℝ).prod (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure)).IsOpenPosMeasure := inferInstance
  have : SigmaFinite ((volume : Measure RealFourSpace).prod ((volume : Measure ℝ).prod (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure))) := inferInstance
  have : IsFiniteMeasureOnCompacts ((volume : Measure RealFourSpace).prod ((volume : Measure ℝ).prod (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure))) :=
    inferInstance
  have : ((volume : Measure RealFourSpace).prod ((volume : Measure ℝ).prod (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure))).IsOpenPosMeasure := inferInstance
  have : SigmaFinite ((volume : Measure RealFourSpace).prod H.gaugeGroupMeasure) := inferInstance
  have : IsFiniteMeasureOnCompacts ((volume : Measure RealFourSpace).prod H.gaugeGroupMeasure) := inferInstance
  have : ((volume : Measure RealFourSpace).prod H.gaugeGroupMeasure).IsOpenPosMeasure := inferInstance
  have : SigmaFinite (Measure.pi fun _ : Fin 𝒜.numCharts => (volume : Measure RealFourSpace).prod H.gaugeGroupMeasure) := inferInstance
  have : IsFiniteMeasureOnCompacts (Measure.pi fun _ : Fin 𝒜.numCharts => (volume : Measure RealFourSpace).prod H.gaugeGroupMeasure) := inferInstance
  have : (Measure.pi fun _ : Fin 𝒜.numCharts => (volume : Measure RealFourSpace).prod H.gaugeGroupMeasure).IsOpenPosMeasure :=
    Measure.pi.isOpenPosMeasure _
  have : SigmaFinite (Measure.pi fun _ : Fin σ.numNodes =>
    (volume : Measure RealFourSpace).prod ((volume : Measure ℝ).prod (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure))) := inferInstance
  have : IsFiniteMeasureOnCompacts (Measure.pi fun _ : Fin σ.numNodes =>
    (volume : Measure RealFourSpace).prod ((volume : Measure ℝ).prod (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure))) := inferInstance
  have : (Measure.pi fun _ : Fin σ.numNodes =>
    (volume : Measure RealFourSpace).prod ((volume : Measure ℝ).prod (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure))).IsOpenPosMeasure :=
    Measure.pi.isOpenPosMeasure _
  refine ⟨?_, ?_, ?_⟩ <;> unfold unrestrictedParameterMeasure <;> infer_instance

theorem sigmaFinite_prod_volume_invariantMeasures (H : InvariantProbabilityMeasures r s) :
    SigmaFinite ((volume : Measure RealFourSpace).prod ((volume : Measure ℝ).prod (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure))) := by
  have := H.gaugeGroupMeasure_isInvariant_isProbability.2; have := H.unitQuaternionMeasure_isInvariant_isProbability.2
  have : SigmaFinite (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure) := inferInstance
  have : SigmaFinite ((volume : Measure ℝ).prod (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure)) := inferInstance
  infer_instance

theorem sigmaFinite_prod_volume_restrict_Ioi_invariantMeasures (H : InvariantProbabilityMeasures r s) :
    SigmaFinite ((volume : Measure RealFourSpace).prod (((volume : Measure ℝ).restrict (Ioi 0)).prod (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure))) := by
  have := H.gaugeGroupMeasure_isInvariant_isProbability.2; have := H.unitQuaternionMeasure_isInvariant_isProbability.2
  have : SigmaFinite (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure) := inferInstance
  have : SigmaFinite (((volume : Measure ℝ).restrict (Ioi 0)).prod (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure)) := inferInstance
  infer_instance

theorem isOpen_positiveScales (σ : BubbleTreeShape 𝒜) : IsOpen (positiveScales σ : Set (σ.ParameterSpace r s)) := by
  have : (positiveScales σ : Set (σ.ParameterSpace r s)) = ⋂ i, {θ | 0 < (θ.2 i).2.1} := by ext; simp [positiveScales]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    (continuous_fst.comp (continuous_snd.comp ((continuous_apply i).comp continuous_snd)))

theorem positiveScales_eq (σ : BubbleTreeShape 𝒜) : (positiveScales σ : Set (σ.ParameterSpace r s)) =
    univ ×ˢ (univ.pi fun _ => univ ×ˢ (Ioi 0 ×ˢ univ)) := by
  ext θ; simp [positiveScales]

theorem parameterMeasure_eq_restrict_positiveScales (σ : BubbleTreeShape 𝒜) (H : InvariantProbabilityMeasures r s) : σ.parameterMeasure H = (unrestrictedParameterMeasure σ H).restrict (positiveScales σ) := by
  have := H.gaugeGroupMeasure_isInvariant_isProbability.2; have := H.unitQuaternionMeasure_isInvariant_isProbability.2; have := sigmaFinite_prod_volume_invariantMeasures H; have := sigmaFinite_prod_volume_restrict_Ioi_invariantMeasures H
  have := opensGenerateMeasurable_parameterSpace σ (r := r) (s := s)
  have : SigmaFinite ((volume : Measure RealFourSpace).prod H.gaugeGroupMeasure) := inferInstance
  have : SigmaFinite (Measure.pi fun _ : Fin 𝒜.numCharts => (volume : Measure RealFourSpace).prod H.gaugeGroupMeasure) := inferInstance
  have : SigmaFinite (Measure.pi fun _ : Fin σ.numNodes =>
    (volume : Measure RealFourSpace).prod ((volume : Measure ℝ).prod (H.unitQuaternionMeasure.prod H.gaugeGroupMeasure))) := inferInstance
  rw [positiveScales_eq, unrestrictedParameterMeasure, ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_pi_pi]
  unfold BubbleTreeShape.parameterMeasure
  congr 2
  funext i
  rw [← Measure.prod_restrict, Measure.restrict_univ, ← Measure.prod_restrict, Measure.restrict_univ]

theorem ae_mem_positiveScales (σ : BubbleTreeShape 𝒜) (H : InvariantProbabilityMeasures r s) : ∀ᵐ θ ∂σ.parameterMeasure H, θ ∈ positiveScales σ := by
  have := opensGenerateMeasurable_parameterSpace σ (r := r) (s := s)
  rw [parameterMeasure_eq_restrict_positiveScales]
  exact ae_restrict_mem (isOpen_positiveScales σ).measurableSet

theorem parameterMeasure_lt_top_of_isCompact (σ : BubbleTreeShape 𝒜) (H : InvariantProbabilityMeasures r s) {K : Set (σ.ParameterSpace r s)} (hK : IsCompact K) : σ.parameterMeasure H K < (⊤ : ℝ≥0∞) := by
  have := H.gaugeGroupMeasure_isInvariant_isProbability.2; have := H.unitQuaternionMeasure_isInvariant_isProbability.2; have := sigmaFinite_prod_volume_invariantMeasures H; have := sigmaFinite_prod_volume_restrict_Ioi_invariantMeasures H
  have := opensGenerateMeasurable_parameterSpace σ (r := r) (s := s)
  have := (sFinite_finiteOnCompacts_openPos_unrestrictedMeasure σ H).2.1
  rw [parameterMeasure_eq_restrict_positiveScales]
  exact lt_of_le_of_lt (Measure.restrict_le_self K) hK.measure_lt_top

theorem parameterMeasure_pos_of_isOpen (σ : BubbleTreeShape 𝒜) (H : InvariantProbabilityMeasures r s) {U : Set (σ.ParameterSpace r s)} (hU : IsOpen U) {θ₀ : σ.ParameterSpace r s}
    (h0 : θ₀ ∈ U) (hp : θ₀ ∈ positiveScales σ) : 0 < σ.parameterMeasure H U := by
  have := H.gaugeGroupMeasure_isInvariant_isProbability.2; have := H.unitQuaternionMeasure_isInvariant_isProbability.2; have := sigmaFinite_prod_volume_invariantMeasures H; have := sigmaFinite_prod_volume_restrict_Ioi_invariantMeasures H
  have := opensGenerateMeasurable_parameterSpace σ (r := r) (s := s); have := H.gaugeGroupMeasure_isInvariant_isProbability.1; have := H.unitQuaternionMeasure_isInvariant_isProbability.1
  have := (sFinite_finiteOnCompacts_openPos_unrestrictedMeasure σ H).2.2
  rw [parameterMeasure_eq_restrict_positiveScales, Measure.restrict_apply' (isOpen_positiveScales σ).measurableSet]
  exact (hU.inter (isOpen_positiveScales σ)).measure_pos _ ⟨θ₀, h0, hp⟩

end PositiveScaleParameterMeasure
end MonopoleEquations
