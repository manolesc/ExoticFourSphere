import MonopoleEquations.BubbleTreeModels.AdmissibleComponentBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SampleFunctionalBounds

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem exists_bound_evalSampleFunctional_chartPairing [Fact IntegralPropertiesHold] [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] (h𝒜 : 𝒜.IsAdmissible) (hP : P.IsQuaternionicUnitary)
    (hst : 𝒜.HasConvexCharts) {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V) (C : ChartCutoffs 𝒜) (σ : BubbleTreeShape 𝒜)
    (a : Fin 𝒜.numCharts) (R : ℝ) {φ : RealFourSpace → ℝ} (hφ : IsSmoothTestFunction φ) (v : V) :
    ∃ b, ∀ (ε₀ : ℝ) (k : ℕ) (T : BubbleTree B p.numWords k), T.IsAdmissible 𝒟 ε₀ → |T.configuration.time| ≤ R →
      ∀ as (θ : σ.ParameterSpace r s) j, T.weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 →
        |T.evalSampleFunctional 𝒟.metric C σ as θ j (LinearCoordinate.chartPairing a φ v)| ≤ b := by
  obtain ⟨D, Vb, hD, hVb, -, hest⟩ := exists_integral_outerCutoff_sq_mul_norm_sq_le (V := V) h𝒜 𝒟 C a R
  refine ⟨((∫ z, φ z ^ 2) + ‖v‖ ^ 2 * D) / 2, fun ε₀ k T hT hR as θ j hw => ?_⟩
  have hip := norm_sq_components_le_one_of_isAdmissible 𝒟 T hT j
  have hχs : (T.baseComponent j).1 ∈ T.bundle.1.negativeActionCocycle.smoothSections := (hT.component_mem j).1.1
  obtain ⟨hI, hle⟩ := hest (T.bundle.metric 𝒟.metric T.configuration.time).frameGeometry T.configuration.time hR rfl (T.baseComponent j).1
    ((hχs.1.1 a).continuousOn) (isContinuous_inner_self_of_mem_smoothSections hP hχs) hip.1
  have hwa := (cutoff_ne_zero_of_weightDensity_ne_zero T 𝒟.metric C σ as θ ε₀ hw).1 a
  have hF : Integrable fun z => (1 : ℝ) ^ 2 * ‖v‖ ^ 2 * (C.outerCutoff a (id z) ^ 2 * ‖(T.baseComponent j).1 a (id z)‖ ^ 2) := by
    simpa using hI.const_mul (‖v‖ ^ 2)
  have hu : ∀ z, C.outerCutoff a (id z) ≠ 0 →
      segmentParallelTransport (coordinatePotential ((𝒟.metric T.configuration.time).frame a) (T.configuration.configuration.potential a)) (θ.1 a).1 (id z) * (θ.1 a).2.1 ∈ unitary (GaugeAmbientAlgebra r s) := by
    intro z hz
    have hzU : z ∈ 𝒜.chartTarget a := mem_chartTarget_of_outerCutoff_ne_zero C hz
    have hex : ∃ x, x ∈ 𝒜.chartTarget a := ⟨z, hzU⟩
    rw [if_pos hex] at hwa
    have hyU := (outerCutoff_eq_one_of_innerCutoff_ne_zero C hwa).2.2
    have hA : ContDiffOn ℝ ∞ (coordinatePotential ((𝒟.metric T.configuration.time).frame a) (T.configuration.configuration.potential a)) (𝒜.chartTarget a) :=
      contDiffOn_coordinatePotential ((𝒟.metric T.configuration.time).frame_isSmoothOn a) (hT.isSolution.isSmoothConfiguration.isConnection.smooth a)
    exact mul_mem (segmentParallelTransport_mem_unitary (h𝒜.isOpen_chartTarget a) (hst a) hA hyU hzU) (θ.1 a).2.2
  have key := abs_sectionPairing_le hP (T.localModel 𝒟.metric C a none) (θ.1 a).1 (θ.1 a).2 id 1 ((T.baseComponent j).1 a) hφ v hu hF
  simp only [BubbleTree.evalSampleFunctional, BubbleTree.localModel]
  refine key.trans ?_
  rw [integral_const_mul]
  simp only [one_pow, one_mul, id, BubbleTree.localModel]
  have : ‖v‖ ^ 2 * ∫ x, C.outerCutoff a x ^ 2 * ‖(T.baseComponent j).1 a x‖ ^ 2 ≤ ‖v‖ ^ 2 * D :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  linarith

end SampleFunctionalBounds
end MonopoleEquations
