import MonopoleEquations.BubbleTreeModels.LeftRightMultiplicationDeterminant
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SampleFunctionalBounds

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V}

theorem exists_bound_evalSampleFunctional_vertexPairing [Fact IntegralPropertiesHold] [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] [Fact LeftRightMulIsDoubleCover] (h𝒜 : 𝒜.IsAdmissible) (hP : P.IsQuaternionicUnitary)
    (hst : 𝒜.HasConvexCharts) {B : LiftedPrincipalBundle P 𝒜} (𝒟 : DeformationPath B) (p : ThickeningChoice 𝒜 r s V) (C : ChartCutoffs 𝒜) (σ : BubbleTreeShape 𝒜)
    (i : Fin σ.numNodes) (R : ℝ) {φ : RealFourSpace → ℝ} (hφ : IsSmoothTestFunction φ) (v : V) :
    ∃ b, ∀ (ε₀ : ℝ) (k : ℕ) (T : BubbleTree B p.numWords k), T.IsAdmissible 𝒟 ε₀ → |T.configuration.time| ≤ R →
      ∀ as (θ : σ.ParameterSpace r s) j, (∀ i, 0 < (θ.2 i).2.1) → T.weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0 →
        |T.evalSampleFunctional 𝒟.metric C σ as θ j (LinearCoordinate.vertexPairing i φ v)| ≤ b := by
  obtain ⟨D, Vb, hD, hVb, hvol, hest⟩ := exists_integral_outerCutoff_sq_mul_norm_sq_le (V := V) h𝒜 𝒟 C (σ.chartIndex i) R
  refine ⟨((∫ z, φ z ^ 2) + ‖v‖ ^ 2 * (Vb * D + 1)) / 2,
    fun ε₀ k T hT hR as θ j hpos hw => ?_⟩
  have hip := norm_sq_components_le_one_of_isAdmissible 𝒟 T hT j
  have hρ := (cutoff_ne_zero_of_weightDensity_ne_zero T 𝒟.metric C σ as θ ε₀ hw).2 i
  have hlam : 0 < (θ.2 i).2.1 := hpos i
  have hq0 : ‖(θ.2 i).2.2.1.1.1 0‖ = 1 := norm_gaugeGroup_one_zero_apply _
  have hO : (leftRightMulCLM ((θ.2 i).2.2.1.1.1 0) 1).det = 1 := det_leftRightMulCLM_of_norm_eq_one hq0 (by simp)
  have hv2 : 0 ≤ ‖v‖ ^ 2 := by positivity
  cases has : as i with
  | none =>
    rw [has] at hρ
    simp only [BubbleTree.localModel] at hρ
    obtain ⟨-, hyt, hyU⟩ := outerCutoff_eq_one_of_innerCutoff_ne_zero C hρ
    have hχs : (T.baseComponent j).1 ∈ T.bundle.1.negativeActionCocycle.smoothSections := (hT.component_mem j).1.1
    obtain ⟨hI, hle⟩ := hest (T.bundle.metric 𝒟.metric T.configuration.time).frameGeometry T.configuration.time hR rfl (T.baseComponent j).1
      ((hχs.1.1 (σ.chartIndex i)).continuousOn) (isContinuous_inner_self_of_mem_smoothSections hP hχs) hip.1
    have hE : ((𝒟.metric T.configuration.time).frame (σ.chartIndex i) (θ.2 i).1).det ≠ 0 :=
      det_ne_zero_of_isInvertible (((𝒟.metric T.configuration.time).frame_isSmoothOn (σ.chartIndex i)).isInvertible _ hyU)
    obtain ⟨hF, hFe⟩ := integral_comp_smul_comp_add_eq hI (θ.2 i).1 hlam ((𝒟.metric T.configuration.time).frame (σ.chartIndex i) (θ.2 i).1)
      (leftRightMulCLM ((θ.2 i).2.2.1.1.1 0) 1) hE hO (‖v‖ ^ 2)
    have hu : ∀ z, (T.localModel 𝒟.metric C (σ.chartIndex i) none).outerCutoff ((T.localModel 𝒟.metric C (σ.chartIndex i) none).affineChart (θ.2 i) z) ≠ 0 →
        (T.localModel 𝒟.metric C (σ.chartIndex i) none).radialGauge (θ.2 i).1 (θ.2 i).2.2.2
          ((T.localModel 𝒟.metric C (σ.chartIndex i) none).affineChart (θ.2 i) z) ∈ unitary (GaugeAmbientAlgebra r s) := by
      intro z hz
      have hzU := mem_chartTarget_of_outerCutoff_ne_zero C hz
      have hA : ContDiffOn ℝ ∞ (coordinatePotential ((𝒟.metric T.configuration.time).frame (σ.chartIndex i)) (T.configuration.configuration.potential (σ.chartIndex i))) (𝒜.chartTarget (σ.chartIndex i)) :=
        contDiffOn_coordinatePotential ((𝒟.metric T.configuration.time).frame_isSmoothOn (σ.chartIndex i)) (hT.isSolution.isSmoothConfiguration.isConnection.smooth (σ.chartIndex i))
      exact mul_mem (segmentParallelTransport_mem_unitary (h𝒜.isOpen_chartTarget _) (hst _) hA hyU hzU) (θ.2 i).2.2.2.2
    have hFeq : (fun z => ((θ.2 i).2.1 ^ 2) ^ 2 * ‖v‖ ^ 2 *
        ((T.localModel 𝒟.metric C (σ.chartIndex i) none).outerCutoff ((T.localModel 𝒟.metric C (σ.chartIndex i) none).affineChart (θ.2 i) z) ^ 2 *
          ‖(T.localModel 𝒟.metric C (σ.chartIndex i) none).localSections j ((T.localModel 𝒟.metric C (σ.chartIndex i) none).affineChart (θ.2 i) z)‖ ^ 2)) =
        fun z => (θ.2 i).2.1 ^ 4 * ‖v‖ ^ 2 * (fun x => C.outerCutoff (σ.chartIndex i) x ^ 2 * ‖(T.baseComponent j).1 (σ.chartIndex i) x‖ ^ 2)
          ((θ.2 i).1 + ((θ.2 i).2.1 • ((𝒟.metric T.configuration.time).frame (σ.chartIndex i) (θ.2 i).1 ∘L
            leftRightMulCLM ((θ.2 i).2.2.1.1.1 0) 1)) z) := by
      funext z; simp only [BubbleTree.localModel, ChartPotentialData.affineChart, ChartPotentialData.linearPart]; ring
    have key := abs_sectionPairing_le hP (T.localModel 𝒟.metric C (σ.chartIndex i) none) (θ.2 i).1 (θ.2 i).2.2.2
      ((T.localModel 𝒟.metric C (σ.chartIndex i) none).affineChart (θ.2 i)) ((θ.2 i).2.1 ^ 2)
      ((T.localModel 𝒟.metric C (σ.chartIndex i) none).localSections j) hφ v hu (by rw [hFeq]; exact hF)
    simp only [BubbleTree.evalSampleFunctional, has]
    refine key.trans ?_
    rw [hFeq, hFe]
    have h1 := hvol T.configuration.time hR _ hyt
    simp only [Frame.volumeDensity] at h1
    have h2 : |((𝒟.metric T.configuration.time).frame (σ.chartIndex i) (θ.2 i).1).det|⁻¹ * ∫ u, C.outerCutoff (σ.chartIndex i) u ^ 2 *
        ‖(T.baseComponent j).1 (σ.chartIndex i) u‖ ^ 2 ≤ Vb * D :=
      mul_le_mul h1 hle (integral_nonneg fun _ => by positivity) hVb
    have h3 : ‖v‖ ^ 2 * (|((𝒟.metric T.configuration.time).frame (σ.chartIndex i) (θ.2 i).1).det|⁻¹ * ∫ u, C.outerCutoff (σ.chartIndex i) u ^ 2 *
        ‖(T.baseComponent j).1 (σ.chartIndex i) u‖ ^ 2) ≤ ‖v‖ ^ 2 * (Vb * D + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hv2
    linarith [h3, mul_assoc (‖v‖ ^ 2) (|((𝒟.metric T.configuration.time).frame (σ.chartIndex i) (θ.2 i).1).det|⁻¹)
      (∫ u, C.outerCutoff (σ.chartIndex i) u ^ 2 * ‖(T.baseComponent j).1 (σ.chartIndex i) u‖ ^ 2)]
  | some w =>
    rw [has] at hρ
    simp only [BubbleTree.localModel] at hρ
    have hpt : T.basePoint w ∈ (𝒜.chart (σ.chartIndex i)).source := by
      by_contra h; rw [if_neg h] at hρ; exact hρ rfl
    have hsrc := (hT.basePoint_mem_chart_source w).1
    have hov : 𝒜.chart (T.chartIndex w) (T.basePoint w) ∈ 𝒜.overlap (T.chartIndex w) (σ.chartIndex i) :=
      ⟨(𝒜.chart (T.chartIndex w)).map_source hsrc, by
        show (𝒜.chart (T.chartIndex w)).symm (𝒜.chart (T.chartIndex w) (T.basePoint w)) ∈ (𝒜.chart (σ.chartIndex i)).source
        rw [(𝒜.chart (T.chartIndex w)).left_inv hsrc]; exact hpt⟩
    obtain ⟨hk1, hk2, -⟩ := norm_eq_one_of_mem_unitary_spinGaugeMonoid (T.bundle.1.liftedTransition_mem_unitary _ _ _ hov)
    obtain ⟨hs1, hs2, -⟩ := hT.norm_spinFrame_eq_one_and_unitary w
    have hp1 : ‖(T.spinFrame w).1 * (T.chartTransition (σ.chartIndex i) w).1‖ = 1 := by
      rw [norm_mul, hs1, one_mul]; exact hk1
    have hp2 : ‖(T.spinFrame w).2 * (T.chartTransition (σ.chartIndex i) w).2.1‖ = 1 := by
      rw [norm_mul, hs2, one_mul]; exact hk2
    have hE : (leftRightMulCLM ((T.spinFrame w).1 * (T.chartTransition (σ.chartIndex i) w).1) ((T.spinFrame w).2 * (T.chartTransition (σ.chartIndex i) w).2.1)).det ≠ 0 := by
      rw [det_leftRightMulCLM_of_norm_eq_one hp1 hp2]; exact one_ne_zero
    have hI : Integrable fun x => ‖T.bubbleComponent j w x‖ ^ 2 := ((hT.component_mem j).2 w).2.2
    obtain ⟨hF, hFe⟩ := integral_comp_smul_comp_add_eq hI (θ.2 i).1 hlam _ (leftRightMulCLM ((θ.2 i).2.2.1.1.1 0) 1) hE hO (‖v‖ ^ 2)
    have hu : ∀ z, (T.localModel 𝒟.metric C (σ.chartIndex i) (some w)).outerCutoff ((T.localModel 𝒟.metric C (σ.chartIndex i) (some w)).affineChart (θ.2 i) z) ≠ 0 →
        (T.localModel 𝒟.metric C (σ.chartIndex i) (some w)).radialGauge (θ.2 i).1 (θ.2 i).2.2.2
          ((T.localModel 𝒟.metric C (σ.chartIndex i) (some w)).affineChart (θ.2 i) z) ∈ unitary (GaugeAmbientAlgebra r s) := by
      intro z _
      exact mul_mem (segmentParallelTransport_mem_unitary isOpen_univ convex_univ (hT.bubble_isInstanton w).contDiff_potential.contDiffOn (mem_univ _) (mem_univ _))
        (θ.2 i).2.2.2.2
    have hstar : ‖star ((T.spinFrame w).2 * (T.chartTransition (σ.chartIndex i) w).2.1)‖ = 1 := by rw [norm_star]; exact hp2
    have hFeq : (fun z => ((θ.2 i).2.1 ^ 2) ^ 2 * ‖v‖ ^ 2 *
        ((T.localModel 𝒟.metric C (σ.chartIndex i) (some w)).outerCutoff ((T.localModel 𝒟.metric C (σ.chartIndex i) (some w)).affineChart (θ.2 i) z) ^ 2 *
          ‖(T.localModel 𝒟.metric C (σ.chartIndex i) (some w)).localSections j
            ((T.localModel 𝒟.metric C (σ.chartIndex i) (some w)).affineChart (θ.2 i) z)‖ ^ 2)) =
        fun z => (θ.2 i).2.1 ^ 4 * ‖v‖ ^ 2 * (fun x => ‖T.bubbleComponent j w x‖ ^ 2)
          ((θ.2 i).1 + ((θ.2 i).2.1 • (leftRightMulCLM ((T.spinFrame w).1 * (T.chartTransition (σ.chartIndex i) w).1)
            ((T.spinFrame w).2 * (T.chartTransition (σ.chartIndex i) w).2.1) ∘L leftRightMulCLM ((θ.2 i).2.2.1.1.1 0) 1)) z) := by
      funext z; simp only [BubbleTree.localModel, ChartPotentialData.affineChart, ChartPotentialData.linearPart, norm_quaternionMul_of_norm_eq_one hP hstar]; ring
    have key := abs_sectionPairing_le hP (T.localModel 𝒟.metric C (σ.chartIndex i) (some w)) (θ.2 i).1 (θ.2 i).2.2.2
      ((T.localModel 𝒟.metric C (σ.chartIndex i) (some w)).affineChart (θ.2 i)) ((θ.2 i).2.1 ^ 2)
      ((T.localModel 𝒟.metric C (σ.chartIndex i) (some w)).localSections j) hφ v hu (by rw [hFeq]; exact hF)
    simp only [BubbleTree.evalSampleFunctional, has]
    refine key.trans ?_
    rw [hFeq, hFe, det_leftRightMulCLM_of_norm_eq_one hp1 hp2, abs_one, inv_one, mul_one]
    have h3 : ‖v‖ ^ 2 * ∫ u, ‖T.bubbleComponent j w u‖ ^ 2 ≤ ‖v‖ ^ 2 * (Vb * D + 1) :=
      mul_le_mul_of_nonneg_left (by nlinarith [hip.2.2.2 w, mul_nonneg hVb hD]) hv2
    linarith

end SampleFunctionalBounds
end MonopoleEquations
