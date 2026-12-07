import MonopoleEquations.BubbleTreeModels.TreeParameterRelation
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeSimilarityInvariance
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {p : ThickeningChoice 𝒜 r s V} {k : ℕ} {𝒟 : DeformationPath B} {ε₀ : ℝ} {T T' : BubbleTree B p.numWords k}
  {β : Fin T.numVertices ≃ Fin T'.numVertices} {h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {w : Fin T.numVertices → RealFourSpace × ℝ × ℍ} {u : Fin T.numVertices → RealFourSpace → GaugeAmbientAlgebra r s}

variable {σ : BubbleTreeShape 𝒜} {as : Fin σ.numNodes → Option (Fin T.numVertices)} {θ θ' : σ.ParameterSpace r s}
namespace IsomorphicTreesHypotheses
variable [FiniteDimensional ℝ V] [Fact LeftRightMulIsDoubleCover] [Fact FieldStrengthPullbackNaturality] [Fact FieldEquationTransitionCovariance] [Fact ConnectionTransitionCovariance] [Fact SegmentTransportProperties]
  [Fact SegmentParallelTransportProperties] [Fact TwoChartConnectionProperties]
variable (H : IsomorphicTreesHypotheses 𝒟 ε₀ T T' β h w u) (C : ChartCutoffs 𝒜) (R : TreeParameterRelation T T' β h w u σ as θ θ')
  (hw : T.weightDensity 𝒟.metric C σ as θ ε₀ ≠ 0)
include H R hw

theorem radialGaugesCorrespond_root (a : Fin 𝒜.numCharts) : RadialGaugesCorrespond (T.localModel 𝒟.metric C a none) (T'.localModel 𝒟.metric C a none) (𝒜.chartTarget a) (0, 1, 1) (h a)
    (θ.1 a).1 (θ.1 a).2 (θ'.1 a).1 (θ'.1 a).2 := fun x hx =>
  have hy := (isAdmissible_and_mem_of_weightDensity_ne_zero hw).2.1 a x hx
  (H.isGaugeSimilarOn_localModel_root C a).radialGaugesCorrespond_of_eq hy ((R.base_eq a).1.trans (similarityMap_zero_one_one_apply _).symm) ((R.base_eq a).2 hy) x hx

theorem bubbleBasePoint_mem_nodeDomain (i : Fin σ.numNodes) : (θ.2 i).1 ∈ nodeDomain 𝒜 (σ.chartIndex i) (as i) := (H.isGaugeSimilarOn_localModel_assignment C R i).mem_of_innerCutoff_ne_zero _ ((isAdmissible_and_mem_of_weightDensity_ne_zero hw).2.2 i)

theorem radialGaugesCorrespond_node (i : Fin σ.numNodes) : RadialGaugesCorrespond (T.localModel 𝒟.metric C (σ.chartIndex i) (as i)) (T'.localModel 𝒟.metric C (σ.chartIndex i) (mapAssignment β as i))
    (nodeDomain 𝒜 (σ.chartIndex i) (as i)) (nodeSimilarity w (as i)) (nodeGauge h u (σ.chartIndex i) (as i)) (θ.2 i).1 (θ.2 i).2.2.2 (θ'.2 i).1
    (θ'.2 i).2.2.2 :=
  (H.isGaugeSimilarOn_localModel_assignment C R i).radialGaugesCorrespond_of_eq (H.bubbleBasePoint_mem_nodeDomain C R hw i) (R.node_related i).1 ((R.node_related i).2.2.2 (H.bubbleBasePoint_mem_nodeDomain C R hw i))

theorem radialGaugesCorrespond_parent (i : Fin σ.numNodes) : RadialGaugesCorrespond (T.localModel 𝒟.metric C (σ.chartIndex i) (T.parentVertex σ as i))
    (T'.localModel 𝒟.metric C (σ.chartIndex i) (T'.parentVertex σ (mapAssignment β as) i)) (nodeDomain 𝒜 (σ.chartIndex i) (T.parentVertex σ as i)) (nodeSimilarity w (T.parentVertex σ as i))
    (nodeGauge h u (σ.chartIndex i) (T.parentVertex σ as i)) (BubbleTree.parentBasePoint σ θ i) (BubbleTree.parentFrame σ θ i) (BubbleTree.parentBasePoint σ θ' i) (BubbleTree.parentFrame σ θ' i) := by
  intro x hx
  have hy : BubbleTree.parentBasePoint σ θ i ∈ nodeDomain 𝒜 (σ.chartIndex i) (T.parentVertex σ as i) := by
    unfold BubbleTree.parentVertex at hx
    unfold BubbleTree.parentVertex BubbleTree.parentBasePoint
    cases hp : σ.parent i with
    | none => rw [hp] at hx; exact (isAdmissible_and_mem_of_weightDensity_ne_zero hw).2.1 _ x hx
    | some j => rw [(R.shape_valid.2 i j hp).2]; exact H.bubbleBasePoint_mem_nodeDomain C R hw j
  exact (H.isGaugeSimilarOn_localModel_parentVertex C R i).radialGaugesCorrespond_of_eq hy (R.parentBasePoint_eq_similarityMap i) (R.parentFrame_eq_star_mul_of_mem i hy) x hx

theorem neckGaugeTransition_mapAssignment (i : Fin σ.numNodes) {z : RealFourSpace} (hz : z ≠ 0) :
    T.neckGaugeTransition 𝒟.metric C σ as θ i z = T'.neckGaugeTransition 𝒟.metric C σ (mapAssignment β as) θ' i z := by
  have I := H.isGaugeSimilarOn_localModel_assignment C R i
  have gp := H.radialGaugesCorrespond_parent C R hw i
  have gn := H.radialGaugesCorrespond_node C R hw i
  have N := R.node_related i
  unfold BubbleTree.neckGaugeTransition
  rw [neckCrossingVertex_mapAssignment]
  rcases eq_parentVertex_or_neckCrossing_of_isAdmissible (isAdmissible_and_mem_of_weightDensity_ne_zero hw).1 i with ⟨h1, h2⟩ | ⟨c, h1, h2, h3⟩
  · rw [← (mapAssignment_eq_parentVertex_iff i).2 h2, ← h2] at gp
    simp only [h1, Option.map_none]
    rw [I.affineChart_eq_of_correspondingParameters N, R.parentScale_eq_mul, N.2.1, ← h2, mul_div_mul_left _ _ I.isSimilarityParameter.1.ne']
    exact I.outerCutoff_smul_star_radialGauge_mul_eq gn gp _
  · have hc := R.chart_compatible i c h2
    have hq : ‖(θ.2 i).2.2.1.1.1 0‖ = 1 := by
      have := congrArg (fun g : GaugeAmbientAlgebra 1 0 => ‖g.1 0‖) (Unitary.mem_iff.1 (θ.2 i).2.2.1.2).1
      simp only [Prod.fst_mul, Pi.mul_apply, norm_mul, Prod.fst_star, Pi.star_apply, norm_star,
        Prod.fst_one, Pi.one_apply, norm_one] at this
      nlinarith [norm_nonneg ((θ.2 i).2.2.1.1.1 0)]
    have m := N.2.2.2 (H.bubbleBasePoint_mem_nodeDomain C R hw i)
    have f := I.frame_similarityMap 0 (leftRightMulCLM ((θ.2 i).2.2.1.1.1 0) 1 z)
    rw [leftRightMulCLM_apply_leftRightMulCLM, mul_one, ← N.2.2.1] at f
    have e1 := N.1
    have hn : ‖‖z‖⁻¹ • (T.localModel 𝒟.metric C (σ.chartIndex i) (as i)).frame 0 (leftRightMulCLM ((θ.2 i).2.2.1.1.1 0) 1 z)‖ = 1 := by
      rw [h2, norm_smul, norm_inv, norm_norm]
      simp only [BubbleTree.localModel]
      rw [norm_leftRightMulCLM_apply (H.norm_spinFrame_mul_chartTransition_eq_one hc).1 (H.norm_spinFrame_mul_chartTransition_eq_one hc).2.1, norm_leftRightMulCLM_apply hq quaternion_norm_one, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
    have key := H.transportFromInfinity_mul_nodeGauge_eq hc (θ.2 i).1 _ hn
    have f' : (T'.localModel 𝒟.metric C (σ.chartIndex i) (mapAssignment β as i)).frame 0 (leftRightMulCLM ((θ'.2 i).2.2.1.1.1 0) 1 z) =
        leftRightMulCLM (w c).2.2 1 ((T.localModel 𝒟.metric C (σ.chartIndex i) (as i)).frame 0 (leftRightMulCLM ((θ.2 i).2.2.1.1.1 0) 1 z)) := by
      simp only [mapAssignment, h2] at f ⊢
      exact f
    rw [h2] at m e1
    simp only [h1, Option.map_some]
    rw [gp _ (h3 ▸ H.attachingPointInChart_mem_nodeDomain hc), H.attachingPointInChart_eq_similarityMap, h3, f', m, e1, star_mul, star_star, ← mul_assoc,
      mul_assoc _ _ (star _), mul_assoc _ (_ * _), ← h3, key, map_smul]
    simp only [mul_assoc]
    rfl

theorem coordinate_mapAssignment (c : FrameInvariantCoordinate σ r s V) (hc : c.IsAdmissible) : T.evalCoordinate 𝒟.metric C σ as θ c = T'.evalCoordinate 𝒟.metric C σ (mapAssignment β as) θ' c := by
  cases c with
  | chartPairing a φ ℓ => exact (H.isGaugeSimilarOn_localModel_root C a).algebraPairing_eq (H.radialGaugesCorrespond_root C R hw a) (fun z => (similarityMap_zero_one_one_apply _).symm) φ ℓ
  | vertexPairing i φ ℓ => exact (H.isGaugeSimilarOn_localModel_assignment C R i).algebraPairing_eq (H.radialGaugesCorrespond_node C R hw i) ((H.isGaugeSimilarOn_localModel_assignment C R i).affineChart_eq_of_correspondingParameters (R.node_related i)) φ ℓ
  | baseCoord a m => simp only [BubbleTree.evalCoordinate, (R.base_eq a).1]
  | transition a b φ ℓ =>
    simp only [BubbleTree.evalCoordinate]
    congr 1
    funext x
    by_cases h0 : φ x = 0
    · simp [h0]
    have hx : x ∈ 𝒜.overlap a b := hc.2 (subset_tsupport _ h0)
    have hb : 𝒜.transition a b x ∈ 𝒜.chartTarget b := (𝒜.chart b).map_source hx.2
    rw [H.radialGaugesCorrespond_root C R hw a x hx.1, H.radialGaugesCorrespond_root C R hw b _ hb, similarityMap_zero_one_one_apply, similarityMap_zero_one_one_apply, mul_assoc, ← mul_assoc (SpinGaugeMonoid.gaugePart _ _),
      ← H.isIsomorphism.isBundleIsomorphism.2 a b x hx]
    simp only [star_mul, mul_assoc, star_mul_mul_cancel_of_mem_unitary ((H.isIsomorphism.isBundleIsomorphism.1 a).mem_unitary x hx.1)]
  | fieldPairing a φ v =>
    exact (H.isGaugeSimilarOn_localModel_root C a).sectionPairing_eq H.standingHypotheses.isAdmissible (H.radialGaugesCorrespond_root C R hw a) (fun z => (similarityMap_zero_one_one_apply _).symm) (b := 1)
      (fun y hy => by rw [similarityMap_zero_one_one_apply, one_smul]; exact H.isIsomorphism.configuration_eqOnTargets_gaugeTransform.2.2.1 a hy) (mul_one _).symm φ v
  | scaleRatio i => exact (H.scaleRatio_mapAssignment C R i).symm
  | position i m => simp only [BubbleTree.evalCoordinate, H.footPoint_mapAssignment_eq_similarityMap R (isAdmissible_and_mem_of_weightDensity_ne_zero hw).1, H.parentInverseChart_mapAssignment_similarityMap C R]
  | gluingPairing i φ ℓ =>
    simp only [BubbleTree.evalCoordinate]
    congr 1
    funext z
    by_cases h0 : φ z = 0
    · simp [h0]
    have hz : z ∈ annulus 0 1 2 := hc.2 (subset_tsupport _ h0)
    rw [H.neckGaugeTransition_mapAssignment C R hw i fun e => hz.2 (by simp [e])]

theorem evalSampleFunctional_mapAssignment (j : Fin k) (c : LinearCoordinate σ V p.numWords) :
    T.evalSampleFunctional 𝒟.metric C σ as θ j c = T'.evalSampleFunctional 𝒟.metric C σ (mapAssignment β as) θ' j c := by
  cases c with
  | chartPairing a φ v =>
    exact (H.isGaugeSimilarOn_localModel_root C a).sectionPairing_eq H.standingHypotheses.isAdmissible (H.radialGaugesCorrespond_root C R hw a) (fun z => (similarityMap_zero_one_one_apply _).symm)
      ((H.isGaugeSimilarOn_localModel_root C a).localSections_eq_smul_groupAction j) (by simp) φ v
  | vertexPairing i φ v =>
    exact (H.isGaugeSimilarOn_localModel_assignment C R i).sectionPairing_eq H.standingHypotheses.isAdmissible (H.radialGaugesCorrespond_node C R hw i) ((H.isGaugeSimilarOn_localModel_assignment C R i).affineChart_eq_of_correspondingParameters (R.node_related i))
      ((H.isGaugeSimilarOn_localModel_assignment C R i).localSections_eq_smul_groupAction j) (by rw [(R.node_related i).2.1]; ring) φ v
  | fstCoord m => simp only [BubbleTree.evalSampleFunctional, (H.framesCorrespond j).2.1]
  | sndCoord m => simp only [BubbleTree.evalSampleFunctional, (H.framesCorrespond j).2.1]
end IsomorphicTreesHypotheses

end GaugeSimilarityInvariance
end MonopoleEquations
