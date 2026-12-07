import MonopoleEquations.BubbleTreeModels.IsomorphicTreesHypotheses
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeSimilarityInvariance
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {p : ThickeningChoice 𝒜 r s V} {k : ℕ} {𝒟 : DeformationPath B} {ε₀ : ℝ} {T T' : BubbleTree B p.numWords k}
  {β : Fin T.numVertices ≃ Fin T'.numVertices} {h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {w : Fin T.numVertices → RealFourSpace × ℝ × ℍ} {u : Fin T.numVertices → RealFourSpace → GaugeAmbientAlgebra r s}

structure TreeParameterRelation {N : ℕ} (T T' : BubbleTree B N k) (β : Fin T.numVertices ≃ Fin T'.numVertices) (h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s))
    (w : Fin T.numVertices → RealFourSpace × ℝ × ℍ) (u : Fin T.numVertices → RealFourSpace → GaugeAmbientAlgebra r s) (σ : BubbleTreeShape 𝒜)
    (as : Fin σ.numNodes → Option (Fin T.numVertices)) (θ θ' : σ.ParameterSpace r s) : Prop where
  shape_valid : σ.IsAdmissible
  chart_compatible : ∀ i, BasePointMemChartSource T (σ.chartIndex i) (as i)
  base_eq : ∀ a, (θ'.1 a).1 = (θ.1 a).1 ∧
    ((θ.1 a).1 ∈ 𝒜.chartTarget a → (θ'.1 a).2.1 = star (h a (θ.1 a).1) * (θ.1 a).2.1)
  node_related : ∀ i, CorrespondingParameters (nodeDomain 𝒜 (σ.chartIndex i) (as i)) (nodeSimilarity w (as i)) (nodeSpinRotation T T' β w (σ.chartIndex i) (as i))
    (nodeGauge h u (σ.chartIndex i) (as i)) (θ.2 i) (θ'.2 i)

def mapAssignment {n m l : ℕ} (β : Fin n ≃ Fin m) (as : Fin l → Option (Fin n)) : Fin l → Option (Fin m) :=
  fun i => (as i).map β

variable {σ : BubbleTreeShape 𝒜} {as : Fin σ.numNodes → Option (Fin T.numVertices)} {θ θ' : σ.ParameterSpace r s}
omit [MeasurableSpace X] in
theorem parentVertex_mapAssignment (i : Fin σ.numNodes) : T'.parentVertex σ (mapAssignment β as) i = (T.parentVertex σ as i).map β := by
  unfold BubbleTree.parentVertex; cases σ.parent i <;> rfl
omit [MeasurableSpace X] in
theorem mapAssignment_eq_parentVertex_iff (i : Fin σ.numNodes) : mapAssignment β as i = T'.parentVertex σ (mapAssignment β as) i ↔ as i = T.parentVertex σ as i := by
  rw [parentVertex_mapAssignment]; exact (Option.map_injective β.injective).eq_iff
omit [MeasurableSpace X] in
theorem neckCrossingVertex_mapAssignment (i : Fin σ.numNodes) : T'.neckCrossingVertex σ (mapAssignment β as) i = (T.neckCrossingVertex σ as i).map β := by
  unfold BubbleTree.neckCrossingVertex
  by_cases hi : as i = T.parentVertex σ as i
  · rw [if_pos hi, if_pos ((mapAssignment_eq_parentVertex_iff i).2 hi)]; rfl
  · rw [if_neg hi, if_neg (mt (mapAssignment_eq_parentVertex_iff i).1 hi)]; rfl
omit [MeasurableSpace X] in
theorem eq_parentVertex_or_neckCrossing_of_isAdmissible (hA : T.IsParentCompatible σ as) (i : Fin σ.numNodes) : (T.neckCrossingVertex σ as i = none ∧ as i = T.parentVertex σ as i) ∨
    ∃ c, T.neckCrossingVertex σ as i = some c ∧ as i = some c ∧ T.parent c = T.parentVertex σ as i := by
  unfold BubbleTree.neckCrossingVertex
  by_cases hi : as i = T.parentVertex σ as i
  · exact .inl ⟨if_pos hi, hi⟩
  · obtain ⟨c, h1, h2⟩ := (hA i).resolve_left hi
    exact .inr ⟨c, by rw [if_neg hi, h1], h1, h2⟩

namespace TreeParameterRelation
variable (R : TreeParameterRelation T T' β h w u σ as θ θ')
include R
omit [MeasurableSpace X] in
theorem basePointMemChartSource_parentVertex (i : Fin σ.numNodes) : BasePointMemChartSource T (σ.chartIndex i) (T.parentVertex σ as i) := by
  unfold BubbleTree.parentVertex
  cases hp : σ.parent i with
  | none => exact fun v hv => by simp at hv
  | some j => rw [(R.shape_valid.2 i j hp).2]; exact R.chart_compatible j
omit [MeasurableSpace X] in
theorem parentScale_eq_mul (i : Fin σ.numNodes) : BubbleTree.parentScale σ θ' i = (nodeSimilarity w (T.parentVertex σ as i)).2.1 * BubbleTree.parentScale σ θ i := by
  unfold BubbleTree.parentVertex BubbleTree.parentScale
  cases σ.parent i with
  | none => simp [nodeSimilarity]
  | some j => exact (R.node_related j).2.1
omit [MeasurableSpace X] in
theorem parentBasePoint_eq_similarityMap [Fact LeftRightMulIsDoubleCover] (i : Fin σ.numNodes) : BubbleTree.parentBasePoint σ θ' i = similarityMap (nodeSimilarity w (T.parentVertex σ as i)) (BubbleTree.parentBasePoint σ θ i) := by
  unfold BubbleTree.parentVertex BubbleTree.parentBasePoint
  cases σ.parent i with
  | none => exact (R.base_eq _).1.trans (similarityMap_zero_one_one_apply _).symm
  | some j => exact (R.node_related j).1
omit [MeasurableSpace X] in
theorem parentFrame_eq_star_mul_of_mem (i : Fin σ.numNodes) : BubbleTree.parentBasePoint σ θ i ∈ nodeDomain 𝒜 (σ.chartIndex i) (T.parentVertex σ as i) → (BubbleTree.parentFrame σ θ' i).1 =
    star (nodeGauge h u (σ.chartIndex i) (T.parentVertex σ as i) (BubbleTree.parentBasePoint σ θ i)) * (BubbleTree.parentFrame σ θ i).1 := by
  unfold BubbleTree.parentVertex BubbleTree.parentBasePoint BubbleTree.parentFrame
  cases hp : σ.parent i with
  | none => exact (R.base_eq _).2
  | some j => rw [(R.shape_valid.2 i j hp).2]; exact (R.node_related j).2.2.2
end TreeParameterRelation

namespace IsomorphicTreesHypotheses
variable [FiniteDimensional ℝ V] [Fact LeftRightMulIsDoubleCover] [Fact FieldStrengthPullbackNaturality] [Fact FieldEquationTransitionCovariance] [Fact ConnectionTransitionCovariance] [Fact SegmentTransportProperties]
  [Fact SegmentParallelTransportProperties] [Fact TwoChartConnectionProperties]
variable (H : IsomorphicTreesHypotheses 𝒟 ε₀ T T' β h w u)
include H

theorem isAdmissible_mapAssignment_iff : T'.IsParentCompatible σ (mapAssignment β as) ↔ T.IsParentCompatible σ as := by
  refine forall_congr' fun i => or_congr (mapAssignment_eq_parentVertex_iff i) ⟨fun ⟨c, h1, h2⟩ => ?_, fun ⟨c, h1, h2⟩ => ?_⟩
  · obtain ⟨c, rfl⟩ := β.surjective c
    rw [H.isIsomorphism.parent_apply_eq_map, parentVertex_mapAssignment] at h2
    exact ⟨c, Option.map_injective β.injective h1, Option.map_injective β.injective h2⟩
  · exact ⟨β c, by simp [mapAssignment, h1], by rw [H.isIsomorphism.parent_apply_eq_map, parentVertex_mapAssignment, h2]⟩

theorem attachingPointInChart_eq_similarityMap (a : Fin 𝒜.numCharts) (c : Fin T.numVertices) :
    T'.attachingPointInChart a (β c) = similarityMap (nodeSimilarity w (T.parent c)) (T.attachingPointInChart a c) := by
  unfold BubbleTree.attachingPointInChart
  cases hp : T.parent c with
  | none => rw [if_pos ((H.parent_eq_none_iff c).2 hp), if_pos rfl, (H.isIsomorphism.basePoint_chartIndex_spinFrame_eq c).1]; exact (similarityMap_zero_one_one_apply _).symm
  | some q =>
    rw [if_neg (by rw [H.parent_eq_none_iff, hp]; simp), if_neg (by simp), H.isIsomorphism.attachingPoint_eq_similarity c q hp]; rfl

theorem attachingPointInChart_mem_nodeDomain {a : Fin 𝒜.numCharts} {c : Fin T.numVertices} (hc : T.basePoint c ∈ (𝒜.chart a).source) :
    T.attachingPointInChart a c ∈ nodeDomain 𝒜 a (T.parent c) := by
  unfold BubbleTree.attachingPointInChart
  cases hp : T.parent c with
  | none => rw [if_pos rfl]; exact (𝒜.chart a).map_source hc
  | some q => trivial

theorem transportFromInfinity_mul_nodeGauge_eq {a : Fin 𝒜.numCharts} {c : Fin T.numVertices} (hc : T.basePoint c ∈ (𝒜.chart a).source) (Y ϑ : RealFourSpace) (hϑ : ‖ϑ‖ = 1) :
    (T.bubble c).transportFromInfinity Y ϑ * star (T.gaugeIdentificationInChart a c) * nodeGauge h u a (T.parent c) (T.attachingPointInChart a c) =
      u c Y * (T'.bubble (β c)).transportFromInfinity (similarityMap (w c) Y) (leftRightMulCLM (w c).2.2 1 ϑ) * star (T'.gaugeIdentificationInChart a (β c)) := by
  have := H.isIsomorphism.transportFromInfinity_eq c Y ϑ hϑ
  unfold BubbleTree.attachingPointInChart BubbleTree.gaugeIdentificationInChart
  cases hp : T.parent c with
  | none =>
    rw [hp, (H.isAdmissible_left.basePoint_mem_chart_source c).2 hp] at this
    rw [if_pos ((H.parent_eq_none_iff c).2 hp), if_pos rfl, if_pos rfl, star_mul, star_mul, star_star, star_star,
      ← mul_assoc, ← mul_assoc, ← this, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    exact congrArg _ (congrArg _ (H.chartTransition_snd_snd_mul_gauge_eq hc))
  | some q =>
    rw [hp] at this
    rw [if_neg (by simp), if_neg (by simp), if_neg (by rw [H.parent_eq_none_iff, hp]; simp)]
    exact this

variable (C : ChartCutoffs 𝒜) (R : TreeParameterRelation T T' β h w u σ as θ θ')
include R

theorem isGaugeSimilarOn_localModel_parentVertex (i : Fin σ.numNodes) : IsGaugeSimilarOn P (T.localModel 𝒟.metric C (σ.chartIndex i) (T.parentVertex σ as i))
    (T'.localModel 𝒟.metric C (σ.chartIndex i) (T'.parentVertex σ (mapAssignment β as) i)) (nodeDomain 𝒜 (σ.chartIndex i) (T.parentVertex σ as i)) (nodeSimilarity w (T.parentVertex σ as i))
    (nodeSpinRotation T T' β w (σ.chartIndex i) (T.parentVertex σ as i)) (nodeGauge h u (σ.chartIndex i) (T.parentVertex σ as i)) := by
  rw [parentVertex_mapAssignment]; exact H.isGaugeSimilarOn_localModel C (R.basePointMemChartSource_parentVertex i)
theorem isGaugeSimilarOn_localModel_assignment (i : Fin σ.numNodes) : IsGaugeSimilarOn P (T.localModel 𝒟.metric C (σ.chartIndex i) (as i))
    (T'.localModel 𝒟.metric C (σ.chartIndex i) (mapAssignment β as i)) (nodeDomain 𝒜 (σ.chartIndex i) (as i)) (nodeSimilarity w (as i))
    (nodeSpinRotation T T' β w (σ.chartIndex i) (as i)) (nodeGauge h u (σ.chartIndex i) (as i)) := H.isGaugeSimilarOn_localModel C (R.chart_compatible i)

include C in
theorem scaleRatio_mapAssignment (i : Fin σ.numNodes) : T'.scaleRatio σ (mapAssignment β as) θ' i = T.scaleRatio σ as θ i := by
  unfold BubbleTree.scaleRatio
  by_cases hi : as i = T.parentVertex σ as i
  · rw [if_pos hi, if_pos ((mapAssignment_eq_parentVertex_iff i).2 hi), R.parentScale_eq_mul, (R.node_related i).2.1, ← hi,
      mul_div_mul_left _ _ (H.isGaugeSimilarOn_localModel_assignment C R i).isSimilarityParameter.1.ne']
  · rw [if_neg hi, if_neg (mt (mapAssignment_eq_parentVertex_iff i).1 hi)]

theorem footPoint_mapAssignment_eq_similarityMap (hA : T.IsParentCompatible σ as) (i : Fin σ.numNodes) :
    T'.footPoint σ (mapAssignment β as) θ' i = similarityMap (nodeSimilarity w (T.parentVertex σ as i)) (T.footPoint σ as θ i) := by
  unfold BubbleTree.footPoint
  rw [neckCrossingVertex_mapAssignment]
  rcases eq_parentVertex_or_neckCrossing_of_isAdmissible hA i with ⟨h1, h2⟩ | ⟨c, h1, _, h3⟩
  · rw [h1, ← h2]; exact (R.node_related i).1
  · rw [h1, ← h3]; exact H.attachingPointInChart_eq_similarityMap _ c

theorem parentInverseChart_mapAssignment_similarityMap (i : Fin σ.numNodes) (x : RealFourSpace) : T'.parentInverseChart 𝒟.metric C σ (mapAssignment β as) θ' i (similarityMap (nodeSimilarity w (T.parentVertex σ as i)) x) =
    T.parentInverseChart 𝒟.metric C σ as θ i x := by
  unfold BubbleTree.parentVertex BubbleTree.parentInverseChart
  cases hp : σ.parent i with
  | none => exact similarityMap_zero_one_one_apply _
  | some j => rw [(R.shape_valid.2 i j hp).2]; exact (H.isGaugeSimilarOn_localModel_assignment C R j).inverse_linearPart_sub_eq_of_correspondingParameters (R.node_related j) x

theorem neckEnergy_mapAssignment (hA : T.IsParentCompatible σ as) (i : Fin σ.numNodes) :
    T'.neckEnergy 𝒟.metric C σ (mapAssignment β as) θ' i = T.neckEnergy 𝒟.metric C σ as θ i := by
  unfold BubbleTree.neckEnergy
  rw [H.footPoint_mapAssignment_eq_similarityMap R hA, R.parentScale_eq_mul, mul_div_assoc, (H.isGaugeSimilarOn_localModel_parentVertex C R i).localMass_similarityMap, (R.node_related i).1, (R.node_related i).2.1, mul_left_comm,
    (H.isGaugeSimilarOn_localModel_assignment C R i).localMass_similarityMap]

theorem weightDensity_eq_prod_pow_mul : T.weightDensity 𝒟.metric C σ as θ ε₀ = (∏ i, (nodeSimilarity w (as i)).2.1 ^ 5) * T'.weightDensity 𝒟.metric C σ (mapAssignment β as) θ' ε₀ := by
  unfold BubbleTree.weightDensity
  by_cases hA : T.IsParentCompatible σ as
  swap
  · rw [if_neg hA, if_neg (mt H.isAdmissible_mapAssignment_iff.1 hA), mul_zero]
  rw [if_pos hA, if_pos (H.isAdmissible_mapAssignment_iff.2 hA), mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  · simp only [(R.base_eq _).1]
  refine Finset.prod_congr rfl fun i _ => ?_
  have I := H.isGaugeSimilarOn_localModel_assignment C R i
  have := I.isSimilarityParameter.1.ne'
  simp only [H.neckEnergy_mapAssignment C R hA, H.footPoint_mapAssignment_eq_similarityMap R hA, H.parentInverseChart_mapAssignment_similarityMap C R, H.scaleRatio_mapAssignment C R, (R.node_related i).1, (R.node_related i).2.1, I.energySpread_similarityMap,
    I.innerCutoff_similarityMap, I.volumeDensity_similarityMap]
  rw [mul_pow, div_mul_eq_div_div_swap, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    mul_left_comm (_ ^ 5), mul_div_cancel₀ _ (pow_ne_zero 5 this)]

end IsomorphicTreesHypotheses

theorem isAdmissible_and_mem_of_weightDensity_ne_zero {M : ℝ → CompatibleMetric B} {C : ChartCutoffs 𝒜} (hw : T.weightDensity M C σ as θ ε₀ ≠ 0) : T.IsParentCompatible σ as ∧
    (∀ a, ∀ x ∈ 𝒜.chartTarget a, (θ.1 a).1 ∈ 𝒜.chartTarget a) ∧ ∀ i, (T.localModel M C (σ.chartIndex i) (as i)).innerCutoff (θ.2 i).1 ≠ 0 := by
  unfold BubbleTree.weightDensity at hw
  by_cases hA : T.IsParentCompatible σ as
  swap
  · exact absurd (if_neg hA) hw
  rw [if_pos hA, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff] at hw
  refine ⟨hA, fun a x hx => ?_, fun i h0 => hw.2 i (Finset.mem_univ _) (by simp only [h0, zero_mul])⟩
  have := hw.1 a (Finset.mem_univ _)
  rw [if_pos ⟨x, hx⟩] at this
  exact mem_chartTarget_of_innerCutoff_ne_zero C this

theorem basePointMemChartSource_of_weightDensity_ne_zero {M : ℝ → CompatibleMetric B} {C : ChartCutoffs 𝒜} (hw : T.weightDensity M C σ as θ ε₀ ≠ 0) (i : Fin σ.numNodes) :
    BasePointMemChartSource T (σ.chartIndex i) (as i) := fun v hv => by
  have := (isAdmissible_and_mem_of_weightDensity_ne_zero hw).2.2 i
  rw [hv] at this
  by_contra hc
  exact this (if_neg hc)

end GaugeSimilarityInvariance
end MonopoleEquations
