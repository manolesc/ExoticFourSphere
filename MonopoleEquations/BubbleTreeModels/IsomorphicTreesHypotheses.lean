import MonopoleEquations.BubbleTreeModels.GaugeTransformTransport
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeSimilarityInvariance
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜} {p : ThickeningChoice 𝒜 r s V} {k : ℕ} {𝒟 : DeformationPath B} {ε₀ : ℝ} {T T' : BubbleTree B p.numWords k}
  {β : Fin T.numVertices ≃ Fin T'.numVertices} {h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {w : Fin T.numVertices → RealFourSpace × ℝ × ℍ} {u : Fin T.numVertices → RealFourSpace → GaugeAmbientAlgebra r s}

structure IsomorphicTreesHypotheses [FiniteDimensional ℝ V] (𝒟 : DeformationPath B) (ε₀ : ℝ) (T T' : BubbleTree B p.numWords k) (β : Fin T.numVertices ≃ Fin T'.numVertices)
    (h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (w : Fin T.numVertices → RealFourSpace × ℝ × ℍ) (u : Fin T.numVertices → RealFourSpace → GaugeAmbientAlgebra r s) : Prop where
  standingHypotheses : StandingHypotheses 𝒟
  isAdmissible_left : T.IsAdmissible 𝒟 ε₀
  isAdmissible_right : T'.IsAdmissible 𝒟 ε₀
  isIsomorphism : BubbleTree.IsIsomorphism 𝒟.metric T T' β h w u
  framesCorrespond : BubbleTree.FramesCorrespond (P := P) T T' β h w u

def nodeDomain (𝒜 : FiniteAtlas X) {n : ℕ} (a : Fin 𝒜.numCharts) (o : Option (Fin n)) : Set RealFourSpace := (o.map fun _ => univ).getD (𝒜.chartTarget a)
def nodeSimilarity {n : ℕ} (w : Fin n → RealFourSpace × ℝ × ℍ) (o : Option (Fin n)) : RealFourSpace × ℝ × ℍ := (o.map w).getD (0, 1, 1)
def nodeGauge {n : ℕ} (h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (u : Fin n → RealFourSpace → GaugeAmbientAlgebra r s) (a : Fin 𝒜.numCharts) (o : Option (Fin n)) :
    RealFourSpace → GaugeAmbientAlgebra r s := (o.map u).getD (h a)
def nodeSpinRotation {N : ℕ} (T T' : BubbleTree B N k) (β : Fin T.numVertices ≃ Fin T'.numVertices) (w : Fin T.numVertices → RealFourSpace × ℝ × ℍ) (a : Fin 𝒜.numCharts)
    (o : Option (Fin T.numVertices)) : ℍ := (o.map fun v => star ((T'.spinFrame (β v)).1 * (T'.chartTransition a (β v)).1) *
      ((w v).2.2 * ((T.spinFrame v).1 * (T.chartTransition a v).1))).getD 1
def BasePointMemChartSource {N : ℕ} (T : BubbleTree B N k) (a : Fin 𝒜.numCharts) (o : Option (Fin T.numVertices)) : Prop :=
  ∀ v, o = some v → T.basePoint v ∈ (𝒜.chart a).source

omit [MeasurableSpace X] in
theorem ite_congr_of_iff {α : Type} {a b : Prop} {i : Decidable a} {j : Decidable b} (e : a ↔ b) {x y x' y' : α}
    (hx : x = x') (hy : y = y') : @ite α a i x y = @ite α b j x' y' := by
  subst hx hy
  by_cases ha : a
  · rw [if_pos ha, if_pos (e.1 ha)]
  · rw [if_neg ha, if_neg (mt e.2 ha)]

theorem similarityMap_zero_one_one_apply [Fact LeftRightMulIsDoubleCover] (y : RealFourSpace) : similarityMap (0, 1, 1) y = y := by simp [similarityMap, leftRightMulCLM_one_one]

theorem mem_chartTarget_of_innerCutoff_ne_zero (C : ChartCutoffs 𝒜) {a : Fin 𝒜.numCharts} {y : RealFourSpace} (hy : C.innerCutoff a y ≠ 0) : y ∈ 𝒜.chartTarget a := by
  have h1 : C.outerCutoff a y = 1 := (C.outerCutoff_eventually_eq_one a).self_of_nhdsSet y (subset_tsupport _ hy)
  exact (C.hasCompactSupport_outerCutoff a).2 (subset_tsupport _ (by rw [Function.mem_support, h1]; exact one_ne_zero))

namespace IsomorphicTreesHypotheses
variable [FiniteDimensional ℝ V] (H : IsomorphicTreesHypotheses 𝒟 ε₀ T T' β h w u)
include H

theorem isSimilarityParameter (v : Fin T.numVertices) : IsSimilarityParameter (w v) := ⟨(H.isIsomorphism.scale_pos_norm_eq_one_unitary v).1, (H.isIsomorphism.scale_pos_norm_eq_one_unitary v).2.1⟩
theorem parent_eq_some_iff (a b : Fin T.numVertices) : T'.parent (β a) = some (β b) ↔ T.parent a = some b := by
  rw [H.isIsomorphism.parent_apply_eq_map]; cases T.parent a <;> simp
theorem parent_eq_none_iff (a : Fin T.numVertices) : T'.parent (β a) = none ↔ T.parent a = none := by
  rw [H.isIsomorphism.parent_apply_eq_map]; simp
theorem chart_basePoint_mem_overlap {a : Fin 𝒜.numCharts} {v : Fin T.numVertices} (hv : T.basePoint v ∈ (𝒜.chart a).source) :
    𝒜.chart (T.chartIndex v) (T.basePoint v) ∈ 𝒜.overlap (T.chartIndex v) a :=
  ⟨(𝒜.chart _).map_source (H.isAdmissible_left.basePoint_mem_chart_source v).1, by
    rw [mem_preimage, (𝒜.chart _).left_inv (H.isAdmissible_left.basePoint_mem_chart_source v).1]; exact hv⟩
theorem chartTransition_equiv_apply_eq (a : Fin 𝒜.numCharts) (v : Fin T.numVertices) :
    T'.chartTransition a (β v) = T'.bundle.1.liftedTransition (T.chartIndex v) a (𝒜.chart (T.chartIndex v) (T.basePoint v)) := by
  simp only [BubbleTree.chartTransition, (H.isIsomorphism.basePoint_chartIndex_spinFrame_eq v).1, (H.isIsomorphism.basePoint_chartIndex_spinFrame_eq v).2.1]
theorem chartTransition_snd_fst_eq {a : Fin 𝒜.numCharts} {v : Fin T.numVertices} (hv : T.basePoint v ∈ (𝒜.chart a).source) :
    (T'.chartTransition a (β v)).2.1 = (T.chartTransition a v).2.1 := by
  rw [H.chartTransition_equiv_apply_eq, (T'.bundle.2.1 _ _ _ (H.chart_basePoint_mem_overlap hv)).2, BubbleTree.chartTransition, (T.bundle.2.1 _ _ _ (H.chart_basePoint_mem_overlap hv)).2]
theorem chartTransition_snd_snd_mul_gauge_eq {a : Fin 𝒜.numCharts} {v : Fin T.numVertices} (hv : T.basePoint v ∈ (𝒜.chart a).source) :
    (T.chartTransition a v).2.2 * h a (𝒜.chart a (T.basePoint v)) = h (T.chartIndex v) (𝒜.chart (T.chartIndex v) (T.basePoint v)) * (T'.chartTransition a (β v)).2.2 := by
  have := H.isIsomorphism.isBundleIsomorphism.2 _ _ _ (H.chart_basePoint_mem_overlap hv)
  simp only [FiniteAtlas.transition, Function.comp, (𝒜.chart _).left_inv (H.isAdmissible_left.basePoint_mem_chart_source v).1] at this
  rw [H.chartTransition_equiv_apply_eq]
  exact this.symm
theorem norm_spinFrame_mul_chartTransition_eq_one [Fact FieldEquationTransitionCovariance] {a : Fin 𝒜.numCharts} {v : Fin T.numVertices} (hv : T.basePoint v ∈ (𝒜.chart a).source) :
    ‖(T.spinFrame v).1 * (T.chartTransition a v).1‖ = 1 ∧ ‖(T.spinFrame v).2 * (T.chartTransition a v).2.1‖ = 1 ∧
      ‖(T'.spinFrame (β v)).1 * (T'.chartTransition a (β v)).1‖ = 1 := by
  have h1 := (Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary H.standingHypotheses.isAdmissible (T.bundle.1.liftedTransition_mem_unitary _ _ _ (H.chart_basePoint_mem_overlap hv))
  have h2 := (Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary H.standingHypotheses.isAdmissible (T'.bundle.1.liftedTransition_mem_unitary _ _ _ (H.chart_basePoint_mem_overlap hv))
  rw [H.chartTransition_equiv_apply_eq]
  simp only [norm_mul, BubbleTree.chartTransition, h1.2.2.2.1, h1.2.2.2.2.1, h2.2.2.2.1, (H.isAdmissible_left.norm_spinFrame_eq_one_and_unitary v).1, (H.isAdmissible_left.norm_spinFrame_eq_one_and_unitary v).2.1,
    (H.isAdmissible_right.norm_spinFrame_eq_one_and_unitary _).1, mul_one, and_self]

theorem energyDensity_bubble_eq [Fact LeftRightMulIsDoubleCover] [Fact FieldStrengthPullbackNaturality] [Fact FieldEquationTransitionCovariance] (v : Fin T.numVertices) (x : RealFourSpace) :
    (T.bubble v).energyDensity x = (w v).2.1 ^ 4 * (T'.bubble (β v)).energyDensity (similarityMap (w v) x) :=
  antiSelfDualEnergyDensity_similarityMap_gaugeTransform (H.isSimilarityParameter v) (H.isAdmissible_right.bubble_isInstanton _).contDiff_potential (H.isIsomorphism.scale_pos_norm_eq_one_unitary v).2.2 (H.isIsomorphism.potential_eq_gaugeTransform_flat v) x
theorem energy_bubble_eq [Fact LeftRightMulIsDoubleCover] [Fact FieldStrengthPullbackNaturality] [Fact FieldEquationTransitionCovariance] (v : Fin T.numVertices) :
    (T'.bubble (β v)).energy = (T.bubble v).energy := by
  simp only [TwoChartConnection.energy, H.energyDensity_bubble_eq, integral_pow_four_mul_comp_similarityMap (H.isSimilarityParameter v)]
theorem vertexMass_eq [Fact LeftRightMulIsDoubleCover] [Fact FieldStrengthPullbackNaturality] [Fact FieldEquationTransitionCovariance] (c : Fin T.numVertices) : T'.descendantEnergy (β c) = T.descendantEnergy c := by
  unfold BubbleTree.descendantEnergy
  refine (Fintype.sum_equiv β _ _ fun v => ?_).symm
  rw [H.energy_bubble_eq]
  refine ite_congr_of_iff ⟨fun hr => ?_, fun hr => ?_⟩ rfl rfl
  · induction hr with
    | refl => exact .refl
    | tail _ h2 ih => exact ih.tail ((H.parent_eq_some_iff _ _).2 h2)
  · have : ∀ x y, Relation.ReflTransGen (fun a b => T'.parent a = some b) x y →
        Relation.ReflTransGen (fun a b => T.parent a = some b) (β.symm x) (β.symm y) := by
      intro x y hr
      induction hr with
      | refl => exact .refl
      | tail _ h2 ih => exact ih.tail ((H.parent_eq_some_iff _ _).1 (by simpa using h2))
    simpa using this _ _ hr

theorem potential_eqOn_gaugeTransform (a : Fin 𝒜.numCharts) : EqOn (T.configuration.configuration.potential a) (gaugeTransform ((𝒟.metric T'.configuration.time).frame a) (h a) (T'.configuration.configuration.potential a)) (𝒜.chartTarget a) :=
  H.isIsomorphism.configuration_eqOnTargets_gaugeTransform.2.1 a
theorem configuration_time_eq : T.configuration.time = T'.configuration.time := H.isIsomorphism.configuration_eqOnTargets_gaugeTransform.1

variable [Fact LeftRightMulIsDoubleCover] [Fact FieldStrengthPullbackNaturality] [Fact FieldEquationTransitionCovariance] [Fact ConnectionTransitionCovariance] [Fact SegmentTransportProperties] [Fact SegmentParallelTransportProperties] [Fact TwoChartConnectionProperties]

theorem isGaugeSimilarOn_localModel_root (C : ChartCutoffs 𝒜) (a : Fin 𝒜.numCharts) :
    IsGaugeSimilarOn P (T.localModel 𝒟.metric C a none) (T'.localModel 𝒟.metric C a none) (𝒜.chartTarget a) (0, 1, 1) 1 (h a) where
  isOpen := (𝒜.chart a).open_target
  isSimilarityParameter := ⟨one_pos, quaternion_norm_one⟩
  norm_rotation_eq_one := quaternion_norm_one
  isSmoothUnitaryOn := H.isIsomorphism.isBundleIsomorphism.1 a
  segmentParallelTransport_eq x hx y hy := by
    simp only [similarityMap_zero_one_one_apply, BubbleTree.localModel, H.configuration_time_eq]
    exact segmentParallelTransport_coordinatePotential_gaugeTransform (H.standingHypotheses.hasConvexCharts a) ((𝒟.metric _).frame_isSmoothOn a) (H.isAdmissible_right.isSolution.isSmoothConfiguration.isConnection.smooth a) (H.isIsomorphism.isBundleIsomorphism.1 a) (H.potential_eqOn_gaugeTransform a) hx hy
  frame_similarityMap y x := by simp only [similarityMap_zero_one_one_apply, BubbleTree.localModel, H.configuration_time_eq, leftRightMulCLM_one_one, ContinuousLinearMap.id_apply]
  innerCutoff_similarityMap y := by simp only [similarityMap_zero_one_one_apply, BubbleTree.localModel]
  outerCutoff_similarityMap y := by simp only [similarityMap_zero_one_one_apply, BubbleTree.localModel]
  mem_of_innerCutoff_ne_zero y hy := mem_chartTarget_of_innerCutoff_ne_zero C hy
  mem_of_outerCutoff_ne_zero y hy := (C.hasCompactSupport_outerCutoff a).2 (subset_tsupport _ hy)
  energyFunctional_eq_comp_similarityMap φ := by
    simp only [similarityMap_zero_one_one_apply, BubbleTree.localModel, H.configuration_time_eq]
    congr 1
    · congr 1
      funext y
      by_cases hy : C.outerCutoff a y = 0
      · simp [hy]
      rw [antiSelfDualEnergyDensity_gaugeTransform ((𝒟.metric _).frame_isSmoothOn a) (H.isAdmissible_right.isSolution.isSmoothConfiguration.isConnection.smooth a) (H.isIsomorphism.isBundleIsomorphism.1 a) (H.potential_eqOn_gaugeTransform a)
        ((C.hasCompactSupport_outerCutoff a).2 (subset_tsupport _ hy))]
    · refine (Fintype.sum_equiv β _ _ fun c => ?_).symm
      exact ite_congr_of_iff (by rw [H.parent_eq_none_iff, (H.isIsomorphism.basePoint_chartIndex_spinFrame_eq c).1]) (by rw [(H.isIsomorphism.basePoint_chartIndex_spinFrame_eq c).1, H.vertexMass_eq]) rfl
  sum_sq_energyFunctional_rotate_eq y lam := by simp only [leftRightMulCLM_one_one, ContinuousLinearMap.id_apply]
  localSections_eq_smul_groupAction j y hy := by
    simp only [similarityMap_zero_one_one_apply, BubbleTree.localModel, one_pow, one_smul]
    exact (H.framesCorrespond j).1 a hy

theorem isGaugeSimilarOn_localModel_vertex (C : ChartCutoffs 𝒜) {a : Fin 𝒜.numCharts} {v : Fin T.numVertices} (hv : T.basePoint v ∈ (𝒜.chart a).source) :
    IsGaugeSimilarOn P (T.localModel 𝒟.metric C a (some v)) (T'.localModel 𝒟.metric C a (some (β v))) univ (w v) (nodeSpinRotation T T' β w a (some v))
      (u v) := by
  obtain ⟨n1', n2, n3⟩ := H.norm_spinFrame_mul_chartTransition_eq_one hv
  have hk : ‖nodeSpinRotation T T' β w a (some v)‖ = 1 := by
    simp only [nodeSpinRotation, Option.map_some, Option.getD_some]
    rw [norm_mul, norm_star, n3, norm_mul, n1', (H.isSimilarityParameter v).2]; simp
  refine ⟨isOpen_univ, H.isSimilarityParameter v, hk, (H.isIsomorphism.scale_pos_norm_eq_one_unitary v).2.2, fun x _ y _ => ?_, fun y x => ?_, fun y => ?_,
    fun y => rfl, fun _ _ => trivial, fun _ _ => trivial, fun φ => ?_, fun y lam => ?_, fun j y _ => ?_⟩
  · exact segmentParallelTransport_similarityMap_gaugeTransform (H.isAdmissible_right.bubble_isInstanton _).contDiff_potential (H.isIsomorphism.scale_pos_norm_eq_one_unitary v).2.2 (H.isIsomorphism.potential_eq_gaugeTransform_flat v) x y
  · simp only [BubbleTree.localModel, nodeSpinRotation, Option.map_some, Option.getD_some, leftRightMulCLM_apply_leftRightMulCLM, H.chartTransition_snd_fst_eq hv, (H.isIsomorphism.basePoint_chartIndex_spinFrame_eq v).2.2, mul_one,
      one_mul]
    rw [← mul_assoc, mul_star_self_of_norm_eq_one n3, one_mul]
  · exact ite_congr_of_iff (by rw [(H.isIsomorphism.basePoint_chartIndex_spinFrame_eq v).1]) (by rw [(H.isIsomorphism.basePoint_chartIndex_spinFrame_eq v).1]) rfl
  · simp only [BubbleTree.localModel]
    congr 1
    · rw [← integral_pow_four_mul_comp_similarityMap (H.isSimilarityParameter v)]
      congr 1
      funext y
      rw [H.energyDensity_bubble_eq]; ring
    · refine (Fintype.sum_equiv β _ _ fun c => ?_).symm
      simp only [H.parent_eq_some_iff, H.vertexMass_eq]
      split_ifs with hc
      · rw [H.isIsomorphism.attachingPoint_eq_similarity c v hc]
      · rfl
  · have hen := ((Fact.out : TwoChartConnectionProperties) r s V P 0 H.standingHypotheses.isAdmissible (T.bubble v) (H.isAdmissible_left.bubble_isInstanton v)).2.1
    exact sum_sq_firstMoment_comp_isometry _ (norm_leftRightMulCLM_apply hk quaternion_norm_one) _ _ _ (integrable_unitBallBump_mul_smul_rescaled n1' n2 hen y lam) _ _ _ _
  · simp only [BubbleTree.localModel, H.chartTransition_snd_fst_eq hv, (H.isIsomorphism.basePoint_chartIndex_spinFrame_eq v).2.2, (H.framesCorrespond j).2.2 v y, map_smul]
    rw [← mul_apply_eq_comp, ← H.standingHypotheses.isAdmissible.groupAction_commute_quaternionMul, mul_apply_eq_comp]

theorem isGaugeSimilarOn_localModel (C : ChartCutoffs 𝒜) {a : Fin 𝒜.numCharts} {o : Option (Fin T.numVertices)} (ho : BasePointMemChartSource T a o) :
    IsGaugeSimilarOn P (T.localModel 𝒟.metric C a o) (T'.localModel 𝒟.metric C a (o.map β)) (nodeDomain 𝒜 a o) (nodeSimilarity w o) (nodeSpinRotation T T' β w a o)
      (nodeGauge h u a o) := by
  cases o with
  | none => exact H.isGaugeSimilarOn_localModel_root C a
  | some v => exact H.isGaugeSimilarOn_localModel_vertex C (ho v rfl)
end IsomorphicTreesHypotheses

end GaugeSimilarityInvariance
end MonopoleEquations
