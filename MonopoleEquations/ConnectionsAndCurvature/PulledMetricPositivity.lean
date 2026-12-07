import MonopoleEquations.ConnectionsAndCurvature.PulledBackMetricOperator
open scoped RealInnerProductSpace ContDiff Manifold Topology
open Set
noncomputable section
namespace MonopoleEquations
namespace MetricInterpolationPath
open MetricAtlasIndependence

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  {𝒜 𝒜' : FiniteAtlas X}

theorem pulledMetricOperator_mem_posDefOperators (e : Fin 𝒜.numCharts → Frame) (G' : OrthonormalFrameMetric 𝒜') {a : Fin 𝒜.numCharts}
    (he : (e a).IsSmoothOn (𝒜.chartTarget a)) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) : pulledMetricOperator e G' a x ∈ posDefOperators := by
  refine ⟨fun v w => ?_, fun u hu => ?_⟩
  · unfold pulledMetricOperator; rw [inner_innerPullbackOperator_apply, real_inner_comm (innerPullbackOperator _ w) v, inner_innerPullbackOperator_apply, real_inner_comm]
  · have hxb := mem_mapOverlap_chartIndex (𝒜' := 𝒜') hx
    have hpa : (𝒜.chart a).symm x ∈ (𝒜.chart a).source := (𝒜.chart a).map_target hx
    have hpb := hxb.2.2
    obtain ⟨v, hv⟩ := exists_mfderiv_chart_eq (𝒜.chart_mem_maximalAtlas a) hpa (e a x u)
    unfold pulledMetricOperator; rw [inner_innerPullbackOperator_apply, coframeCompFrame_apply_of_mfderiv_eq e G' hxb hv]
    refine real_inner_self_pos.2 fun h0 => hu ?_
    have h1 := (G'.frame_isSmoothOn _).frame_apply_coframe ((𝒜'.chart _).map_source hpb)
      (mfderiv (𝓡 4) (𝓡 4) (𝒜'.chart (𝒜'.chartIndex ((𝒜.chart a).symm x))) ((𝒜.chart a).symm x) v)
    rw [h0, map_zero] at h1
    have h2 := inj (𝒜'.chart_mem_maximalAtlas _) hpb h1.symm
    subst h2
    have h4 : e a x u = 0 := by rw [← hv]; exact map_zero _
    have h3 := he.coframe_apply_frame hx u
    rw [h4, map_zero] at h3; exact h3.symm

theorem mul_pulledMetricOperator_eq_of_isLocalIsometry (e : Fin 𝒜.numCharts → Frame) (G' : OrthonormalFrameMetric 𝒜') {a b : Fin 𝒜.numCharts} {O : RealFourSpace → RealFourSpace →L[ℝ] RealFourSpace}
    (hI : (e a).IsLocalIsometry (𝒜.overlap a b) (e b) (𝒜.chartTarget b) (𝒜.transition a b) O) {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) :
    O x * pulledMetricOperator e G' a x = pulledMetricOperator e G' b (𝒜.transition a b x) * O x := by
  have hpa : (𝒜.chart a).symm x ∈ (𝒜.chart a).source := (𝒜.chart a).map_target hx.1
  have hpb : (𝒜.chart a).symm x ∈ (𝒜.chart b).source := hx.2
  have hy : 𝒜.transition a b x ∈ 𝒜.chartTarget b := (𝒜.chart b).map_source hpb
  have hyp : (𝒜.chart b).symm (𝒜.transition a b x) = (𝒜.chart a).symm x := by
    simp only [FiniteAtlas.transition, Function.comp_apply, (𝒜.chart b).left_inv hpb]
  have hinj : Function.Injective (O x) := by
    intro v w h
    have := hI.norm_frameChange_apply x hx (v - w)
    rw [map_sub, h, sub_self, norm_zero] at this
    exact sub_eq_zero.1 (norm_eq_zero.1 this.symm)
  have hOs : Function.Surjective (O x) :=
    (LinearMap.injective_iff_surjective (f := ((O x : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace))).1 hinj
  have hvb : ∀ {u v : RealFourSpace}, mfderiv (𝓡 4) (𝓡 4) (𝒜.chart a) ((𝒜.chart a).symm x) v = e a x u →
      mfderiv (𝓡 4) (𝓡 4) (𝒜.chart b) ((𝒜.chart b).symm (𝒜.transition a b x)) v = e b (𝒜.transition a b x) (O x u) := by
    intro u v hv
    rw [hyp, mfderiv_chart_eq_fderiv_comp_symm (𝒜.chart_mem_maximalAtlas a) (𝒜.chart_mem_maximalAtlas b) hpa hpb, hv, (𝒜.chart a).right_inv hx.1]
    have := congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L u) (hI.fderiv_comp_frame_eq x hx)
    simp only [ContinuousLinearMap.comp_apply] at this
    exact this
  ext1 u; apply ext_inner_right ℝ; intro w
  obtain ⟨u', rfl⟩ := hOs w
  obtain ⟨v, hv⟩ := exists_mfderiv_chart_eq (𝒜.chart_mem_maximalAtlas a) hpa (e a x u)
  obtain ⟨v', hv'⟩ := exists_mfderiv_chart_eq (𝒜.chart_mem_maximalAtlas a) hpa (e a x u')
  simp only [ContinuousLinearMap.mul_apply]
  rw [inner_apply_apply_of_norm_apply (hI.norm_frameChange_apply x hx), inner_pulledMetricOperator_eq_metricInner e G' hx.1 hv hv', inner_pulledMetricOperator_eq_metricInner e G' hy (hvb hv) (hvb hv'), hyp]

theorem convexComb_one_mem_posDefOperators {T : RealFourSpace →L[ℝ] RealFourSpace} (hT : T ∈ posDefOperators) {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) :
    (1 - t) • (1 : RealFourSpace →L[ℝ] RealFourSpace) + t • T ∈ posDefOperators := by
  refine ⟨fun v w => ?_, fun v hv => ?_⟩
  · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hT.1 v w]
  · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, inner_add_left, real_inner_smul_left]
    have h1 := hT.2 v hv
    have h2 : 0 < ⟪v, v⟫ := real_inner_self_pos.2 hv
    rcases ht.2.lt_or_eq with h | h
    · nlinarith [mul_pos (sub_pos.2 h) h2, mul_nonneg ht.1 h1.le]
    · subst h; simp only [sub_self, zero_mul, one_mul, zero_add]; exact h1

theorem mul_convexComb_one_eq_of_mul_eq {O T T' : RealFourSpace →L[ℝ] RealFourSpace} (h : O * T = T' * O) (t : ℝ) :
    O * ((1 - t) • (1 : RealFourSpace →L[ℝ] RealFourSpace) + t • T) = ((1 - t) • (1 : RealFourSpace →L[ℝ] RealFourSpace) + t • T') * O := by
  rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_one,
    one_mul, h]

end MetricInterpolationPath
end MonopoleEquations
