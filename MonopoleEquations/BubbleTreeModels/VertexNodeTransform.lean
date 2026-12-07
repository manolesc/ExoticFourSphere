import MonopoleEquations.BubbleTreeModels.MomentIntegrandDomination
import MonopoleEquations.ConnectionsAndCurvature.SelfDualDecompositionIdentities
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentIntegralContinuity

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
variable [MeasurableSpace X] {ι : Type} {l : Filter ι} {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B}
  {p : ThickeningChoice 𝒜 r s V} {ε₀ : ℝ} {k : ℕ} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords} {χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords}
  {T : BubbleTree B p.numWords k} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {m : X → GaugeFactor r s → ℕ}
  {lam : Fin T.numVertices → ι → ℝ} {ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts} {zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace}
  {gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s}

variable (𝒟 z T g lam ch zv gv) in
def vertexNodeTransform (n : ι) (a : Fin 𝒜.numCharts) : Option (Fin T.numVertices) → NodeTransform r s
  | none => ⟨0, ContinuousLinearMap.id ℝ RealFourSpace, 1, g n a⟩
  | some v => ⟨zv a v n, (𝒟.metric (z n).time).frame a (zv a v n) ∘L
      leftRightMulCLM (star ((T.changeCharts (ch a)).spinFrame v).1) (star ((T.changeCharts (ch a)).spinFrame v).2), lam v n, gv a v n⟩
variable (T) in
def BasePointInChartSource (a : Fin 𝒜.numCharts) (o : Option (Fin T.numVertices)) : Prop := ∀ v, o = some v → T.basePoint v ∈ (𝒜.chart a).source

theorem norm_eq_one_of_star_mul_self_eq_one {q : ℍ} (h : star q * q = 1) : ‖q‖ = 1 := by
  have := congrArg norm h
  rw [norm_mul, norm_star, norm_one] at this
  nlinarith [norm_nonneg q]

theorem det_comp_eq_det_of_det_eq_one (A : RealFourSpace →L[ℝ] RealFourSpace) {O : RealFourSpace →L[ℝ] RealFourSpace} (h : O.det = 1) : (A ∘L O).det = A.det := by
  change LinearMap.det ((A : RealFourSpace →ₗ[ℝ] RealFourSpace) ∘ₗ (O : RealFourSpace →ₗ[ℝ] RealFourSpace)) = _
  rw [LinearMap.det_comp, show LinearMap.det (O : RealFourSpace →ₗ[ℝ] RealFourSpace) = 1 from h, mul_one]

variable (hA : TendstoBubbleTreeInAllCharts l hB 𝒟 p ε₀ z χ T S g m lam ch zv gv)
include hA

theorem det_leftRightMulCLM_star_spinFrame_eq_one [Fact LeftRightMulIsDoubleCover] (a : Fin 𝒜.numCharts) (v : Fin T.numVertices) :
    (leftRightMulCLM (star ((T.changeCharts (ch a)).spinFrame v).1) (star ((T.changeCharts (ch a)).spinFrame v).2)).det = 1 := by
  have h1 := (hA.tree_isAdmissible.basePoint_mem_chart_source v).1
  have hu := T.bundle.1.liftedTransition_mem_unitary (T.chartIndex v) (ch a v) (𝒜.chart (T.chartIndex v) (T.basePoint v))
    ⟨(𝒜.chart _).map_source h1, by
      rw [mem_preimage, (𝒜.chart _).left_inv h1]; exact ((hA.chartChoice_spec a).1 v).1⟩
  have u1 := norm_eq_one_of_star_mul_self_eq_one (congrArg (·.1) hu.1)
  have u2 := norm_eq_one_of_star_mul_self_eq_one (congrArg (·.2.1) hu.1)
  refine ((Fact.out : LeftRightMulIsDoubleCover).2.2.1 _ _ ?_ ?_).2.1
  · rw [norm_star]; change ‖_ * _‖ = 1
    rw [norm_mul, (hA.tree_isAdmissible.norm_spinFrame_eq_one_and_unitary v).1, one_mul]; exact u1
  · rw [norm_star]; change ‖_ * _‖ = 1
    rw [norm_mul, (hA.tree_isAdmissible.norm_spinFrame_eq_one_and_unitary v).2.1, one_mul]; exact u2

theorem prod_volumeFactor_vertexNodeTransform [Fact LeftRightMulIsDoubleCover] (σ : BubbleTreeShape 𝒜) (as : Fin σ.numNodes → Option (Fin T.numVertices)) (n : ι) :
    ∏ i, (vertexNodeTransform 𝒟 z T g lam ch zv gv n (σ.chartIndex i) (as i)).volumeScaleFactor = rescalingVolumeFactor 𝒟 z T lam zv σ as n := by
  refine Finset.prod_congr rfl fun i _ => ?_
  cases as i with
  | none => simp [vertexNodeTransform, NodeTransform.volumeScaleFactor, ContinuousLinearMap.det]
  | some v =>
    exact congrArg (fun x => lam v n ^ 5 * |x|) (det_comp_eq_det_of_det_eq_one _ (det_leftRightMulCLM_star_spinFrame_eq_one hA (σ.chartIndex i) v))

theorem vertexNodeTransform_scale_pos (n : ι) (a : Fin 𝒜.numCharts) (o : Option (Fin T.numVertices)) : 0 < (vertexNodeTransform 𝒟 z T g lam ch zv gv n a o).scale := by
  cases o with
  | none => exact one_pos
  | some v => exact ((hA.tendsto_changeCharts a).scale_pos_and_tendsto v).1 n

theorem exists_tendsto_det_vertexNodeTransform_ne_zero [Fact LeftRightMulIsDoubleCover] {a : Fin 𝒜.numCharts} {o : Option (Fin T.numVertices)} (ho : BasePointInChartSource T a o) : ∃ d, d ≠ 0 ∧
    Tendsto (fun n => (vertexNodeTransform 𝒟 z T g lam ch zv gv n a o).linearPart.det) l (𝓝 d) := by
  cases o with
  | none => exact ⟨1, one_ne_zero, by simp [vertexNodeTransform, ContinuousLinearMap.det, tendsto_const_nhds]⟩
  | some v =>
    have hv := ho v rfl
    have hU : 𝒜.chart a (T.basePoint v) ∈ 𝒜.chartTarget a := (𝒜.chart a).map_source hv
    have h1 : Tendsto (zv a v) l (𝓝 (𝒜.chart a (T.basePoint v))) := by
      have : Tendsto (zv a v) l (𝓝 (𝒜.chart (ch a v) (T.basePoint v))) := ((hA.tendsto_changeCharts a).scale_pos_and_tendsto v).2.2
      rwa [(hA.chartChoice_spec a).2 v hv] at this
    have h2 : Tendsto (fun n => (z n).time) l (𝓝 T.configuration.time) := (hA.tendsto_changeCharts a).tendsto_base.tendsto_time
    have h3 := ((𝒟.isSmoothFamily_metric a).continuousOn.continuousAt ((isOpen_univ.prod (𝒜.chart a).open_target).mem_nhds
      (x := (T.configuration.time, 𝒜.chart a (T.basePoint v))) ⟨trivial, hU⟩)).tendsto.comp (h2.prodMk_nhds h1)
    refine ⟨((𝒟.metric T.configuration.time).frame a (𝒜.chart a (T.basePoint v))).det, ?_,
      ((ContinuousLinearMap.continuous_det.tendsto _).comp h3).congr fun n => ?_⟩
    · obtain ⟨e, he⟩ := ((𝒟.metric T.configuration.time).frame_isSmoothOn a).isInvertible _ hU
      rw [← he]; exact e.toLinearEquiv.isUnit_det'.ne_zero
    · exact (det_comp_eq_det_of_det_eq_one _ (det_leftRightMulCLM_star_spinFrame_eq_one hA a v)).symm

omit hA in
variable (T) in
def specialPoints : Set RealFourSpace := range T.attachingPoint ∪ ⋃ a, range fun v => 𝒜.chart a (T.basePoint v)
omit hA [MeasurableSpace X] in
theorem specialPoints_finite : (specialPoints T).Finite := (finite_range _).union (finite_iUnion fun _ => finite_range _)
omit hA [MeasurableSpace X] in
theorem atoms_subset_specialPoints (a : Fin 𝒜.numCharts) (o : Option (Fin T.numVertices)) : T.atoms a o ⊆ specialPoints T := by
  cases o with
  | none => rintro _ ⟨v, _, rfl⟩; exact Or.inr (mem_iUnion.2 ⟨a, v, rfl⟩)
  | some v => rintro _ ⟨c, _, rfl⟩; exact Or.inl ⟨c, rfl⟩
omit hA [MeasurableSpace X] in
theorem goodParameter_of_mem_avoidingParameters {σ : BubbleTreeShape 𝒜} (as : Fin σ.numNodes → Option (Fin T.numVertices)) {θ : σ.ParameterSpace r s}
    (h : θ ∈ avoidingParameters σ r s (unionLinesThroughPairs (specialPoints T))) : T.IsGenericParameter σ as θ := by
  refine ⟨fun a h' => h.1 a (subset_unionLinesThroughPairs (atoms_subset_specialPoints _ _ h')), fun i h' => h.2 i (subset_unionLinesThroughPairs (atoms_subset_specialPoints _ _ h')),
    fun i c _ w hw hw' => eq_of_mem_segment_of_not_mem_unionLinesThroughPairs (F := specialPoints T) ?_ ?_ (atoms_subset_specialPoints _ _ hw') hw⟩
  · unfold BubbleTree.parentBasePoint
    cases σ.parent i with
    | none => exact h.1 _
    | some j => exact h.2 j
  · unfold BubbleTree.attachingPointInChart
    split_ifs
    · exact Or.inr (mem_iUnion.2 ⟨_, c, rfl⟩)
    · exact Or.inl ⟨c, rfl⟩

theorem mem_chartTargetCompl_of_notMem_unionLinesThroughPairs {a : Fin 𝒜.numCharts} {y : RealFourSpace} (hy : y ∈ 𝒜.chartTarget a) (h : y ∉ unionLinesThroughPairs (specialPoints T)) : y ∈ 𝒜.chartTargetOver (↑S)ᶜ a := by
  refine ⟨hy, fun h' => h (subset_unionLinesThroughPairs (Or.inr (mem_iUnion.2 ⟨a, ?_⟩)))⟩
  obtain ⟨v, hv⟩ := ((hA.tendsto_changeCharts a).mem_iff_exists_vertex _).1 h'
  have hv : T.basePoint v = (𝒜.chart a).symm y := hv
  exact ⟨v, by simp only [hv]; exact (𝒜.chart a).right_inv hy⟩

theorem convergesInParameters_transformParameters {σ : BubbleTreeShape 𝒜} {as : Fin σ.numNodes → Option (Fin T.numVertices)} (ho : ∀ i, BasePointInChartSource T (σ.chartIndex i) (as i))
    {θ : ι → σ.ParameterSpace r s} {θ₀ : σ.ParameterSpace r s} (hθ : Tendsto θ l (𝓝 θ₀)) (hp : ∀ i, 0 < (θ₀.2 i).2.1)
    (hG : θ₀ ∈ avoidingParameters σ r s (unionLinesThroughPairs (specialPoints T))) (hU : ∀ i, as i = none → (θ₀.2 i).1 ∈ 𝒜.chartTarget (σ.chartIndex i)) :
    TendstoShapeParameters l 𝒟 z T g lam ch zv gv σ as
      (fun n => transformParameters σ (g n) (fun i => vertexNodeTransform 𝒟 z T g lam ch zv gv n (σ.chartIndex i) (as i)) (θ n)) θ₀ := by
  have r1 : ∀ a, Tendsto (fun n => (θ n).1 a) l (𝓝 (θ₀.1 a)) := tendsto_pi_nhds.1 hθ.fst_nhds
  have r2 : ∀ i, Tendsto (fun n => (θ n).2 i) l (𝓝 (θ₀.2 i)) := tendsto_pi_nhds.1 hθ.snd_nhds
  refine ⟨fun a => ⟨(r1 a).fst_nhds, fun h => tendsto_mul_measurableUnitaryGauge_inv_mul (g := fun n => g n a) ((hA.tendsto_changeCharts a).tendsto_base.eventuallyUnitary a)
    (mem_chartTargetCompl_of_notMem_unionLinesThroughPairs hA h (hG.1 a)) (r1 a).fst_nhds (r1 a).snd_nhds⟩, fun i => ?_⟩
  have q := (r2 i).fst_nhds.prodMk_nhds
    ((r2 i).snd_nhds.fst_nhds.prodMk_nhds (r2 i).snd_nhds.snd_nhds.fst_nhds)
  have hU := hU i
  have ho := ho i
  simp only [transformParameters]
  cases h : as i with
  | none =>
    refine ⟨hp i, by simpa [vertexNodeTransform, NodeTransform.map] using q, ?_⟩
    simpa [vertexNodeTransform, NodeTransform.map] using tendsto_mul_measurableUnitaryGauge_inv_mul (g := fun n => g n (σ.chartIndex i)) ((hA.tendsto_changeCharts (σ.chartIndex i)).tendsto_base.eventuallyUnitary (σ.chartIndex i))
      (mem_chartTargetCompl_of_notMem_unionLinesThroughPairs hA (hU h) (hG.2 i)) (r2 i).fst_nhds (r2 i).snd_nhds.snd_nhds.snd_nhds
  | some v =>
    refine ⟨ho v h, hp i, fun n => ((θ n).2 i).1, Eventually.of_forall fun n => rfl, q.congr fun n => ?_,
      tendsto_mul_measurableUnitaryGauge_inv_mul ((hA.tendsto_changeCharts (σ.chartIndex i)).gauge_unitNear v) ?_ (r2 i).fst_nhds (r2 i).snd_nhds.snd_nhds.snd_nhds⟩
    · simp only [vertexNodeTransform, NodeTransform.map]
      rw [mul_div_cancel_left₀ _ (((hA.tendsto_changeCharts (σ.chartIndex i)).scale_pos_and_tendsto v).1 n).ne']
    · rintro ⟨c, hc, hc'⟩
      have hc : T.parent c = some v := hc
      refine hG.2 i (subset_unionLinesThroughPairs (Or.inl ⟨c, ?_⟩))
      rw [← hc']; simp [BubbleTree.changeCharts, hc]

theorem exists_rescalingVolumeFactor_mul_weightDensity_le [Fact LeftRightMulIsDoubleCover] (C : ChartCutoffs 𝒜) {σ : BubbleTreeShape 𝒜} {as : Fin σ.numNodes → Option (Fin T.numVertices)}
    (ho : ∀ i, BasePointInChartSource T (σ.chartIndex i) (as i)) {τ R : ℝ} (hR : 0 < R) (ht : ∀ᶠ n in l, |(z n).time| ≤ τ) :
    ∃ D, ∀ᶠ n in l, ∀ θ ∈ parameterBox σ r s R, rescalingVolumeFactor 𝒟 z T lam zv σ as n *
      |(BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).weightDensity 𝒟.metric C σ (fun _ => none)
        (transformParameters σ (g n) (fun i => vertexNodeTransform 𝒟 z T g lam ch zv gv n (σ.chartIndex i) (as i)) θ) ε₀| ≤ D := by
  obtain ⟨Dv, hD0, hD⟩ := exists_volume_bound_of_abs_time_le C 𝒟 τ
  choose d hd0 hd using fun i => exists_tendsto_det_vertexNodeTransform_ne_zero hA (ho i)
  refine ⟨∏ i, (|d i| + 1) * Dv * R ^ 5, ?_⟩
  filter_upwards [ht, eventually_all.2 fun i => (hd i).abs.eventually (gt_mem_nhds (lt_add_one |d i|))]
    with n h1 h2 θ hθ
  have hl := fun i => vertexNodeTransform_scale_pos hA n (σ.chartIndex i) (as i)
  rw [← prod_volumeFactor_vertexNodeTransform hA]
  refine (mul_le_mul_of_nonneg_left (abs_weightDensity_le _ _ _ _ _ _ _) (Finset.prod_nonneg fun i _ => by
    have := hl i; unfold NodeTransform.volumeScaleFactor; positivity)).trans ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun i _ => by have := hl i; unfold NodeTransform.volumeScaleFactor; positivity) fun i _ => ?_
  set e := vertexNodeTransform 𝒟 z T g lam ch zv gv n (σ.chartIndex i) (as i)
  have hΛ := ((mem_parameterBox.1 hθ).2 i).2.1
  have hΛ0 : 0 < (θ.2 i).2.1 := (inv_pos.2 hR).trans_le hΛ
  have h3 := hD (σ.chartIndex i) (z n).time (e.map (θ.2 i)).1 h1
  have hl : 0 < e.scale := hl i
  change e.scale ^ 5 * |e.linearPart.det| * |C.innerCutoff (σ.chartIndex i) (e.map (θ.2 i)).1 *
    (((𝒟.metric (z n).time).frame (σ.chartIndex i)).volumeDensity (e.map (θ.2 i)).1 / (e.scale * (θ.2 i).2.1) ^ 5)| ≤ _
  rw [← mul_div_assoc, abs_div, abs_of_pos (a := (e.scale * (θ.2 i).2.1) ^ 5) (by positivity)]
  generalize |C.innerCutoff (σ.chartIndex i) (e.map (θ.2 i)).1 * ((𝒟.metric (z n).time).frame (σ.chartIndex i)).volumeDensity (e.map (θ.2 i)).1| = x at h3
  rw [show e.scale ^ 5 * |e.linearPart.det| * (x / (e.scale * (θ.2 i).2.1) ^ 5) =
    |e.linearPart.det| * x * ((θ.2 i).2.1)⁻¹ ^ 5 by field_simp]
  have h4 : ((θ.2 i).2.1)⁻¹ ≤ R := inv_le_of_inv_le₀ hR hΛ
  calc _ ≤ |e.linearPart.det| * Dv * ((θ.2 i).2.1)⁻¹ ^ 5 := by gcongr
    _ ≤ _ := by gcongr; exact (h2 i).le

theorem eventually_disjoint_region_vertexNodeTransform {a : Fin 𝒜.numCharts} {R : ℝ} (hR : 0 < R)
    (hAp : ∀ v w : Fin T.numVertices, v ≠ w → T.basePoint v ∈ (𝒜.chart a).source →
      T.basePoint w ∈ (𝒜.chart a).source → ∀ᶠ n in l, ∀ μ : ℝ, ∀ Y ∈ closedBall (0 : RealFourSpace) R,
      ∀ Y' ∈ closedBall (0 : RealFourSpace) R, μ / lam v n ∈ Icc R⁻¹ R → μ / lam w n ∈ Icc R⁻¹ R → 0 < R →
      rescalingMap ((𝒟.metric (z n).time).frame a) (zv a v n) (lam v n) ((T.changeCharts (ch a)).spinFrame v) Y ≠
        rescalingMap ((𝒟.metric (z n).time).frame a) (zv a w n) (lam w n) ((T.changeCharts (ch a)).spinFrame w) Y')
    {o o' : Option (Fin T.numVertices)} (h : o ≠ o') (ho : BasePointInChartSource T a o) (ho' : BasePointInChartSource T a o') :
    ∀ᶠ n in l, Disjoint ((vertexNodeTransform 𝒟 z T g lam ch zv gv n a o).imageRegion R) ((vertexNodeTransform 𝒟 z T g lam ch zv gv n a o').imageRegion R) := by
  have key : ∀ v, ∀ᶠ n in l, Disjoint ((vertexNodeTransform 𝒟 z T g lam ch zv gv n a none).imageRegion R)
      ((vertexNodeTransform 𝒟 z T g lam ch zv gv n a (some v)).imageRegion R) := fun v => by
    have h1 : Tendsto (fun n => R * lam v n) l (𝓝 (R * 0)) := ((hA.tendsto_changeCharts a).scale_pos_and_tendsto v).2.1.const_mul R
    rw [mul_zero] at h1
    filter_upwards [h1.eventually (gt_mem_nhds (inv_pos.2 hR))] with n hn
    refine Set.disjoint_left.2 fun ξ h2 h3 => ?_
    have h2 : R⁻¹ ≤ ξ.2.1 / 1 := h2.1.1
    have h3 : ξ.2.1 / lam v n ≤ R := h3.1.2
    rw [div_le_iff₀ (((hA.tendsto_changeCharts a).scale_pos_and_tendsto v).1 n)] at h3
    rw [div_one] at h2
    linarith
  cases o with
  | none =>
    cases o' with
    | none => exact absurd rfl h
    | some w => exact key w
  | some v =>
    cases o' with
    | none => exact (key v).mono fun n hn => hn.symm
    | some w =>
      filter_upwards [hAp v w (fun e => h (congrArg some e)) (ho v rfl) (ho' w rfl)] with n hn
      refine Set.disjoint_left.2 fun ξ ⟨h1, Y, hY, e1⟩ ⟨h2, Y', hY', e2⟩ => ?_
      exact hn ξ.2.1 Y hY Y' hY' h1 h2 hR (e1.symm.trans e2)

end MonopoleEquations.MomentIntegralContinuity
