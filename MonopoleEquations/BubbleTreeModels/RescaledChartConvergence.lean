import MonopoleEquations.BubbleTreeModels.RescaledTreeCutoffsUnitQuaternions
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.RescaledTreeConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {ι : Type} {l : Filter ι} {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {ε₀ : ℝ}
  {k : ℕ} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords} {χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {T : BubbleTree B p.numWords k} {S : Finset X}
  {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {m : X → GaugeFactor r s → ℕ} {lam : Fin T.numVertices → ι → ℝ}
  {ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts} {zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace}
  {gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s}

def scaleOrOne (lam : Fin T.numVertices → ι → ℝ) : Option (Fin T.numVertices) → ι → ℝ
  | none, _ => 1
  | some v, n => lam v n
variable (l 𝒟 z T lam ch zv) in
def TendstoInRescaledChart (a : Fin 𝒜.numCharts) (y : ι → RealFourSpace) (Y0 : RealFourSpace) : Option (Fin T.numVertices) → Prop
  | none => Tendsto y l (𝓝 Y0)
  | some v => T.basePoint v ∈ (𝒜.chart a).source ∧ ∃ Y : ι → RealFourSpace, (∀ᶠ n in l,
      y n = rescalingMap ((𝒟.metric (z n).time).frame a) (zv a v n) (lam v n) ((T.changeCharts (ch a)).spinFrame v) (Y n)) ∧
      Tendsto Y l (𝓝 Y0)
variable (T) in
def basePointCoord (a : Fin 𝒜.numCharts) (Y0 : RealFourSpace) : Option (Fin T.numVertices) → RealFourSpace
  | none => Y0
  | some v => 𝒜.chart a (T.basePoint v)

variable (H : TendstoBubbleTreeInAllCharts l hB 𝒟 p ε₀ z χ T S g m lam ch zv gv)
include H

theorem scaleOrOne_pos (a : Fin 𝒜.numCharts) (o n) : 0 < scaleOrOne lam o n := by
  cases o with
  | none => exact one_pos
  | some v => exact ((H.tendsto_changeCharts a).scale_pos_and_tendsto v).1 n

theorem tendsto_frame_apply {a : Fin 𝒜.numCharts} {y : ι → RealFourSpace} {y0 : RealFourSpace} (h0 : y0 ∈ 𝒜.chartTarget a) (hy : Tendsto y l (𝓝 y0)) :
    Tendsto (fun n => (𝒟.metric (z n).time).frame a (y n)) l (𝓝 ((𝒟.metric T.configuration.time).frame a y0)) := by
  have ht : Tendsto (fun n => (z n).time) l (𝓝 T.configuration.time) := (H.tendsto_changeCharts a).tendsto_base.tendsto_time
  have hc := ((𝒟.isSmoothFamily_metric a).continuousOn).continuousAt
    ((isOpen_univ.prod (𝒜.chart a).open_target).mem_nhds (Set.mk_mem_prod (mem_univ T.configuration.time) h0))
  exact hc.tendsto.comp (ht.prodMk_nhds hy)

omit H in
theorem eventually_isInvertible_frame_apply {a : Fin 𝒜.numCharts} {y : ι → RealFourSpace} {y0 : RealFourSpace} (h0 : y0 ∈ 𝒜.chartTarget a) (hy : Tendsto y l (𝓝 y0)) :
    ∀ᶠ n in l, ((𝒟.metric (z n).time).frame a (y n)).IsInvertible :=
  (hy.eventually ((𝒜.chart a).open_target.mem_nhds h0)).mono fun _ hn => ((𝒟.metric _).frame_isSmoothOn a).isInvertible _ hn

theorem tendsto_vertexCoord_chart_basePoint {a : Fin 𝒜.numCharts} {v : Fin T.numVertices} (hv : T.basePoint v ∈ (𝒜.chart a).source) :
    Tendsto (zv a v) l (𝓝 (𝒜.chart a (T.basePoint v))) := by
  have := ((H.tendsto_changeCharts a).scale_pos_and_tendsto v).2.2
  change Tendsto _ l (𝓝 (𝒜.chart (ch a v) (T.basePoint v))) at this
  rwa [(H.chartChoice_spec a).2 v hv] at this

theorem spinFrame_changeCharts {a : Fin 𝒜.numCharts} {v : Fin T.numVertices} (hv : T.basePoint v ∈ (𝒜.chart a).source) :
    (T.changeCharts (ch a)).spinFrame v = ((T.spinFrame v).1 * (T.chartTransition a v).1, (T.spinFrame v).2 * (T.chartTransition a v).2.1) := by
  simp only [BubbleTree.changeCharts, BubbleTree.chartTransition, (H.chartChoice_spec a).2 v hv]

theorem norm_spinFrame_changeCharts {a : Fin 𝒜.numCharts} {v : Fin T.numVertices} (hv : T.basePoint v ∈ (𝒜.chart a).source) :
    ‖((T.changeCharts (ch a)).spinFrame v).1‖ = 1 ∧ ‖((T.changeCharts (ch a)).spinFrame v).2‖ = 1 := by
  have h1 := (H.tree_isAdmissible.basePoint_mem_chart_source v).1
  have hk : T.chartTransition a v ∈ unitary (SpinGaugeMonoid r s) := T.bundle.1.liftedTransition_mem_unitary _ _ _
    ⟨(𝒜.chart _).map_source h1, by simpa [(𝒜.chart _).left_inv h1] using hv⟩
  rw [spinFrame_changeCharts H hv]
  simp [(norm_spinComponents_eq_one_of_mem_unitary hk).1, (norm_spinComponents_eq_one_of_mem_unitary hk).2, (H.tree_isAdmissible.norm_spinFrame_eq_one_and_unitary v).1, (H.tree_isAdmissible.norm_spinFrame_eq_one_and_unitary v).2.1]

theorem tendsto_basePointCoord_of_tendstoInRescaledChart {a : Fin 𝒜.numCharts} {y : ι → RealFourSpace} {Y0 : RealFourSpace} {o} (h : TendstoInRescaledChart l 𝒟 z T lam ch zv a y Y0 o) :
    Tendsto y l (𝓝 (basePointCoord T a Y0 o)) := by
  cases o with
  | none => exact h
  | some v =>
    obtain ⟨hv, Y, hy, hY⟩ := h
    refine Tendsto.congr' (EventuallyEq.symm hy) ?_
    have := (tendsto_vertexCoord_chart_basePoint H hv).add (((H.tendsto_changeCharts a).scale_pos_and_tendsto v).2.1.smul (tendsto_clm_apply
      (tendsto_frame_apply H ((𝒜.chart a).map_source hv) (tendsto_vertexCoord_chart_basePoint H hv))
      (((leftRightMulCLM (star ((T.changeCharts (ch a)).spinFrame v).1) (star ((T.changeCharts (ch a)).spinFrame v).2)).continuous.tendsto
        _).comp hY)))
    rw [zero_smul, add_zero] at this
    exact this

theorem tendsto_scale_div_scaleOrOne_parent_zero (a : Fin 𝒜.numCharts) (w : Fin T.numVertices) :
    Tendsto (fun n => lam w n / scaleOrOne lam (T.parent w) n) l (𝓝 0) := by
  cases hw : T.parent w with
  | none => simpa [scaleOrOne] using ((H.tendsto_changeCharts a).scale_pos_and_tendsto w).2.1
  | some u => exact ((H.tendsto_changeCharts a).child_scale_and_centre w u hw).1

theorem tendsto_scale_div_scaleOrOne_of_isDescendant (a : Fin 𝒜.numCharts) {w c : Fin T.numVertices} (h : IsDescendant T.parent w c) :
    Tendsto (fun n => lam w n / scaleOrOne lam (T.parent c) n) l (𝓝 0) := by
  induction h with
  | refl => exact tendsto_scale_div_scaleOrOne_parent_zero H a w
  | @tail b c _ hc ih =>
    rw [hc] at ih
    have := ih.mul (tendsto_scale_div_scaleOrOne_parent_zero H a c)
    rw [zero_mul] at this
    refine this.congr fun n => ?_
    have := ((H.tendsto_changeCharts a).scale_pos_and_tendsto c).1 n
    simp only [scaleOrOne]; field_simp

theorem basePoint_eq_of_isDescendant {w c : Fin T.numVertices} (h : IsDescendant T.parent w c) : T.basePoint w = T.basePoint c := by
  induction h with
  | refl => rfl
  | tail _ hc ih => exact ih.trans (H.tree_isAdmissible.parent_lt_and_basePoint_eq _ _ hc).2.1

variable [Fact LeftRightMulIsDoubleCover]
theorem tendstoInRescaledChart_parent {a : Fin 𝒜.numCharts} {y : ι → RealFourSpace} {Y0 : RealFourSpace} {w}
    (h : TendstoInRescaledChart l 𝒟 z T lam ch zv a y Y0 (some w)) : TendstoInRescaledChart l 𝒟 z T lam ch zv a y (T.attachingPointInChart a w) (T.parent w) := by
  cases hw : T.parent w with
  | none =>
    have := tendsto_basePointCoord_of_tendstoInRescaledChart H h
    simpa [TendstoInRescaledChart, BubbleTree.attachingPointInChart, hw, basePointCoord] using this
  | some u =>
    obtain ⟨hv, Y, hy, hY⟩ := h
    have hu : T.basePoint u ∈ (𝒜.chart a).source := (H.tree_isAdmissible.parent_lt_and_basePoint_eq _ _ hw).2.1 ▸ hv
    obtain ⟨h0, yy, hyy, he⟩ := (H.tendsto_changeCharts a).child_scale_and_centre w u hw
    have hatt : (T.changeCharts (ch a)).attachingPoint w = T.attachingPointInChart a w := by
      simp [BubbleTree.changeCharts, BubbleTree.attachingPointInChart, hw]
    have hch : (T.changeCharts (ch a)).chartIndex w = a := (H.chartChoice_spec a).2 w hv
    rw [hatt] at hyy
    rw [hch] at he
    set q := (T.changeCharts (ch a)).spinFrame u
    set q' := (T.changeCharts (ch a)).spinFrame w
    have hU := (𝒜.chart a).map_source hu
    refine ⟨hu, fun n => yy n + (lam w n / lam u n) • leftRightMulCLM q.1 q.2
      (((𝒟.metric (z n).time).frame a (zv a u n)).inverse ((𝒟.metric (z n).time).frame a (zv a w n)
        (leftRightMulCLM (star q'.1) (star q'.2) (Y n)))), ?_, ?_⟩
    · filter_upwards [hy, he, eventually_isInvertible_frame_apply (𝒟 := 𝒟) (z := z) hU (tendsto_vertexCoord_chart_basePoint H hu)] with n h1 h2 h3
      have hc := fun v => congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L v)
        (leftRightMulCLM_comp_star_eq_id (norm_spinFrame_changeCharts H hu).1 (norm_spinFrame_changeCharts H hu).2).2
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hc
      have hl := (((H.tendsto_changeCharts a).scale_pos_and_tendsto u).1 n).ne'
      have h4 : ∀ v, (𝒟.metric (z n).time).frame a (zv a u n) (((𝒟.metric (z n).time).frame a (zv a u n)).inverse v) = v :=
        fun v => (h3.inverse_apply_eq.1 rfl).symm
      rw [h1]
      simp only [rescalingMap] at h2 ⊢
      rw [map_add, map_add, smul_add, ← add_assoc, ← h2, map_smul, map_smul, hc, h4, smul_smul,
        mul_div_cancel₀ _ hl]
    · have := hyy.add (h0.smul (((leftRightMulCLM q.1 q.2).continuous.tendsto _).comp (tendsto_clm_apply
        (tendsto_inverse_of_isInvertible (tendsto_frame_apply H hU (tendsto_vertexCoord_chart_basePoint H hu)) (((𝒟.metric _).frame_isSmoothOn a).isInvertible _ hU))
        (tendsto_clm_apply (tendsto_frame_apply H ((𝒜.chart a).map_source hv) (tendsto_vertexCoord_chart_basePoint H hv))
          (((leftRightMulCLM (star q'.1) (star q'.2)).continuous.tendsto _).comp hY)))))
      rw [zero_smul, add_zero] at this
      exact this

theorem tendstoInRescaledChart_of_isDescendant {a : Fin 𝒜.numCharts} {y : ι → RealFourSpace} {Y0 : RealFourSpace} {w c}
    (h : TendstoInRescaledChart l 𝒟 z T lam ch zv a y Y0 (some w)) (hb : IsDescendant T.parent w c) :
    TendstoInRescaledChart l 𝒟 z T lam ch zv a y (T.attachingPointInChart a c) (T.parent c) := by
  induction hb with
  | refl => exact tendstoInRescaledChart_parent H h
  | tail _ hc ih => rw [hc] at ih; exact tendstoInRescaledChart_parent H ih

theorem isInvertible_localModel_frame (C : ChartCutoffs 𝒜) {a : Fin 𝒜.numCharts} {y : ι → RealFourSpace} {Y0 : RealFourSpace} {o}
    (h : TendstoInRescaledChart l 𝒟 z T lam ch zv a y Y0 o) (hU : basePointCoord T a Y0 o ∈ 𝒜.chartTarget a) :
    ((T.localModel 𝒟.metric C a o).frame Y0).IsInvertible := by
  cases o with
  | none => exact ((𝒟.metric _).frame_isSmoothOn a).isInvertible _ hU
  | some v =>
    have := norm_spinFrame_changeCharts H h.1
    rw [spinFrame_changeCharts H h.1] at this
    exact isInvertible_leftRightMulCLM this.1 this.2

theorem tendsto_smul_frame_inverse_sub (C : ChartCutoffs 𝒜) {a : Fin 𝒜.numCharts} {y y' : ι → RealFourSpace} {Y0 Y0' : RealFourSpace} {o}
    (h : TendstoInRescaledChart l 𝒟 z T lam ch zv a y Y0 o) (h' : TendstoInRescaledChart l 𝒟 z T lam ch zv a y' Y0' o)
    (hU : basePointCoord T a Y0' o ∈ 𝒜.chartTarget a) :
    Tendsto (fun n => (scaleOrOne lam o n)⁻¹ • ((𝒟.metric (z n).time).frame a (y' n)).inverse (y n - y' n)) l
      (𝓝 (((T.localModel 𝒟.metric C a o).frame Y0').inverse (Y0 - Y0'))) := by
  have hI := ((𝒟.metric T.configuration.time).frame_isSmoothOn a).isInvertible _ hU
  have hi := tendsto_inverse_of_isInvertible (tendsto_frame_apply H hU (tendsto_basePointCoord_of_tendstoInRescaledChart H h')) hI
  cases o with
  | none => simpa [scaleOrOne, BubbleTree.localModel, basePointCoord] using tendsto_clm_apply hi (Tendsto.sub h h')
  | some v =>
    obtain ⟨hv, Y, hy, hY⟩ := h
    obtain ⟨-, Y', hy', hY'⟩ := h'
    have hn := norm_spinFrame_changeCharts H hv
    have e1 : (T.localModel 𝒟.metric C a (some v)).frame Y0' =
        leftRightMulCLM ((T.changeCharts (ch a)).spinFrame v).1 ((T.changeCharts (ch a)).spinFrame v).2 := by rw [spinFrame_changeCharts H hv]; rfl
    rw [e1, inverse_leftRightMulCLM hn.1 hn.2]
    have := tendsto_clm_apply hi (tendsto_clm_apply (tendsto_frame_apply H hU (tendsto_vertexCoord_chart_basePoint H hv)) (((leftRightMulCLM
      (star ((T.changeCharts (ch a)).spinFrame v).1) (star ((T.changeCharts (ch a)).spinFrame v).2)).continuous.tendsto
        _).comp (hY.sub hY')))
    rw [hI.inverse_apply_eq.2 rfl] at this
    refine this.congr' ?_
    filter_upwards [hy, hy'] with n h1 h2
    have hl := (((H.tendsto_changeCharts a).scale_pos_and_tendsto v).1 n).ne'
    have : y n - y' n = lam v n • (𝒟.metric (z n).time).frame a (zv a v n) (leftRightMulCLM (star ((T.changeCharts (ch a)).spinFrame v).1)
        (star ((T.changeCharts (ch a)).spinFrame v).2) (Y n - Y' n)) := by
      rw [h1, h2]; simp only [rescalingMap, map_sub, smul_sub]; abel
    rw [this, map_smul, smul_smul]
    simp [scaleOrOne, hl]

end MonopoleEquations.RescaledTreeConvergence
