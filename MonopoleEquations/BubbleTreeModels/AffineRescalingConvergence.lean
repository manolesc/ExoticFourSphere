import MonopoleEquations.BubbleTreeModels.VertexLocalModelConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RescaledLocalModelConvergence

variable {r s k : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {ι : Type} {l : Ultrafilter ι} {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {ε₀ : ℝ}
  {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords} {χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {T : BubbleTree B p.numWords k} {S : Finset X}
  {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {m : X → GaugeFactor r s → ℕ} {lam : Fin T.numVertices → ι → ℝ}
  {ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts} {zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace}
  {gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s}

structure AffineConvergence (l : Filter ι) (R : ι → RealFourSpace → RealFourSpace) (y : ι → RealFourSpace) (Ln : ι → RealFourSpace →L[ℝ] RealFourSpace) (Y : ι → RealFourSpace) (Y₀ : RealFourSpace)
    (L₀ : RealFourSpace →L[ℝ] RealFourSpace) : Prop where
  tendsto_point : Tendsto Y l (𝓝 Y₀)
  isInvertible_limit : L₀.IsInvertible
  exists_affine_decomposition : ∃ (b : ι → RealFourSpace) (D L : ι → RealFourSpace →L[ℝ] RealFourSpace), Tendsto L l (𝓝 L₀) ∧ ∀ᶠ n in l, (D n).IsInvertible ∧
    Ln n = D n ∘L L n ∧ y n = R n (Y n) ∧ ∀ x, R n x = b n + D n x

theorem AffineConvergence.exists_tendsto_of_add_apply {l : Filter ι} {R : ι → RealFourSpace → RealFourSpace} {y : ι → RealFourSpace} {Ln : ι → RealFourSpace →L[ℝ] RealFourSpace} {Y : ι → RealFourSpace} {Y₀ : RealFourSpace}
    {L₀ : RealFourSpace →L[ℝ] RealFourSpace} (h : AffineConvergence l R y Ln Y Y₀ L₀) (w : ι → RealFourSpace) (w₀ : RealFourSpace) (hw : Tendsto w l (𝓝 w₀)) :
    ∃ u : ι → RealFourSpace, Tendsto u l (𝓝 (Y₀ + L₀ w₀)) ∧ ∀ᶠ n in l, y n + Ln n (w n) = R n (u n) := by
  obtain ⟨b, D, L, h1, h2⟩ := h.exists_affine_decomposition
  refine ⟨fun n => Y n + L n (w n), h.tendsto_point.add (tendsto_clm_apply h1 hw), h2.mono fun n hn => ?_⟩
  rw [hn.2.1, hn.2.2.1, hn.2.2.2, hn.2.2.2]
  simp [add_assoc]

theorem AffineConvergence.tendsto_inverse_sub {l : Filter ι} {R : ι → RealFourSpace → RealFourSpace} {y : ι → RealFourSpace} {Ln : ι → RealFourSpace →L[ℝ] RealFourSpace} {Y : ι → RealFourSpace} {Y₀ : RealFourSpace}
    {L₀ : RealFourSpace →L[ℝ] RealFourSpace} (h : AffineConvergence l R y Ln Y Y₀ L₀) {u W : ι → RealFourSpace} {W₀ : RealFourSpace} (hW : Tendsto W l (𝓝 W₀))
    (hu : ∀ᶠ n in l, u n = R n (W n)) :
    Tendsto (fun n => (Ln n).inverse (u n - y n)) l (𝓝 (L₀.inverse (W₀ - Y₀))) := by
  obtain ⟨b, D, L, h1, h2⟩ := h.exists_affine_decomposition
  obtain ⟨h3, h4⟩ := tendsto_inverse_of_isInvertible h.isInvertible_limit h1
  refine (tendsto_clm_apply h3 (hW.sub h.tendsto_point)).congr' ?_
  filter_upwards [h2, h4, hu] with n hn e1 e2
  symm
  rw [hn.2.1, (hn.1.comp e1).inverse_apply_eq, e2, hn.2.2.1, hn.2.2.2, hn.2.2.2]
  simp [e1.self_apply_inverse]

variable (𝒟 z T lam ch zv) in
def vertexRescalingMap (a : Fin 𝒜.numCharts) : Option (Fin T.numVertices) → ι → RealFourSpace → RealFourSpace
  | none => fun _ x => x
  | some v => fun n => rescalingMap ((𝒟.metric (z n).time).frame a) (zv a v n) (lam v n) ((T.changeCharts (ch a)).spinFrame v)
variable (T g gv) in
def gaugeSequenceAt (a : Fin 𝒜.numCharts) : Option (Fin T.numVertices) → ι → RealFourSpace → GaugeAmbientAlgebra r s
  | none => fun n => g n a
  | some v => gv a v
variable (T) in
def domainAt (a : Fin 𝒜.numCharts) : Option (Fin T.numVertices) → Set RealFourSpace
  | none => 𝒜.chartTarget a
  | some _ => univ

theorem tendsto_leftRightMulCLM_gaugeGroup {l : Filter ι} {h : ι → GaugeGroup 1 0} {h₀ : GaugeGroup 1 0} (hh : Tendsto h l (𝓝 h₀)) :
    Tendsto (fun n => leftRightMulCLM ((h n).1.1 0) 1) l (𝓝 (leftRightMulCLM (h₀.1.1 0) 1)) := by
  have : Continuous fun h : GaugeGroup 1 0 => h.1.1 0 :=
    (continuous_apply 0).comp (continuous_fst.comp continuous_subtype_val)
  exact ((continuous_leftRightMulCLM_one.comp this).tendsto h₀).comp hh

variable [Fact FieldStrengthPullbackNaturality] [Fact SegmentParallelTransportProperties] [Fact LeftRightMulIsDoubleCover] [Fact BlowUpFrameTendstoFlat]
  (H : TendstoBubbleTreeInAllCharts (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (C : ChartCutoffs 𝒜) {a : Fin 𝒜.numCharts}
include H

theorem localModelConvergence_of_tendstoBubbleParameters (hs : 𝒜.HasConvexCharts) {ξ : ι → BubbleParameters r s} {ξ₀ : BubbleParameters r s} {o : Option (Fin T.numVertices)}
    (h : TendstoBubbleParameters l 𝒟 z T g lam ch zv gv a ξ ξ₀ o) (hρ : (T.localModel 𝒟.metric C a o).innerCutoff ξ₀.1 ≠ 0)
    (hg : ξ₀.1 ∉ T.atoms a o) :
    LocalModelConvergence l (fun n => (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).localModel 𝒟.metric C a none) (T.localModel 𝒟.metric C a o) (𝒜.chartTarget a) (domainAt T a o)
      (T.atoms a o) (vertexRescalingMap 𝒟 z T lam ch zv a o) (gaugeSequenceAt T g gv a o) ∧ ∃ Y,
    BasePointConvergence l (𝒜.chartTarget a) (domainAt T a o) (T.atoms a o) (vertexRescalingMap 𝒟 z T lam ch zv a o) (gaugeSequenceAt T g gv a o) (fun n => (ξ n).1)
      (fun n => (ξ n).2.2.2) Y ξ₀.1 ξ₀.2.2.2 ∧
    AffineConvergence l (vertexRescalingMap 𝒟 z T lam ch zv a o) (fun n => (ξ n).1)
      (fun n => ((BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).localModel 𝒟.metric C a none).linearPart (ξ n)) Y ξ₀.1
      ((T.localModel 𝒟.metric C a o).linearPart ξ₀) := by
  have hrot := isInvertible_leftRightMulCLM (norm_gaugeGroup_one_zero_apply ξ₀.2.2.1) (norm_one (α := ℍ))
  have hU : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target
  cases o with
  | none =>
    obtain ⟨h0, h1, h2⟩ := h
    have hm := (mem_chartTarget_and_outerCutoff_eq_one_of_ne_zero C hρ).1
    have t1 := (continuous_fst.tendsto _).comp h1
    have t2 := ((continuous_fst.comp continuous_snd).tendsto _).comp h1
    have t3 := tendsto_leftRightMulCLM_gaugeGroup (((continuous_snd.comp continuous_snd).tendsto _).comp h1)
    refine ⟨localModelConvergence_root H C a hs, fun n => (ξ n).1, ⟨?_, t1, ⟨hm, hg⟩, h2⟩, t1,
      isInvertible_smul ((((𝒟.metric T.configuration.time).frame_isSmoothOn a).isInvertible _ hm).comp hrot) h0.ne', fun _ => 0,
      fun _ => ContinuousLinearMap.id ℝ RealFourSpace, _, t2.smul (tendsto_clm_comp (tendsto_apply_of_tendstoSmoothLocally (tendstoSmoothLocally_metric_frame H a) hm t1) t3),
      Eventually.of_forall fun n => ⟨⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩, rfl, rfl, fun x => ?_⟩⟩
    · filter_upwards [t1 (hU.mem_nhds hm)] with n hn using ⟨rfl, hn⟩
    · simp [vertexRescalingMap]
  | some v =>
    obtain ⟨hv, h0, Y, hY, h1, h2⟩ := h
    have hρ' : C.innerCutoff a (𝒜.chart a (T.basePoint v)) ≠ 0 := by simpa [BubbleTree.localModel, hv] using hρ
    have t1 := (continuous_fst.tendsto _).comp h1
    have t2 := ((continuous_fst.comp continuous_snd).tendsto _).comp h1
    have t3 := tendsto_leftRightMulCLM_gaugeGroup (((continuous_snd.comp continuous_snd).tendsto _).comp h1)
    obtain ⟨n1, n2⟩ := norm_spinFrame_changeCharts H hv
    have hfr : (T.localModel 𝒟.metric C a (some v)).linearPart ξ₀ = ξ₀.2.1 • ((ContinuousLinearMap.id ℝ RealFourSpace ∘L
        leftRightMulCLM ((T.changeCharts (ch a)).spinFrame v).1 ((T.changeCharts (ch a)).spinFrame v).2) ∘L leftRightMulCLM (ξ₀.2.2.1.1.1 0) 1) := by
      rw [spinFrame_changeCharts H hv]; rfl
    have hframe := tendsto_apply_of_tendstoSmoothLocally (rescaledFrame_tendsto_flat_and_rescalingMap_mem_ball H hv).1 (mem_univ _) t1
    refine ⟨localModelConvergence_vertex H C hv hs hρ', Y, ⟨?_, t1, ⟨mem_univ _, hg⟩, h2⟩, t1, ?_, zv a v,
      fun n => lam v n • ((𝒟.metric (z n).time).frame a (zv a v n) ∘L leftRightMulCLM (star ((T.changeCharts (ch a)).spinFrame v).1)
        (star ((T.changeCharts (ch a)).spinFrame v).2)), _,
      hfr ▸ t2.smul (tendsto_clm_comp (tendsto_clm_comp hframe tendsto_const_nhds) t3), ?_⟩
    · filter_upwards [hY, tendsto_rescalingMap H hv t1 (hU.mem_nhds ((𝒜.chart a).map_source hv))] with n e1 e2
      exact ⟨e1, e1 ▸ e2⟩
    · rw [hfr]
      exact isInvertible_smul ((isInvertible_leftRightMulCLM n1 n2).comp hrot) h0.ne'
    · filter_upwards [hY, (rescaledFrame_tendsto_flat_and_rescalingMap_mem_ball H hv).2 1 one_pos 0] with n e1 e2
      have hl := ((H.tendsto_changeCharts a).scale_pos_and_tendsto v).1 n
      have hi := e2.1.comp (isInvertible_leftRightMulCLM ((norm_star _).trans n1) ((norm_star _).trans n2))
      refine ⟨isInvertible_smul hi hl.ne', ?_, e1, fun x => rfl⟩
      ext1 w
      have e3 : ∀ u, leftRightMulCLM (star ((T.changeCharts (ch a)).spinFrame v).1) (star ((T.changeCharts (ch a)).spinFrame v).2)
          (leftRightMulCLM ((T.changeCharts (ch a)).spinFrame v).1 ((T.changeCharts (ch a)).spinFrame v).2 u) = u := fun u =>
        congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L u) (leftRightMulCLM_comp_star_eq_id n1 n2).2
      have e4 := hi.self_apply_inverse
      simp only [ContinuousLinearMap.comp_apply] at e4
      simp only [ChartPotentialData.linearPart, BubbleTree.localModel, BubbleTree.ofStabilizedConfiguration, rescaledFrame, smul_apply, ContinuousLinearMap.comp_apply, map_smul,
        Function.comp_apply, e3, e4, smul_smul, ← e1]
      rw [div_mul_cancel₀ _ hl.ne']

omit [Fact FieldStrengthPullbackNaturality] [Fact SegmentParallelTransportProperties] in
theorem exists_tendsto_attachingPointInChart {ξ : ι → BubbleParameters r s} {ξ₀ : BubbleParameters r s} {c : Fin T.numVertices}
    (h : TendstoBubbleParameters l 𝒟 z T g lam ch zv gv a ξ ξ₀ (some c)) :
    ∃ W : ι → RealFourSpace, Tendsto W l (𝓝 (T.attachingPointInChart a c)) ∧
      ∀ᶠ n in (l : Filter ι), (ξ n).1 = vertexRescalingMap 𝒟 z T lam ch zv a (T.parent c) n (W n) := by
  obtain ⟨hv, h0, Y, hY, h1, h2⟩ := h
  have t1 := (continuous_fst.tendsto _).comp h1
  cases hp : T.parent c with
  | none =>
    refine ⟨_, ?_, hY⟩
    simp only [BubbleTree.attachingPointInChart, hp, if_true]
    exact tendsto_rescalingMap H hv t1
  | some u =>
    have hpt := (H.tree_isAdmissible.parent_lt_and_basePoint_eq c u hp).2.1
    have hu : T.basePoint u ∈ (𝒜.chart a).source := hpt ▸ hv
    obtain ⟨r1, y, hy, ey⟩ := (H.tendsto_changeCharts a).child_scale_and_centre c u hp
    rw [chartIndex_changeCharts H hv] at ey
    have hatt : (T.changeCharts (ch a)).attachingPoint c = T.attachingPointInChart a c := by simp [BubbleTree.changeCharts, BubbleTree.attachingPointInChart, hp]
    rw [hatt] at hy
    obtain ⟨n1, n2⟩ := norm_spinFrame_changeCharts H hu
    have hm := (𝒜.chart a).map_source hu
    have eu := tendsto_apply_of_tendstoSmoothLocally (tendstoSmoothLocally_metric_frame H a) hm (tendsto_rescalingCenter H hu)
    have ec := tendsto_apply_of_tendstoSmoothLocally (tendstoSmoothLocally_metric_frame H a) ((𝒜.chart a).map_source hv) (tendsto_rescalingCenter H hv)
    obtain ⟨i1, i2⟩ := tendsto_inverse_of_isInvertible ((((𝒟.metric T.configuration.time).frame_isSmoothOn a).isInvertible _ hm).comp
      (isInvertible_leftRightMulCLM ((norm_star _).trans n1) ((norm_star _).trans n2))) (tendsto_clm_comp eu tendsto_const_nhds)
    have := hy.add (r1.smul (tendsto_clm_apply i1 (tendsto_clm_apply ec (tendsto_clm_apply (L := fun _ => leftRightMulCLM
      (star ((T.changeCharts (ch a)).spinFrame c).1) (star ((T.changeCharts (ch a)).spinFrame c).2)) tendsto_const_nhds t1))))
    rw [zero_smul, add_zero] at this
    refine ⟨_, this, ?_⟩
    filter_upwards [hY, ey, i2] with n e1 e2 e3
    have hl := ((H.tendsto_changeCharts a).scale_pos_and_tendsto u).1 n
    have e4 := e3.self_apply_inverse
    simp only [ContinuousLinearMap.comp_apply] at e4
    rw [e1]
    simp only [vertexRescalingMap, rescalingMap, map_add, map_smul, e4, smul_add, smul_smul, Function.comp_apply] at e2 ⊢
    rw [mul_div_cancel₀ _ hl.ne', ← add_assoc, ← e2]

end RescaledLocalModelConvergence
end MonopoleEquations
