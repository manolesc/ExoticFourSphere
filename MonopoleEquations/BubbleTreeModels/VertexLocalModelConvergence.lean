import MonopoleEquations.BubbleTreeModels.SectionPairingConvergence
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

theorem mem_chartTarget_and_outerCutoff_eq_one_of_ne_zero (C : ChartCutoffs 𝒜) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (h : C.innerCutoff a x ≠ 0) : x ∈ 𝒜.chartTarget a ∧ C.outerCutoff a x = 1 := by
  have h1 : C.outerCutoff a x = 1 := (C.outerCutoff_eventually_eq_one a).self_of_nhdsSet x (subset_tsupport _ h)
  exact ⟨(C.hasCompactSupport_outerCutoff a).2 (subset_tsupport _ (by simp [h1])), h1⟩

theorem quaternion_norm_eq_one_of_star_mul_self {q : ℍ} (h1 : star q * q = 1) : ‖q‖ = 1 := by
  have h2 := CStarRing.norm_star_mul_self (x := q)
  rw [h1, norm_one] at h2
  nlinarith [norm_nonneg q]

variable (H : TendstoBubbleTreeInAllCharts (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (C : ChartCutoffs 𝒜) (a : Fin 𝒜.numCharts)
include H

theorem chartTargetOver_compl_eq_chartTarget_diff_atoms : 𝒜.chartTargetOver (↑S)ᶜ a = 𝒜.chartTarget a \ T.atoms a none := by
  ext x
  simp only [FiniteAtlas.chartTargetOver, BubbleTree.atoms, mem_inter_iff, mem_preimage, mem_compl_iff, Finset.mem_coe, Set.mem_sdiff,
    mem_ofPred_eq, (H.tendsto_changeCharts a).mem_iff_exists_vertex]
  refine and_congr_right fun hx => not_congr ⟨?_, ?_⟩
  · rintro ⟨v, hv⟩
    have hv' : T.basePoint v = (𝒜.chart a).symm x := hv
    exact ⟨v, hv' ▸ (𝒜.chart a).map_target hx, by rw [hv', (𝒜.chart a).right_inv hx]⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, ((𝒜.chart a).left_inv hv).symm⟩

theorem tendstoSmoothLocally_metric_frame : TendstoSmoothLocally l (𝒜.chartTarget a) (fun n => (𝒟.metric (z n).time).frame a) ((𝒟.metric T.configuration.time).frame a) :=
  tendstoSmoothLocally_of_contDiffOn_prod (F := fun t => (𝒟.metric t).frame a) (𝒜.chart a).open_target (𝒟.isSmoothFamily_metric a) (H.tendsto_changeCharts a).tendsto_base.tendsto_time

omit H in
theorem admissibleDomain_localModel_root [Fact FieldStrengthPullbackNaturality] (hs : 𝒜.HasConvexCharts) {T : BubbleTree B p.numWords k} (hT : T.IsAdmissible 𝒟 ε₀) :
    AdmissibleDomain (T.localModel 𝒟.metric C a none) (𝒜.chartTarget a) :=
  ⟨(𝒜.chart a).open_target, hs a, contDiffOn_coordinatePotential ((𝒟.metric T.configuration.time).frame_isSmoothOn a) (hT.isSolution.isSmoothConfiguration.isConnection.smooth a),
    (C.contDiff_innerCutoff_outerCutoff a).2.continuous, (C.hasCompactSupport_outerCutoff a).2, fun x => abs_le.2 ⟨le_trans (by norm_num) (C.cutoffs_nonneg_le_one a x).2.2.1, (C.cutoffs_nonneg_le_one a x).2.2.2⟩⟩

theorem localModelConvergence_root [Fact FieldStrengthPullbackNaturality] [Fact SegmentParallelTransportProperties] (hs : 𝒜.HasConvexCharts) :
    LocalModelConvergence l (fun n => (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).localModel 𝒟.metric C a none) (T.localModel 𝒟.metric C a none) (𝒜.chartTarget a) (𝒜.chartTarget a)
      (T.atoms a none) (fun _ x => x) (fun n => g n a) := by
  have hA := (H.tendsto_changeCharts a).tendsto_base.tendsto_potential a
  have hu := (H.tendsto_changeCharts a).tendsto_base.eventuallyUnitary a
  rw [chartTargetOver_compl_eq_chartTarget_diff_atoms H] at hA hu
  refine ⟨?_, H.eventually_trivialTree_isAdmissible.mono fun n hn => admissibleDomain_localModel_root C a hs hn, admissibleDomain_localModel_root C a hs H.tree_isAdmissible, hu, ?_, ?_⟩
  · refine (finite_range fun v => 𝒜.chart a (T.basePoint v)).subset ?_
    rintro _ ⟨v, -, rfl⟩
    exact ⟨v, rfl⟩
  · intro x y x₀ y₀ h1 h2 h3
    have he := (𝒟.metric T.configuration.time).frame_isSmoothOn a
    exact ((Fact.out : SegmentParallelTransportProperties) r s).2.2.2.1 ι l _ _ _ _ _ _ x y x₀ y₀
      ⟨hA.isOpen, he.contDiffOn.mono sdiff_subset, fun x hx => he.isInvertible x hx.1⟩
      (tendstoSmoothLocally_mono (tendstoSmoothLocally_metric_frame H a) hA.isOpen sdiff_subset) hA hu h1 h2 h3
  · intro x x₀ h
    exact ((C.contDiff_innerCutoff_outerCutoff a).2.continuous.tendsto _).comp h

variable {a} {v : Fin T.numVertices} (hv : T.basePoint v ∈ (𝒜.chart a).source)
include hv
theorem chartIndex_changeCharts : (T.changeCharts (ch a)).chartIndex v = a := (H.chartChoice_spec a).2 v hv
theorem spinFrame_changeCharts : (T.changeCharts (ch a)).spinFrame v =
    ((T.spinFrame v).1 * (T.chartTransition a v).1, (T.spinFrame v).2 * (T.chartTransition a v).2.1) := by
  simp only [BubbleTree.changeCharts, BubbleTree.chartTransition, (H.chartChoice_spec a).2 v hv]
theorem norm_spinFrame_changeCharts : ‖((T.changeCharts (ch a)).spinFrame v).1‖ = 1 ∧ ‖((T.changeCharts (ch a)).spinFrame v).2‖ = 1 := by
  have h1 := (H.tree_isAdmissible.basePoint_mem_chart_source v).1
  have hu : T.chartTransition a v ∈ unitary (SpinGaugeMonoid r s) := T.bundle.1.liftedTransition_mem_unitary _ _ _ ⟨(𝒜.chart _).map_source h1, by
    simpa only [mem_preimage, (𝒜.chart _).left_inv h1] using hv⟩
  rw [spinFrame_changeCharts H hv, norm_mul, norm_mul, (H.tree_isAdmissible.norm_spinFrame_eq_one_and_unitary v).1, (H.tree_isAdmissible.norm_spinFrame_eq_one_and_unitary v).2.1,
    quaternion_norm_eq_one_of_star_mul_self (congrArg Prod.fst hu.1), quaternion_norm_eq_one_of_star_mul_self (congrArg (fun w => w.2.1) hu.1)]
  simp
theorem tendsto_rescalingCenter : Tendsto (zv a v) l (𝓝 (𝒜.chart a (T.basePoint v))) := by
  have := ((H.tendsto_changeCharts a).scale_pos_and_tendsto v).2.2
  rwa [chartIndex_changeCharts H hv] at this
theorem norm_leftRightMulCLM_star_spinFrame [Fact LeftRightMulIsDoubleCover] (w : RealFourSpace) :
    ‖leftRightMulCLM (star ((T.changeCharts (ch a)).spinFrame v).1) (star ((T.changeCharts (ch a)).spinFrame v).2) w‖ = ‖w‖ :=
  ((Fact.out : LeftRightMulIsDoubleCover).2.2.1 _ _ (by rw [norm_star, (norm_spinFrame_changeCharts H hv).1]) (by rw [norm_star, (norm_spinFrame_changeCharts H hv).2])).1 w

theorem rescaledFrame_tendsto_flat_and_rescalingMap_mem_ball [Fact LeftRightMulIsDoubleCover] [Fact BlowUpFrameTendstoFlat] :
    TendstoSmoothLocally l univ (fun n => rescaledFrame ((𝒟.metric (z n).time).frame a) (zv a v n) (lam v n) ((T.changeCharts (ch a)).spinFrame v)) Frame.flat ∧
    ∀ ρ > 0, ∀ R : ℝ, ∀ᶠ n in (l : Filter ι), ((𝒟.metric (z n).time).frame a (zv a v n)).IsInvertible ∧
      ∀ y ∈ ball (0 : RealFourSpace) R, rescalingMap ((𝒟.metric (z n).time).frame a) (zv a v n) (lam v n) ((T.changeCharts (ch a)).spinFrame v) y ∈
        ball (𝒜.chart a (T.basePoint v)) ρ :=
  (Fact.out : BlowUpFrameTendstoFlat).1 ι l _ _ _ (zv a v) _ (lam v) (fun _ => _) ((𝒟.metric T.configuration.time).frame_isSmoothOn a)
    ((𝒜.chart a).map_source hv) (tendstoSmoothLocally_metric_frame H a) (tendsto_rescalingCenter H hv) ((H.tendsto_changeCharts a).scale_pos_and_tendsto v).2.1 fun _ => norm_leftRightMulCLM_star_spinFrame H hv

theorem tendsto_rescalingMap [Fact LeftRightMulIsDoubleCover] [Fact BlowUpFrameTendstoFlat] {x : ι → RealFourSpace} {x₀ : RealFourSpace} (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun n => rescalingMap ((𝒟.metric (z n).time).frame a) (zv a v n) (lam v n) ((T.changeCharts (ch a)).spinFrame v) (x n)) l
      (𝓝 (𝒜.chart a (T.basePoint v))) := by
  refine Metric.tendsto_nhds.2 fun ρ hρ => ?_
  filter_upwards [(rescaledFrame_tendsto_flat_and_rescalingMap_mem_ball H hv).2 ρ hρ (‖x₀‖ + 1),
    hx (isOpen_ball.mem_nhds (show x₀ ∈ ball (0 : RealFourSpace) (‖x₀‖ + 1) by simp))] with n h1 h2
  exact h1.2 _ h2

omit hv in
theorem compl_childAttachPoints_changeCharts : ((T.changeCharts (ch a)).childAttachPoints v)ᶜ = univ \ T.atoms a (some v) := by
  rw [← compl_eq_univ_sdiff]
  congr 1
  refine image_congr fun c hc => ?_
  have : T.parent c = some v := hc
  simp [BubbleTree.changeCharts, this]

theorem localModelConvergence_vertex [Fact FieldStrengthPullbackNaturality] [Fact SegmentParallelTransportProperties] [Fact LeftRightMulIsDoubleCover] [Fact BlowUpFrameTendstoFlat] (hs : 𝒜.HasConvexCharts)
    (hρ : C.innerCutoff a (𝒜.chart a (T.basePoint v)) ≠ 0) :
    LocalModelConvergence l (fun n => (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).localModel 𝒟.metric C a none) (T.localModel 𝒟.metric C a (some v)) (𝒜.chartTarget a) univ
      (T.atoms a (some v))
      (fun n => rescalingMap ((𝒟.metric (z n).time).frame a) (zv a v n) (lam v n) ((T.changeCharts (ch a)).spinFrame v)) (gv a v) := by
  have hA := (H.tendsto_changeCharts a).tendsto_rescaled_potential v
  have hu := (H.tendsto_changeCharts a).gauge_unitNear v
  rw [compl_childAttachPoints_changeCharts H] at hA hu
  rw [chartIndex_changeCharts H hv] at hA
  have PC := (Fact.out : SegmentParallelTransportProperties) r s
  refine ⟨(toFinite _).image _, H.eventually_trivialTree_isAdmissible.mono fun n hn => admissibleDomain_localModel_root C a hs hn,
    ⟨isOpen_univ, convex_univ, (H.tree_isAdmissible.bubble_isInstanton v).contDiff_potential.contDiffOn, continuous_const, subset_univ _,
      fun _ => by simp [BubbleTree.localModel]⟩, hu, ?_, ?_⟩
  · intro x y x₀ y₀ h1 h2 h3
    have := PC.2.2.2.1 ι l _ _ Frame.flat _ _ _ x y x₀ y₀
      ⟨hA.isOpen, contDiffOn_const, fun _ _ => ⟨ContinuousLinearEquiv.refl ℝ RealFourSpace, rfl⟩⟩
      (tendstoSmoothLocally_mono (rescaledFrame_tendsto_flat_and_rescalingMap_mem_ball H hv).1 hA.isOpen (subset_univ _)) hA hu h1 h2 h3
    rw [coordinatePotential_flat] at this
    refine this.congr' ?_
    obtain ⟨ρ, hρ, hU⟩ := Metric.isOpen_iff.1 (𝒜.chart a).open_target _ ((𝒜.chart a).map_source hv)
    filter_upwards [(rescaledFrame_tendsto_flat_and_rescalingMap_mem_ball H hv).2 ρ hρ (‖x₀‖ + ‖y₀‖ + 1),
      h2 (isOpen_ball.mem_nhds (show x₀ ∈ ball (0 : RealFourSpace) (‖x₀‖ + ‖y₀‖ + 1) by
        simp only [mem_ball_zero_iff]; linarith [norm_nonneg y₀])),
      h3 (isOpen_ball.mem_nhds (show y₀ ∈ ball (0 : RealFourSpace) (‖x₀‖ + ‖y₀‖ + 1) by
        simp only [mem_ball_zero_iff]; linarith [norm_nonneg x₀]))] with n e1 e2 e3
    rw [segmentParallelTransport_congr (A' := pullbackPotential (coordinatePotential ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a)) _ _) fun w hw =>
      PC.2.2.1 _ _ _ _ _ w (norm_spinFrame_changeCharts H hv).1 (norm_spinFrame_changeCharts H hv).2 e1.1
        (((𝒟.metric (z n).time).frame_isSmoothOn a).isInvertible _ (hU (e1.2 w ((convex_ball _ _).segment_subset e2 e3 hw))))]
    congr 2
    exact PC.2.1 _ (zv a v n) _ (x n) (y n)
  · intro x x₀ h
    have := ((C.contDiff_innerCutoff_outerCutoff a).2.continuous.tendsto _).comp (tendsto_rescalingMap H hv h)
    rw [(mem_chartTarget_and_outerCutoff_eq_one_of_ne_zero C hρ).2] at this
    exact this

end RescaledLocalModelConvergence
end MonopoleEquations
