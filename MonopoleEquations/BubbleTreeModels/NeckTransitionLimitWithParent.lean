import MonopoleEquations.BubbleTreeModels.NeckConullSetsAndChangeCharts
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckTransitionConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem ne_zero_of_mem_annulus {z : RealFourSpace} (h : z ∈ annulus 0 1 2) : z ≠ 0 := by
  rintro rfl; exact h.2 (mem_closedBall_self zero_le_one)

theorem eventually_pos_of_tendsto_div {ι : Type} {l : Filter ι} {f c : ι → ℝ} {L : ℝ} (hc : ∀ n, 0 < c n)
    (h : Tendsto (fun n => f n / c n) l (𝓝 L)) (hL : 0 < L) : ∀ᶠ n in l, 0 < f n :=
  (h.eventually (lt_mem_nhds hL)).mono fun n hn => (div_pos_iff_of_pos_right (hc n)).1 hn

theorem tendsto_inv_norm_smul_leftRightMulCLM [Fact LeftRightMulIsDoubleCover] {ι : Type} {l : Filter ι} {p : ℍ × ℍ} {h : ι → ℍ} {h₀ : ℍ}
    (hh : Tendsto h l (𝓝 h₀)) {zs : ι → RealFourSpace} {z₀ : RealFourSpace} (hz : Tendsto zs l (𝓝 z₀)) (hz0 : z₀ ≠ 0) :
    Tendsto (fun n => ‖zs n‖⁻¹ • leftRightMulCLM p.1 p.2 (leftRightMulCLM (h n) 1 (zs n))) l
      (𝓝 (‖z₀‖⁻¹ • leftRightMulCLM p.1 p.2 (leftRightMulCLM h₀ 1 z₀))) :=
  (hz.norm.inv₀ (norm_ne_zero_iff.2 hz0)).smul (((leftRightMulCLM p.1 p.2).continuous.tendsto _).comp
    (tendsto_apply_of_tendsto ((continuous_leftRightMulCLM_one.tendsto _).comp hh) hz))

theorem norm_inv_norm_smul_leftRightMulCLM_eq_one [Fact LeftRightMulIsDoubleCover] {p : ℍ × ℍ} (hp1 : ‖p.1‖ = 1) (hp2 : ‖p.2‖ = 1) {h : ℍ} (hh : ‖h‖ = 1)
    {z : RealFourSpace} (hz : z ≠ 0) : ‖‖z‖⁻¹ • leftRightMulCLM p.1 p.2 (leftRightMulCLM h 1 z)‖ = 1 := by
  rw [norm_smul, norm_leftRightMulCLM_apply hp1 hp2, norm_leftRightMulCLM_apply hh norm_one, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]

section
variable [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V}
  {ε₀ : ℝ} {k : ℕ} {C : ChartCutoffs 𝒜} {ι : Type} {l : Ultrafilter ι} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords}
  {χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {T : BubbleTree B p.numWords k} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
  {m : X → GaugeFactor r s → ℕ} {lam : Fin T.numVertices → ι → ℝ} {ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts}
  {zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace} {gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s}
  {σ : BubbleTreeShape 𝒜} {as : Fin σ.numNodes → Option (Fin T.numVertices)} {θ : ι → σ.ParameterSpace r s} {θ₀ : σ.ParameterSpace r s}
variable [FiniteDimensional ℝ V] [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] [Fact LeftRightMulIsDoubleCover] [Fact TwoChartConnectionProperties]

theorem exists_isOpenConull_tendsto_neckGaugeTransition_of_parent_eq_some (hP : P.IsQuaternionicUnitary) (hAll : TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv)
    (hst : 𝒜.HasConvexCharts) (hσ : σ.IsAdmissible) (hΘ : TendstoShapeParameters (l : Filter ι) 𝒟 z T g lam ch zv gv σ as θ θ₀)
    (hGd : T.IsGenericParameter σ as θ₀) (hw : T.weightDensity 𝒟.metric C σ as θ₀ ε₀ ≠ 0) (i : Fin σ.numNodes) {c u : Fin T.numVertices}
    (h1 : as i = some c) (h2 : T.parentVertex σ as i = some u) (h3 : T.parent c = some u) :
    ∃ G, IsOpenConull G ∧ ContinuousOn (fun u => T.neckGaugeTransition 𝒟.metric C σ as θ₀ i u) (annulus 0 1 2 ∩ G) ∧
    ∀ (zs : ι → RealFourSpace) (z₀ : RealFourSpace), z₀ ∈ annulus 0 1 2 → z₀ ∈ G → (∀ n, zs n ∈ annulus 0 1 2) →
      Tendsto zs (l : Filter ι) (𝓝 z₀) →
      Tendsto (fun n => (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).neckGaugeTransition 𝒟.metric C σ (fun _ => none) (θ n) i (zs n))
        (l : Filter ι) (𝓝 (T.neckGaugeTransition 𝒟.metric C σ as θ₀ i z₀)) := by
  have hcu : c ≠ u := fun h => by
    have := (hAll.tree_isAdmissible.parent_lt_and_basePoint_eq c u h3).1; rw [h] at this; exact lt_irrefl _ this
  have hc0 : T.neckCrossingVertex σ as i = some c := by
    unfold BubbleTree.neckCrossingVertex; rw [h1, h2, if_neg (by simpa using hcu)]
  obtain ⟨hv, hla0, Y, hY, hN, hg⟩ := tendsto_rescaled_parameters_of_vertex_eq_some hΘ h1
  obtain ⟨hvu, hpl0, Y', hY', hY't, hplr, hpg⟩ := tendsto_parent_of_parentVertex_eq_some hσ hΘ h2
  have hcc : ch (σ.chartIndex i) c = σ.chartIndex i := (hAll.chartChoice_spec _).2 c hv
  have hr := localModel_innerCutoff_ne_zero_of_weightDensity_ne_zero hw i; rw [h1] at hr
  obtain ⟨hxU, hrt⟩ := mem_chartTarget_and_eventually_outerCutoff_eq_one (basePoint_mem_source_of_localModel_innerCutoff_ne_zero hr).2
  obtain ⟨hn1, hn2⟩ := norm_spinFrame_changeCharts_eq_one hAll hv
  obtain ⟨hu1, hu2⟩ := norm_spinFrame_changeCharts_eq_one hAll hvu
  have hh0 := norm_gaugeGroup_fst_eq_one (θ₀.2 i).2.2.1
  have hTc := hAll.tendsto_changeCharts (σ.chartIndex i)
  have efr : (T.localModel 𝒟.metric C (σ.chartIndex i) (some c)).frame 0 =
      leftRightMulCLM ((T.changeCharts (ch (σ.chartIndex i))).spinFrame c).1 ((T.changeCharts (ch (σ.chartIndex i))).spinFrame c).2 := by
    rw [changeCharts_spinFrame T hcc]; rfl
  have e0 : ∀ x, T.neckGaugeTransition 𝒟.metric C σ as θ₀ i x = star (θ₀.2 i).2.2.2.1 *
      ((T.changeCharts (ch (σ.chartIndex i))).bubble c).transportFromInfinity (θ₀.2 i).1 (‖x‖⁻¹ • leftRightMulCLM ((T.changeCharts (ch (σ.chartIndex i))).spinFrame c).1
        ((T.changeCharts (ch (σ.chartIndex i))).spinFrame c).2 (leftRightMulCLM ((θ₀.2 i).2.2.1.1.1 0) 1 x)) *
      star ((T.changeCharts (ch (σ.chartIndex i))).gaugeIdentification c) *
      (segmentParallelTransport ((T.changeCharts (ch (σ.chartIndex i))).bubble u).potential (BubbleTree.parentBasePoint σ θ₀ i) ((T.changeCharts (ch (σ.chartIndex i))).attachingPoint c) *
        (BubbleTree.parentFrame σ θ₀ i).1) := by
    intro x
    rw [neckGaugeTransition_of_crossing_eq_some T 𝒟.metric C σ as θ₀ i hc0, h1, h2, efr, changeCharts_gaugeIdentification T hcc, changeCharts_attachingPoint T hcc]; rfl
  have hM := (isInvertible_leftRightMulCLM hn1 hn2).comp (isInvertible_leftRightMulCLM hh0 norm_one)
  refine ⟨_, isOpenConull_inter (isOpenConull_iInter fun c' => isOpenConull_setOf_apply_notMem_span hM (T.attachingPoint c' - (θ₀.2 i).1))
    (isOpenConull_setOf_apply_notMem_span (isInvertible_leftRightMulCLM hh0 norm_one) (leftRightMulCLM (star ((T.changeCharts (ch (σ.chartIndex i))).spinFrame u).1)
      (star ((T.changeCharts (ch (σ.chartIndex i))).spinFrame u).2) (BubbleTree.parentBasePoint σ θ₀ i - (T.changeCharts (ch (σ.chartIndex i))).attachingPoint c))), ?_, ?_⟩
  · rw [funext e0]
    refine ((continuousOn_const.mul ?_).mul continuousOn_const).mul continuousOn_const |>.mono
      fun x hx => ne_zero_of_mem_annulus hx.1
    have := continuousOn_transportFromInfinity hP (hAll.tree_isAdmissible.bubble_isInstanton c) (M := leftRightMulCLM ((T.changeCharts (ch (σ.chartIndex i))).spinFrame c).1
      ((T.changeCharts (ch (σ.chartIndex i))).spinFrame c).2 ∘L leftRightMulCLM ((θ₀.2 i).2.2.1.1.1 0) 1)
      (fun w => by rw [ContinuousLinearMap.comp_apply, norm_leftRightMulCLM_apply hn1 hn2, norm_leftRightMulCLM_apply hh0 norm_one]) (θ₀.2 i).1
    exact this
  intro zs z₀ hz₀ hzG hzs hzt
  have hz0 := ne_zero_of_mem_annulus hz₀
  have hzn : ∀ n, zs n ≠ 0 := fun n => ne_zero_of_mem_annulus (hzs n)
  obtain ⟨hG1, hG2⟩ := hzG
  simp only [mem_iInter, mem_ofPred_eq] at hG1 hG2
  have hYt : Tendsto Y (l : Filter ι) (𝓝 (θ₀.2 i).1) := hN.fst_nhds
  have hlr : Tendsto (fun n => ((θ n).2 i).2.1 / lam c n) (l : Filter ι) (𝓝 (θ₀.2 i).2.1) :=
    hN.snd_nhds.fst_nhds
  have hhS := tendsto_val_fst_apply_zero hN.snd_nhds.snd_nhds
  have hpc := hTc.scale_pos_and_tendsto c
  have hpu := hTc.scale_pos_and_tendsto u
  obtain ⟨hμ1, hμ2⟩ := tendsto_sqrt_mul_norm_div_atTop_and_zero (fun n => hpc.1 n) (fun n => hpu.1 n) (hTc.child_scale_and_centre c u h3).1 hplr hpl0 hlr hla0
    hzt hz0
  have hθs := tendsto_inv_norm_smul_leftRightMulCLM (p := (T.changeCharts (ch (σ.chartIndex i))).spinFrame c) hhS hzt hz0
  have hY0k : (θ₀.2 i).1 ∉ (T.changeCharts (ch (σ.chartIndex i))).childAttachPoints c := by
    rw [childAttachPoints_changeCharts_eq_atoms T _ (σ.chartIndex i)]; have := hGd.2.1 i; rw [h1] at this; exact this
  have hpyk : BubbleTree.parentBasePoint σ θ₀ i ∉ (T.changeCharts (ch (σ.chartIndex i))).childAttachPoints u := by
    rw [childAttachPoints_changeCharts_eq_atoms T _ (σ.chartIndex i)]; exact parentBasePoint_notMem_atoms_some hσ hGd h2
  have hray : ∀ σ' : ℝ, 0 ≤ σ' → (θ₀.2 i).1 + σ' • (‖z₀‖⁻¹ • leftRightMulCLM ((T.changeCharts (ch (σ.chartIndex i))).spinFrame c).1
      ((T.changeCharts (ch (σ.chartIndex i))).spinFrame c).2 (leftRightMulCLM ((θ₀.2 i).2.2.1.1.1 0) 1 z₀)) ∉
      (T.changeCharts (ch (σ.chartIndex i))).childAttachPoints c :=
    add_smul_notMem_of_notMem_span T.attachingPoint (by rw [childAttachPoints_changeCharts_eq_atoms T _ (σ.chartIndex i)]; exact image_subset_range _ _) hY0k hz0
      (M := leftRightMulCLM ((T.changeCharts (ch (σ.chartIndex i))).spinFrame c).1 ((T.changeCharts (ch (σ.chartIndex i))).spinFrame c).2 ∘L
        leftRightMulCLM ((θ₀.2 i).2.2.1.1.1 0) 1) hG1
  have hattc : (T.changeCharts (ch (σ.chartIndex i))).attachingPoint c = T.attachingPoint c := by
    rw [changeCharts_attachingPoint T hcc]; simp [BubbleTree.attachingPointInChart, h3]
  have hne : BubbleTree.parentBasePoint σ θ₀ i ≠ (T.changeCharts (ch (σ.chartIndex i))).attachingPoint c := by
    rw [hattc]; intro heq; apply parentBasePoint_notMem_atoms_some hσ hGd h2; rw [heq]; exact ⟨c, h3, rfl⟩
  have hseg : ∀ w ∈ segment ℝ (BubbleTree.parentBasePoint σ θ₀ i) ((T.changeCharts (ch (σ.chartIndex i))).attachingPoint c),
      w ∈ (T.changeCharts (ch (σ.chartIndex i))).childAttachPoints u → w = (T.changeCharts (ch (σ.chartIndex i))).attachingPoint c := by
    rw [changeCharts_attachingPoint T hcc, childAttachPoints_changeCharts_eq_atoms T _ (σ.chartIndex i)]
    have := hGd.2.2 i c hc0; rw [h2] at this; exact this
  have hnd : ∀ σ' : ℝ, 0 ≤ σ' → leftRightMulCLM (star ((T.changeCharts (ch (σ.chartIndex i))).spinFrame c).1)
      (star ((T.changeCharts (ch (σ.chartIndex i))).spinFrame c).2) (‖z₀‖⁻¹ • leftRightMulCLM ((T.changeCharts (ch (σ.chartIndex i))).spinFrame c).1
        ((T.changeCharts (ch (σ.chartIndex i))).spinFrame c).2 (leftRightMulCLM ((θ₀.2 i).2.2.1.1.1 0) 1 z₀)) +
      σ' • leftRightMulCLM (star ((T.changeCharts (ch (σ.chartIndex i))).spinFrame u).1) (star ((T.changeCharts (ch (σ.chartIndex i))).spinFrame u).2)
        (BubbleTree.parentBasePoint σ θ₀ i - (T.changeCharts (ch (σ.chartIndex i))).attachingPoint c) ≠ 0 := by
    rw [map_smul, leftRightMulCLM_star_apply_leftRightMulCLM hn1 hn2]; exact inv_norm_smul_add_smul_ne_zero hz0 hG2
  have hlink := hTc.tendsto_neck_transport c u h3 Y Y' _ _ _ _ _ (norm_inv_norm_smul_leftRightMulCLM_eq_one hn1 hn2 hh0 hz0) hYt hY't hθs hμ1 hμ2 hray hne
    hseg hnd
  simp only [show (T.changeCharts (ch (σ.chartIndex i))).chartIndex c = σ.chartIndex i from hcc] at hlink
  have hUo := (𝒜.chart (σ.chartIndex i)).open_target
  have hYy : Tendsto (fun n => ((θ n).2 i).1) (l : Filter ι) (𝓝 (𝒜.chart (σ.chartIndex i) (T.basePoint c))) :=
    (tendsto_rescalingMap (tendstoSmoothLocally_frame hAll _) hxU (tendsto_bubbleCenter hAll hv) hpc.2.1 _ hYt).congr' (hY.mono fun n h => h.symm)
  have hlpos := eventually_pos_of_tendsto_div (fun n => hpc.1 n) hlr hla0
  have hppos := eventually_pos_of_tendsto_div (fun n => hpu.1 n) hplr hpl0
  have hμ0 : Tendsto (fun n => √(BubbleTree.parentScale σ (θ n) i * ((θ n).2 i).2.1) * ‖zs n‖) (l : Filter ι) (𝓝 0) := by
    have := hμ2.mul hpu.2.1; rw [zero_mul] at this
    exact this.congr fun n => div_mul_cancel₀ _ (hpu.1 n).ne'
  set uS : ι → RealFourSpace := fun n => ((θ n).2 i).1 + (((θ n).2 i).2.1 • ((𝒟.metric (z n).time).frame (σ.chartIndex i) ((θ n).2 i).1 ∘L
    leftRightMulCLM (((θ n).2 i).2.2.1.1.1 0) 1)) (√(BubbleTree.parentScale σ (θ n) i / ((θ n).2 i).2.1) • zs n) with huS
  have hueq : ∀ᶠ n in (l : Filter ι), uS n = rescalingMap ((𝒟.metric (z n).time).frame (σ.chartIndex i)) ((θ n).2 i).1
      (√(BubbleTree.parentScale σ (θ n) i * ((θ n).2 i).2.1) * ‖zs n‖) ((T.changeCharts (ch (σ.chartIndex i))).spinFrame c)
      (‖zs n‖⁻¹ • leftRightMulCLM ((T.changeCharts (ch (σ.chartIndex i))).spinFrame c).1 ((T.changeCharts (ch (σ.chartIndex i))).spinFrame c).2
        (leftRightMulCLM (((θ n).2 i).2.2.1.1.1 0) 1 (zs n))) := by
    filter_upwards [hlpos, hppos] with n h1' h2'
    exact add_apply_sqrt_smul_eq_rescalingMap _ _ h1' h2'.le _ (hzn n) hn1 hn2
  have hux : Tendsto uS (l : Filter ι) (𝓝 (𝒜.chart (σ.chartIndex i) (T.basePoint c))) :=
    (tendsto_rescalingMap (tendstoSmoothLocally_frame hAll _) hxU hYy hμ0 _ hθs).congr' (hueq.mono fun n h => h.symm)
  have hX : Tendsto (fun n => gv (σ.chartIndex i) c n (Y n) * segmentParallelTransport (coordinatePotential ((𝒟.metric (z n).time).frame (σ.chartIndex i))
      ((z n).configuration.potential (σ.chartIndex i))) (uS n) ((θ n).2 i).1 * segmentParallelTransport (coordinatePotential ((𝒟.metric (z n).time).frame (σ.chartIndex i))
      ((z n).configuration.potential (σ.chartIndex i))) (BubbleTree.parentBasePoint σ (θ n) i) (uS n) * star (gv (σ.chartIndex i) u n (Y' n))) (l : Filter ι)
      (𝓝 (((T.changeCharts (ch (σ.chartIndex i))).bubble c).transportFromInfinity (θ₀.2 i).1 (‖z₀‖⁻¹ • leftRightMulCLM ((T.changeCharts (ch (σ.chartIndex i))).spinFrame c).1
        ((T.changeCharts (ch (σ.chartIndex i))).spinFrame c).2 (leftRightMulCLM ((θ₀.2 i).2.2.1.1.1 0) 1 z₀)) *
        star ((T.changeCharts (ch (σ.chartIndex i))).gaugeIdentification c) *
        segmentParallelTransport ((T.changeCharts (ch (σ.chartIndex i))).bubble u).potential (BubbleTree.parentBasePoint σ θ₀ i) ((T.changeCharts (ch (σ.chartIndex i))).attachingPoint c))) := by
    refine hlink.congr' ?_
    filter_upwards [hY, hY', hueq] with n e1 e2 e3
    rw [← e1, ← e3, ← e2]
  have hrt1 : Tendsto (fun n => C.outerCutoff (σ.chartIndex i) (uS n)) (l : Filter ι) (𝓝 1) :=
    tendsto_const_nhds.congr' ((hux.eventually hrt).mono fun n h => h.symm)
  have hC := tendsto_smul_star_mul_mul_mul_of_tendsto_one hrt1 hg hpg hX ((eventually_mem_unitary (hTc.gauge_unitNear c) hY0k hYt).and (eventually_mem_unitary (hTc.gauge_unitNear u) hpyk hY't))
  refine Tendsto.congr (fun n => (neckGaugeTransition_of_crossing_eq_none _ _ _ _ _ _ _ (neckCrossingVertex_none _ _ i) _).symm) ?_
  rw [e0]
  simp only [linkAtScaledPoint_eq]
  unfold linkAtPoint
  rw [show ∀ a b c d e : GaugeAmbientAlgebra r s, a * b * c * (d * e) = a * (b * c * d) * e from
    fun _ _ _ _ _ => by simp only [mul_assoc]]
  refine hC.congr' ?_
  filter_upwards [eventually_contDiffOn_coordinatePotential hAll (σ.chartIndex i), hYy (hUo.mem_nhds hxU), hux (hUo.mem_nhds hxU)] with n hA hyU huU
  exact congrArg (C.outerCutoff (σ.chartIndex i) (uS n) • ·) (star_transport_mul_mul_transport_mul_eq hUo (hst _) hA huU hyU (BubbleTree.parentBasePoint σ (θ n) i)
    ((θ n).2 i).2.2.2.1 (BubbleTree.parentFrame σ (θ n) i).1).symm
end

end NeckTransitionConvergence
end MonopoleEquations
