import MonopoleEquations.BubbleTreeModels.NeckLinkLimitByRescaling
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckTransitionConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

section
variable [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V}
  {ε₀ : ℝ} {k : ℕ} {C : ChartCutoffs 𝒜} {ι : Type} {l : Ultrafilter ι} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords}
  {χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {T : BubbleTree B p.numWords k} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
  {m : X → GaugeFactor r s → ℕ} {lam : Fin T.numVertices → ι → ℝ} {ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts}
  {zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace} {gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s}
  {σ : BubbleTreeShape 𝒜} {as : Fin σ.numNodes → Option (Fin T.numVertices)} {θ : ι → σ.ParameterSpace r s} {θ₀ : σ.ParameterSpace r s}

theorem parentBasePoint_notMem_atoms_some (hσ : σ.IsAdmissible) (hGd : T.IsGenericParameter σ as θ₀) {i : Fin σ.numNodes} {u : Fin T.numVertices}
    (h : T.parentVertex σ as i = some u) : BubbleTree.parentBasePoint σ θ₀ i ∉ T.atoms (σ.chartIndex i) (some u) := by
  rcases hj : σ.parent i with _ | j
  · simp [BubbleTree.parentVertex, hj] at h
  · simp only [BubbleTree.parentBasePoint, hj, Option.map_some, Option.getD_some]
    have hn : as j = some u := by simpa [BubbleTree.parentVertex, hj] using h
    have := hGd.2.1 j; rw [hn, ← (hσ.2 i j hj).2] at this; exact this

theorem norm_spinFrame_changeCharts_eq_one (hAll : TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) {a : Fin 𝒜.numCharts}
    {v : Fin T.numVertices} (hv : T.basePoint v ∈ (𝒜.chart a).source) :
    ‖((T.changeCharts (ch a)).spinFrame v).1‖ = 1 ∧ ‖((T.changeCharts (ch a)).spinFrame v).2‖ = 1 := by
  have hcv : ch a v = a := (hAll.chartChoice_spec a).2 v hv
  have hsrc := (hAll.tree_isAdmissible.basePoint_mem_chart_source v).1
  have hov : 𝒜.chart (T.chartIndex v) (T.basePoint v) ∈ 𝒜.overlap (T.chartIndex v) (ch a v) := by
    rw [hcv]
    exact ⟨(𝒜.chart (T.chartIndex v)).map_source hsrc, by simp only [mem_preimage, (𝒜.chart (T.chartIndex v)).left_inv hsrc]; exact hv⟩
  have hk := norm_components_eq_one_of_mem_unitary (T.bundle.1.liftedTransition_mem_unitary _ _ _ hov)
  have hu := hAll.tree_isAdmissible.norm_spinFrame_eq_one_and_unitary v
  simp only [BubbleTree.changeCharts, norm_mul, hu.1, hu.2.1, hk.1, hk.2, mul_one]
  exact ⟨trivial, trivial⟩

variable [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] [Fact LeftRightMulIsDoubleCover] [Fact BlowUpFrameTendstoFlat]

theorem exists_isOpenConull_tendsto_neckGaugeTransition_of_some (hAll : TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (hst : 𝒜.HasConvexCharts)
    (hσ : σ.IsAdmissible) (hΘ : TendstoShapeParameters (l : Filter ι) 𝒟 z T g lam ch zv gv σ as θ θ₀) (hGd : T.IsGenericParameter σ as θ₀)
    (hw : T.weightDensity 𝒟.metric C σ as θ₀ ε₀ ≠ 0) (i : Fin σ.numNodes) {v : Fin T.numVertices} (h1 : as i = some v)
    (h2 : T.parentVertex σ as i = some v) :
    ∃ G, IsOpenConull G ∧ ContinuousOn (fun u => T.neckGaugeTransition 𝒟.metric C σ as θ₀ i u) (annulus 0 1 2 ∩ G) ∧
    ∀ (zs : ι → RealFourSpace) (z₀ : RealFourSpace), z₀ ∈ annulus 0 1 2 → z₀ ∈ G → (∀ n, zs n ∈ annulus 0 1 2) →
      Tendsto zs (l : Filter ι) (𝓝 z₀) →
      Tendsto (fun n => (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).neckGaugeTransition 𝒟.metric C σ (fun _ => none) (θ n) i (zs n))
        (l : Filter ι) (𝓝 (T.neckGaugeTransition 𝒟.metric C σ as θ₀ i z₀)) := by
  have hc0 : T.neckCrossingVertex σ as i = none := by unfold BubbleTree.neckCrossingVertex; rw [h1, h2]; simp
  obtain ⟨hv, hla0, Y, hY, hN, hg⟩ := tendsto_rescaled_parameters_of_vertex_eq_some hΘ h1
  obtain ⟨-, hpl0, Y', hY', hY't, hplr, hpg⟩ := tendsto_parent_of_parentVertex_eq_some hσ hΘ h2
  have hcv : ch (σ.chartIndex i) v = σ.chartIndex i := (hAll.chartChoice_spec _).2 v hv
  have hr := localModel_innerCutoff_ne_zero_of_weightDensity_ne_zero hw i; rw [h1] at hr
  obtain ⟨hxU, hrt⟩ := mem_chartTarget_and_eventually_outerCutoff_eq_one (basePoint_mem_source_of_localModel_innerCutoff_ne_zero hr).2
  obtain ⟨hn1, hn2⟩ := norm_spinFrame_changeCharts_eq_one hAll hv
  have hp1e : (T.changeCharts (ch (σ.chartIndex i))).spinFrame v =
      ((T.spinFrame v).1 * (T.chartTransition (σ.chartIndex i) v).1, (T.spinFrame v).2 * (T.chartTransition (σ.chartIndex i) v).2.1) := by
    simp only [BubbleTree.changeCharts, BubbleTree.chartTransition, hcv]
  have e0 : ∀ u, T.neckGaugeTransition 𝒟.metric C σ as θ₀ i u = linkAtPoint (T.bubble v).potential (fun _ => 1) (θ₀.2 i).1 (θ₀.2 i).2.2.2.1
      (BubbleTree.parentBasePoint σ θ₀ i) (BubbleTree.parentFrame σ θ₀ i).1 ((θ₀.2 i).1 + ((θ₀.2 i).2.1 •
        (leftRightMulCLM ((T.changeCharts (ch (σ.chartIndex i))).spinFrame v).1 ((T.changeCharts (ch (σ.chartIndex i))).spinFrame v).2 ∘L
          leftRightMulCLM ((θ₀.2 i).2.2.1.1.1 0) 1)) (√(BubbleTree.parentScale σ θ₀ i / (θ₀.2 i).2.1) • u)) := by
    intro u; rw [neckGaugeTransition_of_crossing_eq_none T 𝒟.metric C σ as θ₀ i hc0, h1, linkAtScaledPoint_eq, hp1e]; rfl
  have hA0 := (hAll.tree_isAdmissible.bubble_isInstanton v).contDiff_potential
  have hF := atoms_finite T (σ.chartIndex i) (some v)
  have hY0F : (θ₀.2 i).1 ∉ T.atoms (σ.chartIndex i) (some v) := by
    have := hGd.2.1 i; rw [h1] at this; exact this
  have hpyF := parentBasePoint_notMem_atoms_some hσ hGd h2
  have hinv := isInvertible_smul_smul_comp_leftRightMulCLM (isInvertible_leftRightMulCLM hn1 hn2) (norm_gaugeGroup_fst_eq_one (θ₀.2 i).2.2.1) hla0.ne'
    (Real.sqrt_pos.2 (div_pos hpl0 hla0)).ne'
  have H0 := continuous_linkAtPoint_and_norm_le isOpen_univ convex_univ hA0.contDiffOn continuous_const (subset_univ _)
    (fun _ => ⟨zero_le_one, le_rfl⟩) (mem_univ (θ₀.2 i).1) (mem_univ (BubbleTree.parentBasePoint σ θ₀ i))
    (θ₀.2 i).2.2.2.2 (BubbleTree.parentFrame σ θ₀ i).2
  refine ⟨_, isOpenConull_preimage_affine hinv (θ₀.2 i).1 (isOpenConull_inter (isOpenConull_setOf_disjoint_segment hF hY0F) (isOpenConull_setOf_disjoint_segment hF hpyF)), ?_, ?_⟩
  · rw [funext e0]
    exact (H0.1.comp (by fun_prop)).continuousOn
  intro zs z₀ _ hzG _ hzt
  refine Tendsto.congr (fun n => (neckGaugeTransition_of_crossing_eq_none _ _ _ _ _ _ _ (neckCrossingVertex_none _ _ i) _).symm) ?_
  rw [e0]
  simp only [linkAtScaledPoint_eq]
  have hd := hzG
  simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq] at hd
  rw [← add_apply_smul_eq_add_smul_apply] at hd
  have hA := (hAll.tendsto_changeCharts (σ.chartIndex i)).tendsto_rescaled_potential v
  rw [show (T.changeCharts (ch (σ.chartIndex i))).chartIndex v = σ.chartIndex i from hcv] at hA
  have hs1 : segment ℝ ((θ₀.2 i).1 + ((θ₀.2 i).2.1 • (leftRightMulCLM ((T.changeCharts (ch (σ.chartIndex i))).spinFrame v).1
      ((T.changeCharts (ch (σ.chartIndex i))).spinFrame v).2 ∘L leftRightMulCLM ((θ₀.2 i).2.2.1.1.1 0) 1))
      (√(BubbleTree.parentScale σ θ₀ i / (θ₀.2 i).2.1) • z₀)) (θ₀.2 i).1 ⊆ ((T.changeCharts (ch (σ.chartIndex i))).childAttachPoints v)ᶜ := by
    rw [segment_symm]; intro x hx hk; rw [childAttachPoints_changeCharts_eq_atoms] at hk; exact Set.disjoint_left.1 hd.1 hx hk
  have hs2 : segment ℝ (BubbleTree.parentBasePoint σ θ₀ i) ((θ₀.2 i).1 + ((θ₀.2 i).2.1 • (leftRightMulCLM ((T.changeCharts (ch (σ.chartIndex i))).spinFrame v).1
      ((T.changeCharts (ch (σ.chartIndex i))).spinFrame v).2 ∘L leftRightMulCLM ((θ₀.2 i).2.2.1.1.1 0) 1))
      (√(BubbleTree.parentScale σ θ₀ i / (θ₀.2 i).2.1) • z₀)) ⊆ ((T.changeCharts (ch (σ.chartIndex i))).childAttachPoints v)ᶜ := by
    intro x hx hk; rw [childAttachPoints_changeCharts_eq_atoms] at hk; exact Set.disjoint_left.1 hd.2 hx hk
  have hs : Tendsto (fun n => √(BubbleTree.parentScale σ (θ n) i / ((θ n).2 i).2.1)) (l : Filter ι)
      (𝓝 (√(BubbleTree.parentScale σ θ₀ i / (θ₀.2 i).2.1))) := by
    refine (Real.continuous_sqrt.tendsto _).comp ((hplr.div hN.snd_nhds.fst_nhds hla0.ne').congr fun n => ?_)
    exact div_div_div_cancel_right₀ (((hAll.tendsto_changeCharts (σ.chartIndex i)).scale_pos_and_tendsto v).1 n).ne' _ _
  exact tendsto_linkAtPoint_of_rescalingMap (hA0 := hA0) (g := fun n => ((θ n).2 i).2.2.2.1) (pg := fun n => (BubbleTree.parentFrame σ (θ n) i).1)
    (𝒜.chart (σ.chartIndex i)).open_target (hst _) ((𝒟.metric T.configuration.time).frame_isSmoothOn _) (fun n => (𝒟.metric (z n).time).frame_isSmoothOn _)
    (tendstoSmoothLocally_frame hAll _) (eventually_contDiffOn_coordinatePotential hAll _) hxU (tendsto_bubbleCenter hAll hv) ((hAll.tendsto_changeCharts (σ.chartIndex i)).scale_pos_and_tendsto v).1
    ((hAll.tendsto_changeCharts (σ.chartIndex i)).scale_pos_and_tendsto v).2.1 hn1 hn2 hA ((hAll.tendsto_changeCharts (σ.chartIndex i)).gauge_unitNear v) hrt hN.fst_nhds hY't hY hY'
    hN.snd_nhds.fst_nhds (tendsto_val_fst_apply_zero hN.snd_nhds.snd_nhds) hs hzt hs1 hs2 hg hpg
end

end NeckTransitionConvergence
end MonopoleEquations
