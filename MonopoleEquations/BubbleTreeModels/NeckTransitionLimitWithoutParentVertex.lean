import MonopoleEquations.BubbleTreeModels.NeckTransitionParentLimit
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace NeckTransitionConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem isSmoothOn_mono {e : Frame} {U O : Set RealFourSpace} (h : e.IsSmoothOn U) (hO : IsOpen O) (hs : O ⊆ U) :
    e.IsSmoothOn O := ⟨hO, h.contDiffOn.mono hs, fun x hx => h.isInvertible x (hs hx)⟩

theorem isInvertible_smul_smul_comp_leftRightMulCLM [Fact LeftRightMulIsDoubleCover] {e : RealFourSpace →L[ℝ] RealFourSpace} (he : e.IsInvertible) {h : ℍ} (hh : ‖h‖ = 1) {lm sc : ℝ}
    (hl : lm ≠ 0) (hs : sc ≠ 0) : (sc • (lm • (e ∘L leftRightMulCLM h 1))).IsInvertible :=
  isInvertible_smul (isInvertible_smul (he.comp (isInvertible_leftRightMulCLM hh norm_one)) hl) hs

theorem add_apply_smul_eq_add_smul_apply (L : RealFourSpace →L[ℝ] RealFourSpace) (y : RealFourSpace) (sc : ℝ) (z : RealFourSpace) : y + L (sc • z) = y + (sc • L) z := by
  simp

theorem tendsto_star_transport_mul_transport [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] {ι : Type} {l : Filter ι} {U O : Set RealFourSpace} (hU : IsOpen U)
    (hUc : Convex ℝ U) {e : ι → Frame} {e' : Frame} {A : ι → GaugePotential r s} {A' : GaugePotential r s} {G : ι → RealFourSpace → GaugeAmbientAlgebra r s}
    (he' : e'.IsSmoothOn O) (hsc : TendstoSmoothLocally l O e e') (hA : TendstoSmoothLocally l O (fun n => gaugeTransform (e n) (G n) (A n)) A')
    (hG : EventuallyUnitaryLocally l G O) (hBs : ∀ᶠ n in l, ContDiffOn ℝ ∞ (coordinatePotential (e n) (A n)) U)
    (hB0 : ContDiffOn ℝ ∞ (coordinatePotential e' A') U) {y py u : ι → RealFourSpace} {y₀ py₀ u₀ : RealFourSpace} (hy : Tendsto y l (𝓝 y₀))
    (hpy : Tendsto py l (𝓝 py₀)) (hu : Tendsto u l (𝓝 u₀)) (hy₀ : y₀ ∈ U) (hu₀ : u₀ ∈ U)
    (hs1 : segment ℝ u₀ y₀ ⊆ O) (hs2 : segment ℝ py₀ u₀ ⊆ O) {g pg : ι → GaugeAmbientAlgebra r s} {g₀ pg₀ : GaugeAmbientAlgebra r s}
    (hg : Tendsto (fun n => G n (y n) * g n) l (𝓝 g₀)) (hpg : Tendsto (fun n => G n (py n) * pg n) l (𝓝 pg₀)) :
    Tendsto (fun n => star (segmentParallelTransport (coordinatePotential (e n) (A n)) (y n) (u n) * g n) * (segmentParallelTransport (coordinatePotential (e n) (A n)) (py n) (u n) * pg n))
      l (𝓝 (star (segmentParallelTransport (coordinatePotential e' A') y₀ u₀ * g₀) * (segmentParallelTransport (coordinatePotential e' A') py₀ u₀ * pg₀))) := by
  have P4 := ((Fact.out : SegmentParallelTransportProperties) r s).2.2.2.1 ι l O e e' A A' G
  have T1 := P4 u y u₀ y₀ he' hsc hA hG hs1 hu hy
  have T2 := P4 py u py₀ u₀ he' hsc hA hG hs2 hpy hu
  have hyO : y₀ ∈ O := hs1 (right_mem_segment _ _ _)
  have huO : u₀ ∈ O := hs1 (left_mem_segment _ _ _)
  have hpO : py₀ ∈ O := hs2 (left_mem_segment _ _ _)
  have hC := tendsto_smul_star_mul_mul_mul_of_unitary_conj (rt := fun _ => (1 : ℝ)) tendsto_const_nhds hg hpg T1 T2
    (((eventually_mem_unitary hG hyO hy).and (eventually_mem_unitary hG huO hu)).and (eventually_mem_unitary hG hpO hpy) |>.mono
      fun n hn => ⟨hn.1.1, hn.1.2, hn.2⟩)
  simp only [one_smul] at hC
  rw [star_transport_mul_mul_transport_mul_eq hU hUc hB0 hu₀ hy₀]
  refine hC.congr' ?_
  filter_upwards [hBs, hy (hU.mem_nhds hy₀), hu (hU.mem_nhds hu₀)] with n hn h1 h2
  rw [star_transport_mul_mul_transport_mul_eq hU hUc hn h2 h1]

section
variable [MeasurableSpace X] {B : LiftedPrincipalBundle P 𝒜} {hB : GaugeEquivalentOffFinite B B} {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V}
  {ε₀ : ℝ} {k : ℕ} {C : ChartCutoffs 𝒜} {ι : Type} {l : Ultrafilter ι} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords}
  {χ : ι → Fin k → ThickenedTargetSpace 𝒜 V p.numWords} {T : BubbleTree B p.numWords k} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
  {m : X → GaugeFactor r s → ℕ} {lam : Fin T.numVertices → ι → ℝ} {ch : Fin 𝒜.numCharts → Fin T.numVertices → Fin 𝒜.numCharts}
  {zv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace} {gv : Fin 𝒜.numCharts → Fin T.numVertices → ι → RealFourSpace → GaugeAmbientAlgebra r s}
  {σ : BubbleTreeShape 𝒜} {as : Fin σ.numNodes → Option (Fin T.numVertices)} {θ : ι → σ.ParameterSpace r s} {θ₀ : σ.ParameterSpace r s}

theorem parentBasePoint_notMem_atoms_none (hσ : σ.IsAdmissible) (hGd : T.IsGenericParameter σ as θ₀) {i : Fin σ.numNodes} (h : T.parentVertex σ as i = none) :
    BubbleTree.parentBasePoint σ θ₀ i ∉ T.atoms (σ.chartIndex i) none := by
  rcases hj : σ.parent i with _ | j
  · simp only [BubbleTree.parentBasePoint, hj, Option.map_none, Option.getD_none]; exact hGd.1 _
  · simp only [BubbleTree.parentBasePoint, hj, Option.map_some, Option.getD_some]
    have hn : as j = none := by simpa [BubbleTree.parentVertex, hj] using h
    have := hGd.2.1 j; rw [hn, ← (hσ.2 i j hj).2] at this; exact this

variable [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] [Fact LeftRightMulIsDoubleCover]

theorem exists_isOpenConull_tendsto_neckGaugeTransition_of_none (hAll : TendstoBubbleTreeInAllCharts (P := P) (l : Filter ι) hB 𝒟 p ε₀ z χ T S g m lam ch zv gv) (hst : 𝒜.HasConvexCharts)
    (hσ : σ.IsAdmissible) (hΘ : TendstoShapeParameters (l : Filter ι) 𝒟 z T g lam ch zv gv σ as θ θ₀) (hGd : T.IsGenericParameter σ as θ₀)
    (hw : T.weightDensity 𝒟.metric C σ as θ₀ ε₀ ≠ 0) (i : Fin σ.numNodes) (h1 : as i = none) (h2 : T.parentVertex σ as i = none) :
    ∃ G, IsOpenConull G ∧ ContinuousOn (fun u => T.neckGaugeTransition 𝒟.metric C σ as θ₀ i u) (annulus 0 1 2 ∩ G) ∧
    ∀ (zs : ι → RealFourSpace) (z₀ : RealFourSpace), z₀ ∈ annulus 0 1 2 → z₀ ∈ G → (∀ n, zs n ∈ annulus 0 1 2) →
      Tendsto zs (l : Filter ι) (𝓝 z₀) →
      Tendsto (fun n => (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z n) (χ n)).neckGaugeTransition 𝒟.metric C σ (fun _ => none) (θ n) i (zs n))
        (l : Filter ι) (𝓝 (T.neckGaugeTransition 𝒟.metric C σ as θ₀ i z₀)) := by
  have hc0 : T.neckCrossingVertex σ as i = none := by unfold BubbleTree.neckCrossingVertex; rw [h1, h2]; simp
  obtain ⟨hla0, hN, hg⟩ := tendsto_parameters_of_vertex_eq_none hΘ h1
  have hy0ρ : C.innerCutoff (σ.chartIndex i) (θ₀.2 i).1 ≠ 0 := by have := localModel_innerCutoff_ne_zero_of_weightDensity_ne_zero hw i; rw [h1] at this; exact this
  have hy0U := (mem_chartTarget_and_eventually_outerCutoff_eq_one hy0ρ).1
  obtain ⟨hpy, hpyρ, hpl, hpl0, hpg⟩ := tendsto_parent_of_parentVertex_eq_none hAll hσ hΘ hw h2
  have hpyU := (mem_chartTarget_and_eventually_outerCutoff_eq_one hpyρ).1
  have hfr := tendstoSmoothLocally_frame hAll (σ.chartIndex i)
  have hUo := (𝒜.chart (σ.chartIndex i)).open_target
  have hA0 := contDiffOn_limit_coordinatePotential hAll (σ.chartIndex i)
  have hF := atoms_finite T (σ.chartIndex i) none
  have hy0F : (θ₀.2 i).1 ∉ T.atoms (σ.chartIndex i) none := by have := hGd.2.1 i; rw [h1] at this; exact this
  have hpyF := parentBasePoint_notMem_atoms_none hσ hGd h2
  have hinv := isInvertible_smul_smul_comp_leftRightMulCLM (((𝒟.metric T.configuration.time).frame_isSmoothOn (σ.chartIndex i)).isInvertible _ hy0U) (norm_gaugeGroup_fst_eq_one (θ₀.2 i).2.2.1)
    hla0.ne' (Real.sqrt_pos.2 (div_pos hpl0 hla0)).ne'
  have e0 : ∀ u, T.neckGaugeTransition 𝒟.metric C σ as θ₀ i u = linkAtScaledPoint (coordinatePotential ((𝒟.metric T.configuration.time).frame (σ.chartIndex i)) (T.configuration.configuration.potential (σ.chartIndex i)))
      ((𝒟.metric T.configuration.time).frame (σ.chartIndex i)) (C.outerCutoff (σ.chartIndex i)) (θ₀.2 i).1 (θ₀.2 i).2.1 ((θ₀.2 i).2.2.1.1.1 0)
      (θ₀.2 i).2.2.2.1 (BubbleTree.parentBasePoint σ θ₀ i) (BubbleTree.parentFrame σ θ₀ i).1 (√(BubbleTree.parentScale σ θ₀ i / (θ₀.2 i).2.1)) u := by
    intro u; rw [neckGaugeTransition_of_crossing_eq_none T 𝒟.metric C σ as θ₀ i hc0, h1]; rfl
  have H0 := continuous_linkAtPoint_and_norm_le hUo (hst _) hA0 (C.contDiff_innerCutoff_outerCutoff _).2.continuous (C.hasCompactSupport_outerCutoff _).2
    (fun x => ⟨(C.cutoffs_nonneg_le_one _ x).2.2.1, (C.cutoffs_nonneg_le_one _ x).2.2.2⟩) hy0U hpyU (θ₀.2 i).2.2.2.2 (BubbleTree.parentFrame σ θ₀ i).2
  refine ⟨_, isOpenConull_preimage_affine hinv (θ₀.2 i).1 (isOpenConull_inter (isOpenConull_setOf_disjoint_segment hF hy0F) (isOpenConull_setOf_disjoint_segment hF hpyF)), ?_, ?_⟩
  · rw [funext e0]
    exact (H0.1.comp (by fun_prop)).continuousOn
  intro zs z₀ _ hzG _ hzt
  have hyS : Tendsto (fun n => ((θ n).2 i).1) (l : Filter ι) (𝓝 (θ₀.2 i).1) := hN.fst_nhds
  have hlS : Tendsto (fun n => ((θ n).2 i).2.1) (l : Filter ι) (𝓝 (θ₀.2 i).2.1) := hN.snd_nhds.fst_nhds
  have hhS := tendsto_val_fst_apply_zero hN.snd_nhds.snd_nhds
  have heS := tendsto_apply_of_tendstoSmoothLocally hfr hy0U hyS
  have hL := hlS.smul (tendsto_comp_of_tendsto heS ((continuous_leftRightMulCLM_one.tendsto _).comp hhS))
  have hsS := (Real.continuous_sqrt.tendsto _).comp (hpl.div hlS hla0.ne')
  have huS := hyS.add (tendsto_apply_of_tendsto hL (hsS.smul hzt))
  refine Tendsto.congr (fun n => (neckGaugeTransition_of_crossing_eq_none _ _ _ _ _ _ _ (neckCrossingVertex_none _ _ i) _).symm) ?_
  rw [e0]
  simp only [linkAtScaledPoint_eq]
  unfold linkAtPoint
  by_cases hts : (θ₀.2 i).1 + ((θ₀.2 i).2.1 • ((𝒟.metric T.configuration.time).frame (σ.chartIndex i) (θ₀.2 i).1 ∘L
      leftRightMulCLM ((θ₀.2 i).2.2.1.1.1 0) 1)) (√(BubbleTree.parentScale σ θ₀ i / (θ₀.2 i).2.1) • z₀) ∈ tsupport (C.outerCutoff (σ.chartIndex i))
  · have hu0U := (C.hasCompactSupport_outerCutoff (σ.chartIndex i)).2 hts
    rw [add_apply_smul_eq_add_smul_apply] at hts hu0U
    simp only [add_apply_smul_eq_add_smul_apply]
    simp only [add_apply_smul_eq_add_smul_apply] at huS
    have hd := hzG
    simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq] at hd
    have hcv := (hAll.tendsto_changeCharts (σ.chartIndex i)).tendsto_base
    have hO := (hcv.tendsto_potential (σ.chartIndex i)).isOpen
    have hs1 := segment_subset_chartTargetOver_compl T (hAll.tendsto_changeCharts (σ.chartIndex i)).mem_iff_exists_vertex (hst _) hy0U hu0U hd.1
    have hs2 := segment_subset_chartTargetOver_compl T (hAll.tendsto_changeCharts (σ.chartIndex i)).mem_iff_exists_vertex (hst _) hpyU hu0U hd.2
    rw [segment_symm] at hs1
    refine ((C.contDiff_innerCutoff_outerCutoff _).2.continuous.tendsto _ |>.comp huS).smul (tendsto_star_transport_mul_transport (e := fun n =>
      (𝒟.metric (z n).time).frame (σ.chartIndex i)) (A := fun n => (z n).configuration.potential (σ.chartIndex i)) (G := fun n => g n (σ.chartIndex i))
      hUo (hst _) (isSmoothOn_mono ((𝒟.metric T.configuration.time).frame_isSmoothOn _) hO inter_subset_left)
      (tendstoSmoothLocally_mono hfr hO inter_subset_left) (hcv.tendsto_potential _) (hcv.eventuallyUnitary _) (eventually_contDiffOn_coordinatePotential hAll _) hA0 hyS hpy huS
      hy0U hu0U hs1 hs2 hg hpg)
  · have h0 : C.outerCutoff (σ.chartIndex i) ((θ₀.2 i).1 + ((θ₀.2 i).2.1 • ((𝒟.metric T.configuration.time).frame (σ.chartIndex i) (θ₀.2 i).1 ∘L
        leftRightMulCLM ((θ₀.2 i).2.2.1.1.1 0) 1)) (√(BubbleTree.parentScale σ θ₀ i / (θ₀.2 i).2.1) • z₀)) = 0 :=
      image_eq_zero_of_notMem_tsupport hts
    rw [h0, zero_smul]
    have hr := ((C.contDiff_innerCutoff_outerCutoff (σ.chartIndex i)).2.continuous.tendsto _).comp huS
    rw [h0] at hr
    refine squeeze_zero_norm' (a := fun n => |C.outerCutoff (σ.chartIndex i) (((θ n).2 i).1 + (((θ n).2 i).2.1 •
      ((𝒟.metric (z n).time).frame (σ.chartIndex i) ((θ n).2 i).1 ∘L leftRightMulCLM (((θ n).2 i).2.2.1.1.1 0) 1))
      (√(BubbleTree.parentScale σ (θ n) i / ((θ n).2 i).2.1) • zs n))|) ?_ (by have := hr.abs; rwa [abs_zero] at this)
    filter_upwards [hyS (hUo.mem_nhds hy0U), hpy (hUo.mem_nhds hpyU), eventually_contDiffOn_coordinatePotential hAll (σ.chartIndex i)] with n hn1 hn2 hn3
    exact (continuous_linkAtPoint_and_norm_le hUo (hst _) hn3 (C.contDiff_innerCutoff_outerCutoff _).2.continuous (C.hasCompactSupport_outerCutoff _).2
      (fun x => ⟨(C.cutoffs_nonneg_le_one _ x).2.2.1, (C.cutoffs_nonneg_le_one _ x).2.2.2⟩) hn1 hn2 ((θ n).2 i).2.2.2.2 (BubbleTree.parentFrame σ (θ n) i).2).2 _
end

end NeckTransitionConvergence
end MonopoleEquations
