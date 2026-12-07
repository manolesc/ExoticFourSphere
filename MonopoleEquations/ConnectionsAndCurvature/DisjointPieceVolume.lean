import MonopoleEquations.ConnectionsAndCurvature.AdmissibleAtlas
import MonopoleEquations.ConnectionsAndCurvature.CurvatureIdentities
open scoped ContDiff Manifold Topology ENNReal
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace DisjointPieceVolume

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] [BorelSpace X]

theorem measurableSet_target_inter_preimage_symm (e : OpenPartialHomeomorph X RealFourSpace) {S : Set X} (hS : MeasurableSet S) :
    MeasurableSet (e.target ∩ e.symm ⁻¹' S) := by
  have hT : MeasurableSet e.target := e.open_target.measurableSet
  have hc : Continuous (fun x : e.target => e.symm x) :=
    e.continuousOn_symm.domRestrict
  have hm : MeasurableSet ((fun x : e.target => e.symm x) ⁻¹' S) := hc.measurable hS
  have := MeasurableSet.subtype_image hT hm
  convert this using 1
  ext x
  constructor
  · rintro ⟨hx, hxS⟩; exact ⟨⟨x, hx⟩, hxS, rfl⟩
  · rintro ⟨⟨y, hy⟩, hyS, rfl⟩; exact ⟨hy, hyS⟩

theorem measurableSet_disjointPiece (𝒜 : FiniteAtlas X) (a : Fin 𝒜.numCharts) : MeasurableSet (𝒜.disjointPiece a) := by
  unfold FiniteAtlas.disjointPiece
  refine (𝒜.chart a).open_source.measurableSet.diff ?_
  refine MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ => ?_
  exact (𝒜.chart b).open_source.measurableSet

theorem disjointPiece_subset_source (𝒜 : FiniteAtlas X) (a : Fin 𝒜.numCharts) : 𝒜.disjointPiece a ⊆ (𝒜.chart a).source :=
  Set.sdiff_subset

theorem pairwise_disjoint_disjointPiece (𝒜 : FiniteAtlas X) : Pairwise (Function.onFun Disjoint 𝒜.disjointPiece) := by
  intro b c hbc
  rw [Function.onFun, Set.disjoint_left]
  intro p hb hc
  rcases lt_or_gt_of_ne hbc with h | h
  · exact hc.2 (Set.mem_biUnion h (disjointPiece_subset_source 𝒜 b hb))
  · exact hb.2 (Set.mem_biUnion h (disjointPiece_subset_source 𝒜 c hc))

theorem exists_mem_disjointPiece (𝒜 : FiniteAtlas X) (p : X) : ∃ b, p ∈ 𝒜.disjointPiece b := by
  classical
  have hne : (Finset.univ.filter fun b => p ∈ (𝒜.chart b).source).Nonempty := by
    obtain ⟨a, ha⟩ := 𝒜.exists_mem_chart_source p
    exact ⟨a, by simp [ha]⟩
  set b := (Finset.univ.filter fun b => p ∈ (𝒜.chart b).source).min' hne with hb
  have hmem := Finset.min'_mem _ hne
  refine ⟨b, ?_, ?_⟩
  · simpa using hmem
  · intro h
    simp only [Set.mem_iUnion] at h
    obtain ⟨c, hc, hpc⟩ := h
    have hcm : c ∈ Finset.univ.filter (fun b => p ∈ (𝒜.chart b).source) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hpc⟩
    have := Finset.min'_le _ c hcm
    exact absurd (lt_of_lt_of_le (Set.mem_Iio.1 hc) this) (lt_irrefl _)

theorem transition_image_preimage_disjointPiece_eq (𝒜 : FiniteAtlas X) (a b : Fin 𝒜.numCharts) (S : Set X) :
    𝒜.transition b a '' (𝒜.chartTarget b ∩ (𝒜.chart b).symm ⁻¹' (𝒜.disjointPiece b ∩ S ∩ (𝒜.chart a).source)) =
      𝒜.chartTarget a ∩ (𝒜.chart a).symm ⁻¹' (𝒜.disjointPiece b ∩ S) := by
  ext y
  constructor
  · rintro ⟨x, ⟨_, ⟨hpb, hpS⟩, hpa⟩, rfl⟩
    simp only [FiniteAtlas.transition, Function.comp_apply]
    refine ⟨(𝒜.chart a).map_source hpa, ?_⟩
    rw [Set.mem_preimage, (𝒜.chart a).left_inv hpa]; exact ⟨hpb, hpS⟩
  · rintro ⟨hyU, hpb, hpS⟩
    have hpa : (𝒜.chart a).symm y ∈ (𝒜.chart a).source := (𝒜.chart a).map_target hyU
    have hps : (𝒜.chart a).symm y ∈ (𝒜.chart b).source := disjointPiece_subset_source 𝒜 b hpb
    refine ⟨𝒜.chart b ((𝒜.chart a).symm y), ⟨(𝒜.chart b).map_source hps, ?_⟩, ?_⟩
    · rw [Set.mem_preimage, (𝒜.chart b).left_inv hps]; exact ⟨⟨hpb, hpS⟩, hpa⟩
    · simp only [FiniteAtlas.transition, Function.comp_apply]
      rw [(𝒜.chart b).left_inv hps]; exact (𝒜.chart a).right_inv hyU

theorem lintegral_volumeDensity_transition_eq [Fact LocalIsometryNaturality] (𝒜 : FiniteAtlas X) (G : OrthonormalFrameMetric 𝒜) (a b : Fin 𝒜.numCharts) {S : Set X}
    (hS : MeasurableSet S) :
    ∫⁻ x in 𝒜.chartTarget b ∩ (𝒜.chart b).symm ⁻¹' (𝒜.disjointPiece b ∩ S ∩ (𝒜.chart a).source),
        ENNReal.ofReal ((G.frame b).volumeDensity x) =
      ∫⁻ y in 𝒜.chartTarget a ∩ (𝒜.chart a).symm ⁻¹' (𝒜.disjointPiece b ∩ S), ENNReal.ofReal ((G.frame a).volumeDensity y) := by
  set T := 𝒜.chartTarget b ∩ (𝒜.chart b).symm ⁻¹' (𝒜.disjointPiece b ∩ S ∩ (𝒜.chart a).source) with hTdef
  have hT : MeasurableSet T :=
    measurableSet_target_inter_preimage_symm _ (((measurableSet_disjointPiece 𝒜 b).inter hS).inter (𝒜.chart a).open_source.measurableSet)
  have hTov : T ⊆ 𝒜.overlap b a := fun x hx => ⟨hx.1, hx.2.2⟩
  have hov : IsOpen (𝒜.overlap b a) := (𝒜.chart b).isOpen_inter_preimage_symm (𝒜.chart a).open_source
  have hsm := (G.frame_isLocalIsometry b a).contDiffOn
  have hd : ∀ x ∈ T, HasFDerivWithinAt (𝒜.transition b a) (fderiv ℝ (𝒜.transition b a) x) T x := fun x hx =>
    ((hsm.differentiableOn (by simp)).differentiableAt
      (hov.mem_nhds (hTov hx))).hasFDerivAt.hasFDerivWithinAt
  have hinj : Set.InjOn (𝒜.transition b a) T := by
    intro x hx y hy hxy
    simp only [FiniteAtlas.transition, Function.comp_apply] at hxy
    have h1 := (𝒜.chart a).injOn hx.2.2 hy.2.2 hxy
    exact (𝒜.chart b).symm.injOn (show x ∈ (𝒜.chart b).symm.source from hx.1)
      (show y ∈ (𝒜.chart b).symm.source from hy.1) h1
  rw [← transition_image_preimage_disjointPiece_eq 𝒜 a b S, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hT hd hinj]
  refine setLIntegral_congr_fun hT ?_
  intro x hx
  simp only
  rw [(Fact.out : LocalIsometryNaturality).volumeDensity_eq (G.frame_isLocalIsometry b a) x (hTov hx), ENNReal.ofReal_mul (abs_nonneg _)]

theorem map_withDensity_apply_inter_source (𝒜 : FiniteAtlas X) (G : OrthonormalFrameMetric 𝒜) (a b : Fin 𝒜.numCharts) {S : Set X} (hS : MeasurableSet S) :
    (Measure.map (𝒜.chart b).symm ((volume.restrict (𝒜.chartTarget b ∩ (𝒜.chart b).symm ⁻¹' 𝒜.disjointPiece b)).withDensity
      fun x => ENNReal.ofReal ((G.frame b).volumeDensity x))) (S ∩ (𝒜.chart a).source) =
    ∫⁻ x in 𝒜.chartTarget b ∩ (𝒜.chart b).symm ⁻¹' (𝒜.disjointPiece b ∩ S ∩ (𝒜.chart a).source),
        ENNReal.ofReal ((G.frame b).volumeDensity x) := by
  have hP : MeasurableSet (𝒜.chartTarget b ∩ (𝒜.chart b).symm ⁻¹' 𝒜.disjointPiece b) := measurableSet_target_inter_preimage_symm _ (measurableSet_disjointPiece 𝒜 b)
  have hae : AEMeasurable (𝒜.chart b).symm
      ((volume.restrict (𝒜.chartTarget b ∩ (𝒜.chart b).symm ⁻¹' 𝒜.disjointPiece b)).withDensity
        fun x => ENNReal.ofReal ((G.frame b).volumeDensity x)) :=
    (((𝒜.chart b).continuousOn_symm.mono Set.inter_subset_left).aemeasurable hP).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [Measure.map_apply_of_aemeasurable hae (hS.inter (𝒜.chart a).open_source.measurableSet),
    withDensity_apply' _ _, Measure.restrict_restrict' hP]
  have hset : (𝒜.chart b).symm ⁻¹' (S ∩ (𝒜.chart a).source) ∩ (𝒜.chartTarget b ∩ (𝒜.chart b).symm ⁻¹' 𝒜.disjointPiece b) =
      𝒜.chartTarget b ∩ (𝒜.chart b).symm ⁻¹' (𝒜.disjointPiece b ∩ S ∩ (𝒜.chart a).source) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage]; tauto
  rw [hset]

theorem volume_restrict_source_eq_map_withDensity [Fact LocalIsometryNaturality] (𝒜 : FiniteAtlas X) (G : OrthonormalFrameMetric 𝒜) (a : Fin 𝒜.numCharts) :
    G.frameVolumeMeasure.restrict (𝒜.chart a).source = Measure.map (𝒜.chart a).symm
      ((volume.restrict (𝒜.chartTarget a)).withDensity fun x => ENNReal.ofReal ((G.frame a).volumeDensity x)) := by
  refine Measure.ext fun S hS => ?_
  have hU : MeasurableSet (𝒜.chartTarget a) := (𝒜.chart a).open_target.measurableSet
  have hae : AEMeasurable (𝒜.chart a).symm
      ((volume.restrict (𝒜.chartTarget a)).withDensity fun x => ENNReal.ofReal ((G.frame a).volumeDensity x)) :=
    (((𝒜.chart a).continuousOn_symm).aemeasurable hU).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [Measure.restrict_apply hS, OrthonormalFrameMetric.frameVolumeMeasure, Measure.coe_finsetSum, Finset.sum_apply]
  simp_rw [map_withDensity_apply_inter_source 𝒜 G a _ hS, lintegral_volumeDensity_transition_eq 𝒜 G a _ hS]
  have key : ∫⁻ y in ⋃ b, 𝒜.chartTarget a ∩ (𝒜.chart a).symm ⁻¹' (𝒜.disjointPiece b ∩ S),
      ENNReal.ofReal ((G.frame a).volumeDensity y) = ∑ b, ∫⁻ y in 𝒜.chartTarget a ∩ (𝒜.chart a).symm ⁻¹' (𝒜.disjointPiece b ∩ S),
      ENNReal.ofReal ((G.frame a).volumeDensity y) := by
    rw [lintegral_iUnion (s := fun b => 𝒜.chartTarget a ∩ (𝒜.chart a).symm ⁻¹' (𝒜.disjointPiece b ∩ S))
      (fun b => measurableSet_target_inter_preimage_symm (𝒜.chart a) ((measurableSet_disjointPiece 𝒜 b).inter hS)), tsum_fintype]
    intro b c h
    exact Set.disjoint_left.2 fun y hb hc => Set.disjoint_left.1 (pairwise_disjoint_disjointPiece 𝒜 h) hb.2.1 hc.2.1
  rw [Measure.map_apply_of_aemeasurable hae hS, withDensity_apply' _ _,
    Measure.restrict_restrict' hU, ← key]
  congr 2
  ext y
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨b, hy, _, hyS⟩; exact ⟨hyS, hy⟩
  · rintro ⟨hyS, hy⟩
    obtain ⟨b, hb⟩ := exists_mem_disjointPiece 𝒜 ((𝒜.chart a).symm y)
    exact ⟨b, hy, hb, hyS⟩

end DisjointPieceVolume

theorem volumeRestrictChartEq [Fact LocalIsometryNaturality] : VolumeRestrictChartEq := by
  intro X _ _ _ _ _ _ _ 𝒜 G a
  exact DisjointPieceVolume.volume_restrict_source_eq_map_withDensity 𝒜 G a

instance instFactVolumeRestrictChartEqOfLocalIsometryNaturality [Fact LocalIsometryNaturality] : Fact VolumeRestrictChartEq := ⟨volumeRestrictChartEq⟩

end MonopoleEquations
