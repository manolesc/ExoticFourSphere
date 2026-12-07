import MonopoleEquations.ConnectionsAndCurvature.FiniteAtlasTransitionMaps
open scoped ContDiff Manifold Topology
open Set
noncomputable section
namespace MonopoleEquations
namespace FiniteAtlasGluing

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] (𝒜 : FiniteAtlas X)

theorem contDiffOn_transition (a b : Fin 𝒜.numCharts) : ContDiffOn ℝ ∞ (𝒜.transition a b) (𝒜.overlap a b) := by
  have h := IsManifold.compatible_of_mem_maximalAtlas (𝒜.chart_mem_maximalAtlas a) (𝒜.chart_mem_maximalAtlas b)
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  have h1 := h.1
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    range_id, preimage_id, inter_univ, Function.id_comp, Function.comp_id] at h1
  convert h1 using 1
  · rfl
  · simp only [FiniteAtlas.overlap, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]

theorem isSmooth_localize_of_contMDiff {f : X → ℝ} (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) : 𝒜.IsSmooth (𝒜.localize f) := fun a =>
  contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (𝒜.chart_mem_maximalAtlas a)))

theorem contMDiff_globalize_of_isSmooth {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsCompatible f) (hs : 𝒜.IsSmooth f) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (𝒜.globalize f) := by
  intro p
  set a := 𝒜.chartIndex p
  have hon : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (f a ∘ 𝒜.chart a) (𝒜.chart a).source :=
    (contMDiffOn_iff_contDiffOn.mpr (hs a)).comp (contMDiffOn_of_mem_maximalAtlas (𝒜.chart_mem_maximalAtlas a))
      fun _ hy => (𝒜.chart a).map_source hy
  have heq : EqOn (𝒜.globalize f) (f a ∘ 𝒜.chart a) (𝒜.chart a).source := fun q hq => globalize_eq_of_mem_source 𝒜 hf a q hq
  exact (hon.congr heq).contMDiffAt ((𝒜.chart a).open_source.mem_nhds (mem_chart_chartIndex_source 𝒜 p))

theorem exists_isPartitionOfUnity [T2Space X] [CompactSpace X] : ∃ χ, 𝒜.IsPartitionOfUnity χ := by
  obtain ⟨g, hg⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 4) isClosed_univ
    (fun a => (𝒜.chart a).source) (fun a => (𝒜.chart a).open_source)
    (fun p _ => mem_iUnion.mpr (𝒜.exists_mem_chart_source p))
  refine ⟨fun a => g a, fun a => (g a).contMDiff, fun a p => g.nonneg a p, fun a => hg a,
    fun p => ?_⟩
  have := g.sum_eq_one (mem_univ p)
  rwa [finsum_eq_sum_of_fintype] at this

theorem exists_compact_subset_chartTarget_interior_cover [T2Space X] [CompactSpace X] : ∃ K : Fin 𝒜.numCharts → Set RealFourSpace,
    (∀ a, IsCompact (K a) ∧ K a ⊆ 𝒜.chartTarget a) ∧
    ∀ p, ∃ a, p ∈ (𝒜.chart a).source ∧ 𝒜.chart a p ∈ interior (K a) := by
  obtain ⟨χ, hχ⟩ := exists_isPartitionOfUnity 𝒜
  refine ⟨fun a => 𝒜.chart a '' tsupport (χ a), fun a => isCompact_chart_image_subset_chartTarget 𝒜 a _ (isClosed_tsupport _)
    (hχ.tsupport_subset a), fun p => ?_⟩
  have hne : ∑ a, χ a p ≠ 0 := by rw [hχ.sum_eq_one p]; exact one_ne_zero
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hps : p ∈ Function.support (χ a) := ha
  have hpsrc : p ∈ (𝒜.chart a).source := hχ.tsupport_subset a (subset_tsupport _ hps)
  refine ⟨a, hpsrc, ?_⟩
  have hopen : IsOpen ((𝒜.chart a).target ∩ (𝒜.chart a).symm ⁻¹' Function.support (χ a)) :=
    (𝒜.chart a).isOpen_inter_preimage_symm ((hχ.contMDiff a).continuous.isOpen_support)
  refine interior_maximal ?_ hopen ⟨(𝒜.chart a).map_source hpsrc, ?_⟩
  · rintro x ⟨hx, hxs⟩
    exact ⟨(𝒜.chart a).symm x, subset_tsupport _ hxs, (𝒜.chart a).right_inv hx⟩
  · show χ a ((𝒜.chart a).symm (𝒜.chart a p)) ≠ 0
    rw [(𝒜.chart a).left_inv hpsrc]; exact ha

end FiniteAtlasGluing

theorem atlasPropertiesHold_proof : AtlasPropertiesHold := by
  intro X _ _ _ _ _ 𝒜
  exact
  { isOpen_chartTarget := FiniteAtlasGluing.isOpen_chartTarget 𝒜
    isOpen_overlap := FiniteAtlasGluing.isOpen_overlap 𝒜
    overlap_subset := FiniteAtlasGluing.overlap_subset_chartTarget 𝒜
    overlap_self := FiniteAtlasGluing.overlap_self 𝒜
    isOpen_chartImage := FiniteAtlasGluing.isOpen_chartTargetOver 𝒜
    contDiffOn_transition := FiniteAtlasGluing.contDiffOn_transition 𝒜
    transition_mem_overlap := FiniteAtlasGluing.transition_mem_overlap 𝒜
    transition_mem_overlap_of_mem_inter := FiniteAtlasGluing.transition_mem_overlap_of_mem_inter 𝒜
    transition_self := FiniteAtlasGluing.transition_self_apply 𝒜
    transition_transition := FiniteAtlasGluing.transition_transition 𝒜
    mem_chart_chartIndex_source := FiniteAtlasGluing.mem_chart_chartIndex_source 𝒜
    globalize_eq_apply_chart := fun hf => FiniteAtlasGluing.globalize_eq_of_mem_source 𝒜 hf
    globalize_chart_symm := fun hf => FiniteAtlasGluing.globalize_chart_symm 𝒜 hf
    globalize_congr := fun h => FiniteAtlasGluing.globalize_congr 𝒜 h
    isCompatible_localize := FiniteAtlasGluing.isCompatible_localize 𝒜
    globalize_localize := FiniteAtlasGluing.globalize_localize 𝒜
    continuous_globalize := fun hf => FiniteAtlasGluing.continuous_globalize 𝒜 hf
    continuous_localize := fun hf => FiniteAtlasGluing.isContinuous_localize_of_continuous 𝒜 hf
    isSmooth_localize := fun hf => FiniteAtlasGluing.isSmooth_localize_of_contMDiff 𝒜 hf
    contMDiff_globalize := fun hf hs => FiniteAtlasGluing.contMDiff_globalize_of_isSmooth 𝒜 hf hs
    exists_isPartitionOfUnity := FiniteAtlasGluing.exists_isPartitionOfUnity 𝒜
    isCompact_image_chart := FiniteAtlasGluing.isCompact_chart_image_subset_chartTarget 𝒜
    exists_compact_shrinking := FiniteAtlasGluing.exists_compact_subset_chartTarget_interior_cover 𝒜
    exists_forall_le := fun hf => FiniteAtlasGluing.exists_forall_le_of_isContinuous 𝒜 hf }

instance instFactAtlasPropertiesHold : Fact AtlasPropertiesHold := ⟨atlasPropertiesHold_proof⟩

end MonopoleEquations
