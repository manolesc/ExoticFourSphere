import MonopoleEquations.ConnectionsAndCurvature.AdmissibleAtlas
open scoped ContDiff Manifold Topology
open Set
noncomputable section
namespace MonopoleEquations
namespace FiniteAtlasGluing

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] (𝒜 : FiniteAtlas X)

theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target

theorem isOpen_overlap (a b : Fin 𝒜.numCharts) : IsOpen (𝒜.overlap a b) :=
  (𝒜.chart a).isOpen_inter_preimage_symm (𝒜.chart b).open_source

theorem overlap_subset_chartTarget (a b : Fin 𝒜.numCharts) : 𝒜.overlap a b ⊆ 𝒜.chartTarget a := inter_subset_left

theorem overlap_self (a : Fin 𝒜.numCharts) : 𝒜.overlap a a = 𝒜.chartTarget a :=
  inter_eq_left.mpr fun _ hx => (𝒜.chart a).map_target hx

theorem isOpen_chartTargetOver (Ω : Set X) (hΩ : IsOpen Ω) (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTargetOver Ω a) :=
  (𝒜.chart a).isOpen_inter_preimage_symm hΩ

theorem transition_mem_overlap (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b) : 𝒜.transition a b x ∈ 𝒜.overlap b a := by
  refine ⟨(𝒜.chart b).map_source hx.2, ?_⟩
  show (𝒜.chart b).symm ((𝒜.chart b) ((𝒜.chart a).symm x)) ∈ (𝒜.chart a).source
  rw [(𝒜.chart b).left_inv hx.2]
  exact (𝒜.chart a).map_target hx.1

theorem transition_mem_overlap_of_mem_inter (a b c : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b ∩ 𝒜.overlap a c) :
    𝒜.transition a b x ∈ 𝒜.overlap b c := by
  refine ⟨(𝒜.chart b).map_source hx.1.2, ?_⟩
  show (𝒜.chart b).symm ((𝒜.chart b) ((𝒜.chart a).symm x)) ∈ (𝒜.chart c).source
  rw [(𝒜.chart b).left_inv hx.1.2]
  exact hx.2.2

theorem transition_self_apply (a : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.chartTarget a) : 𝒜.transition a a x = x :=
  (𝒜.chart a).right_inv hx

theorem transition_transition (a b c : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b) :
    𝒜.transition b c (𝒜.transition a b x) = 𝒜.transition a c x := by
  show (𝒜.chart c) ((𝒜.chart b).symm ((𝒜.chart b) ((𝒜.chart a).symm x))) = (𝒜.chart c) ((𝒜.chart a).symm x)
  rw [(𝒜.chart b).left_inv hx.2]

theorem mem_chart_chartIndex_source (p : X) : p ∈ (𝒜.chart (𝒜.chartIndex p)).source := (𝒜.exists_mem_chart_source p).choose_spec

theorem globalize_eq_of_mem_source {α : Type} {f : 𝒜.LocalFamily α} (hf : 𝒜.IsCompatible f) (a : Fin 𝒜.numCharts) (p : X)
    (hp : p ∈ (𝒜.chart a).source) : 𝒜.globalize f p = f a (𝒜.chart a p) := by
  have hi := mem_chart_chartIndex_source 𝒜 p
  have hx : 𝒜.chart (𝒜.chartIndex p) p ∈ 𝒜.overlap (𝒜.chartIndex p) a := by
    refine ⟨(𝒜.chart _).map_source hi, ?_⟩
    show (𝒜.chart (𝒜.chartIndex p)).symm (𝒜.chart (𝒜.chartIndex p) p) ∈ (𝒜.chart a).source
    rw [(𝒜.chart _).left_inv hi]; exact hp
  have := hf _ a _ hx
  unfold FiniteAtlas.globalize
  rw [this]
  show f a ((𝒜.chart a) ((𝒜.chart (𝒜.chartIndex p)).symm (𝒜.chart (𝒜.chartIndex p) p))) = _
  rw [(𝒜.chart _).left_inv hi]

theorem globalize_chart_symm {α : Type} {f : 𝒜.LocalFamily α} (hf : 𝒜.IsCompatible f) (a : Fin 𝒜.numCharts) (x : RealFourSpace)
    (hx : x ∈ 𝒜.chartTarget a) : 𝒜.globalize f ((𝒜.chart a).symm x) = f a x := by
  rw [globalize_eq_of_mem_source 𝒜 hf a _ ((𝒜.chart a).map_target hx), (𝒜.chart a).right_inv hx]

theorem globalize_congr {α : Type} {f g : 𝒜.LocalFamily α} (h : 𝒜.EqOnTargets f g) : 𝒜.globalize f = 𝒜.globalize g := by
  funext p
  exact h _ ((𝒜.chart _).map_source (mem_chart_chartIndex_source 𝒜 p))

theorem isCompatible_localize {α : Type} (f : X → α) : 𝒜.IsCompatible (𝒜.localize f) := by
  intro a b x hx
  show f ((𝒜.chart a).symm x) = f ((𝒜.chart b).symm ((𝒜.chart b) ((𝒜.chart a).symm x)))
  rw [(𝒜.chart b).left_inv hx.2]

theorem globalize_localize {α : Type} (f : X → α) : 𝒜.globalize (𝒜.localize f) = f := by
  funext p
  show f ((𝒜.chart _).symm (𝒜.chart _ p)) = f p
  rw [(𝒜.chart _).left_inv (mem_chart_chartIndex_source 𝒜 p)]

theorem continuous_globalize {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) : Continuous (𝒜.globalize f) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  set a := 𝒜.chartIndex p
  have hon : ContinuousOn (f a ∘ 𝒜.chart a) (𝒜.chart a).source :=
    (hf.2 a).comp (𝒜.chart a).continuousOn fun _ hy => (𝒜.chart a).map_source hy
  have heq : EqOn (𝒜.globalize f) (f a ∘ 𝒜.chart a) (𝒜.chart a).source := fun q hq =>
    globalize_eq_of_mem_source 𝒜 hf.1 a q hq
  exact ((hon.congr heq).continuousAt ((𝒜.chart a).open_source.mem_nhds (mem_chart_chartIndex_source 𝒜 p)))

theorem isContinuous_localize_of_continuous {f : X → ℝ} (hf : Continuous f) : 𝒜.IsContinuous (𝒜.localize f) :=
  ⟨isCompatible_localize 𝒜 f, fun a => hf.comp_continuousOn (𝒜.chart a).continuousOn_symm⟩

theorem isCompact_chart_image_subset_chartTarget [CompactSpace X] (a : Fin 𝒜.numCharts) (K : Set X) (hK : IsClosed K)
    (hKs : K ⊆ (𝒜.chart a).source) : IsCompact (𝒜.chart a '' K) ∧ 𝒜.chart a '' K ⊆ 𝒜.chartTarget a :=
  ⟨hK.isCompact.image_of_continuousOn ((𝒜.chart a).continuousOn.mono hKs),
    image_subset_iff.mpr fun _ hy => (𝒜.chart a).map_source (hKs hy)⟩

theorem exists_forall_le_of_isContinuous [CompactSpace X] {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (a : Fin 𝒜.numCharts) (x : RealFourSpace)
    (hx : x ∈ 𝒜.chartTarget a) : ∃ b, ∃ y ∈ 𝒜.chartTarget b, ∀ c, ∀ z ∈ 𝒜.chartTarget c, f c z ≤ f b y := by
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn ⟨(𝒜.chart a).symm x, mem_univ _⟩
    (continuous_globalize 𝒜 hf).continuousOn
  refine ⟨𝒜.chartIndex p, 𝒜.chart _ p, (𝒜.chart _).map_source (mem_chart_chartIndex_source 𝒜 p), fun c z hz => ?_⟩
  rw [← globalize_chart_symm 𝒜 hf.1 c z hz]
  exact hp (mem_univ _)

end FiniteAtlasGluing
end MonopoleEquations
