import MonopoleEquations.SectionSpacesAndFibreAlgebras.ChartSquarePartitionOfUnity
open scoped Topology ContDiff Manifold
open Set
noncomputable section
namespace MonopoleEquations
namespace ChartSquarePartitionOfUnity

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] (𝒜 : FiniteAtlas X)

theorem nonempty_compactShrinking : Nonempty (CompactShrinking 𝒜) := by
  obtain ⟨f, hf⟩ := exists_smoothPartitionOfUnity_subordinate 𝒜
  have h : ∀ a, ∃ L, IsCompact L ∧ chartSupportImage 𝒜 f a ⊆ interior L ∧ L ⊆ 𝒜.chartTarget a := fun a =>
    exists_compact_between (isCompact_chartSupportImage hf a) (𝒜.chart a).open_target (chartSupportImage_subset_chartTarget hf a)
  choose L hLc hLi hLs using h
  refine ⟨⟨L, hLc, hLs, fun p => ?_⟩⟩
  obtain ⟨a, ha⟩ := f.exists_pos_of_mem (mem_univ p)
  have hp : p ∈ tsupport (f a) := subset_tsupport _ ha.ne'
  exact ⟨a, hf a hp, hLi a ⟨p, hp, rfl⟩⟩

theorem exists_compactNesting (K : CompactShrinking 𝒜) : ∃ K' : CompactShrinking 𝒜, ∀ a, CompactNesting (K.compactPiece a) (K'.compactPiece a) (𝒜.chartTarget a) := by
  have h : ∀ a, ∃ L, IsCompact L ∧ K.compactPiece a ⊆ interior L ∧ L ⊆ 𝒜.chartTarget a := fun a =>
    exists_compact_between (K.isCompact a) (𝒜.chart a).open_target (K.subset_chartTarget a)
  choose L hLc hLi hLs using h
  refine ⟨⟨L, hLc, hLs, fun p => ?_⟩,
    fun a => ⟨K.isCompact a, hLc a, (𝒜.chart a).open_target, hLi a, hLs a⟩⟩
  obtain ⟨a, h1, h2⟩ := K.exists_mem_interior p
  exact ⟨a, h1, hLi a (interior_subset h2)⟩

end ChartSquarePartitionOfUnity

theorem atlasShrinkingExists_holds : AtlasShrinkingExists := by
  intro X _ _ _ _ _ _ _ 𝒜
  obtain ⟨f, hf⟩ := ChartSquarePartitionOfUnity.exists_smoothPartitionOfUnity_subordinate 𝒜
  exact ⟨⟨_, ChartSquarePartitionOfUnity.isSquarePartitionOfUnity_chartCutoff hf⟩, ChartSquarePartitionOfUnity.nonempty_compactShrinking 𝒜, ChartSquarePartitionOfUnity.exists_compactNesting 𝒜,
    fun a b => ⟨ChartSquarePartitionOfUnity.isOpen_overlap 𝒜 a b, ChartSquarePartitionOfUnity.contDiffOn_transition 𝒜 a b,
      ChartSquarePartitionOfUnity.mapsTo_transition 𝒜 a b, ChartSquarePartitionOfUnity.transition_transition 𝒜 a b⟩⟩

instance instFactAtlasShrinkingExists : Fact AtlasShrinkingExists := ⟨atlasShrinkingExists_holds⟩

end MonopoleEquations
