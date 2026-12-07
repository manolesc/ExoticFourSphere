import MonopoleEquations.SectionSpacesAndFibreAlgebras.AtlasJetNormScale
open scoped Topology ContDiff Manifold
open Set
noncomputable section
namespace MonopoleEquations
namespace ChartSquarePartitionOfUnity

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] (𝒜 : FiniteAtlas X)

theorem isOpen_overlap (a b : Fin 𝒜.numCharts) : IsOpen (𝒜.overlap a b) :=
  (𝒜.chart a).continuousOn_symm.isOpen_inter_preimage (𝒜.chart a).open_target (𝒜.chart b).open_source

theorem contDiffOn_transition (a b : Fin 𝒜.numCharts) : ContDiffOn ℝ ∞ (𝒜.transition a b) (𝒜.overlap a b) := by
  have h1 := contMDiffOn_symm_of_mem_maximalAtlas (𝒜.chart_mem_maximalAtlas a)
  have h2 := contMDiffOn_of_mem_maximalAtlas (𝒜.chart_mem_maximalAtlas b)
  have h3 : ContMDiffOn (𝓡 4) (𝓡 4) ∞ (𝒜.transition a b) (𝒜.overlap a b) :=
    h2.comp (h1.mono inter_subset_left) (fun x hx => hx.2)
  exact contMDiffOn_iff_contDiffOn.mp h3

theorem mapsTo_transition (a b : Fin 𝒜.numCharts) : MapsTo (𝒜.transition a b) (𝒜.overlap a b) (𝒜.overlap b a) := by
  intro x hx
  refine ⟨(𝒜.chart b).map_source hx.2, ?_⟩
  show (𝒜.chart b).symm ((𝒜.chart b) ((𝒜.chart a).symm x)) ∈ (𝒜.chart a).source
  rw [(𝒜.chart b).left_inv hx.2]
  exact (𝒜.chart a).map_target hx.1

theorem transition_transition (a b : Fin 𝒜.numCharts) : ∀ x ∈ 𝒜.overlap a b, 𝒜.transition b a (𝒜.transition a b x) = x := by
  intro x hx
  simp only [FiniteAtlas.transition, Function.comp_apply]
  rw [(𝒜.chart b).left_inv hx.2, (𝒜.chart a).right_inv hx.1]

theorem exists_smoothPartitionOfUnity_subordinate : ∃ f : SmoothPartitionOfUnity (Fin 𝒜.numCharts) (𝓡 4) X univ,
    f.IsSubordinate (fun a => (𝒜.chart a).source) :=
  SmoothPartitionOfUnity.exists_isSubordinate (𝓡 4) isClosed_univ _ (fun a => (𝒜.chart a).open_source)
    (fun p _ => mem_iUnion.2 (𝒜.exists_mem_chart_source p))

end ChartSquarePartitionOfUnity
end MonopoleEquations
