import MonopoleEquations.ConnectionsAndCurvature.LocalConfigurationsAndPullback
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
namespace PullbackAtlas

variable {X X' : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]
  [TopologicalSpace X'] [ChartedSpace RealFourSpace X']

def pullbackAtlas [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 4) ∞ X'] (f : X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X') (𝒜' : FiniteAtlas X') :
    FiniteAtlas X where
  numCharts := 𝒜'.numCharts
  chart a := f.toHomeomorph.toOpenPartialHomeomorph.trans (𝒜'.chart a)
  chart_mem_maximalAtlas a := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · intro p hp
      have hp' : f p ∈ (𝒜'.chart a).source := by simpa using hp
      exact (((contMDiffOn_of_mem_maximalAtlas (𝒜'.chart_mem_maximalAtlas a)).contMDiffAt
        ((𝒜'.chart a).open_source.mem_nhds hp')).comp p f.contMDiff.contMDiffAt).contMDiffWithinAt
    · intro x hx
      have hx' : x ∈ (𝒜'.chart a).target := by simpa using hx
      exact (f.symm.contMDiff.contMDiffAt.comp x
        ((contMDiffOn_symm_of_mem_maximalAtlas (𝒜'.chart_mem_maximalAtlas a)).contMDiffAt
          ((𝒜'.chart a).open_target.mem_nhds hx'))).contMDiffWithinAt
  exists_mem_chart_source p := by
    obtain ⟨a, ha⟩ := 𝒜'.exists_mem_chart_source (f p)
    exact ⟨a, by simpa using ha⟩

variable [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 4) ∞ X'] (f : X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X') (𝒜' : FiniteAtlas X')

theorem pullbackAtlas_chart_apply (a : Fin (pullbackAtlas f 𝒜').numCharts) (p : X) : (pullbackAtlas f 𝒜').chart a p = 𝒜'.chart a (f p) := rfl
theorem pullbackAtlas_chart_symm_apply (a : Fin (pullbackAtlas f 𝒜').numCharts) (x : RealFourSpace) : ((pullbackAtlas f 𝒜').chart a).symm x = f.symm ((𝒜'.chart a).symm x) := rfl

end PullbackAtlas
end MonopoleEquations
