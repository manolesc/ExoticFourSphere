import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.Basic
import ClassicalDifferentialTopology.ClassicalTopology.SingularHomology.HomotopyInvariance

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

universe u

namespace ClassicalDifferentialTopology.ClassicalTopology

structure BoundingManifold (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    Type (u + 1) where
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace (n + 1)) carrier]
  [isManifold : IsManifold (𝓡∂ (n + 1)) ∞ carrier]
  inclusion : M → carrier
  contMDiff_inclusion : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ inclusion
  isSmoothEmbedding_inclusion : Manifold.IsSmoothEmbedding (𝓡 n) (𝓡∂ (n + 1)) ∞ inclusion
  range_inclusion : range inclusion = (𝓡∂ (n + 1)).boundary carrier

end ClassicalDifferentialTopology.ClassicalTopology

end
