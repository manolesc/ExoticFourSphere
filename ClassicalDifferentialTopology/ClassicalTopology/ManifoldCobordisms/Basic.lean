import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open scoped Manifold ContDiff Topology
open Set Function
open Fact.Manifold

noncomputable section

universe u

namespace ClassicalDifferentialTopology.ClassicalTopology

structure ManifoldTriad (n : ℕ) : Type (u + 1) where
  total : Type u
  [instTopologicalSpaceTotal : TopologicalSpace total]
  [instT2SpaceTotal : T2Space total]
  [instCompactSpaceTotal : CompactSpace total]
  [instChartedSpaceTotal : ChartedSpace (EuclideanHalfSpace (n + 1)) total]
  [instIsManifoldTotal : IsManifold (𝓡∂ (n + 1)) ∞ total]
  bottom : Type u
  [instTopologicalSpaceBottom : TopologicalSpace bottom]
  [instT2SpaceBottom : T2Space bottom]
  [instCompactSpaceIncoming : CompactSpace bottom]
  [instChartedSpaceIncoming : ChartedSpace (EuclideanSpace ℝ (Fin n)) bottom]
  [instIsManifoldIncoming : IsManifold (𝓡 n) ∞ bottom]
  outgoing : Type u
  [instTopologicalSpaceOutgoing : TopologicalSpace outgoing]
  [instT2SpaceOutgoing : T2Space outgoing]
  [instCompactSpaceOutgoing : CompactSpace outgoing]
  [instChartedSpaceOutgoing : ChartedSpace (EuclideanSpace ℝ (Fin n)) outgoing]
  [instIsManifoldOutgoing : IsManifold (𝓡 n) ∞ outgoing]
  incomingInclusion : bottom → total
  outgoingInclusion : outgoing → total
  contMDiff_incomingInclusion : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ incomingInclusion
  contMDiff_outgoingInclusion : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ outgoingInclusion
  isSmoothEmbedding_incomingInclusion : Manifold.IsSmoothEmbedding (𝓡 n) (𝓡∂ (n + 1)) ∞ incomingInclusion
  isSmoothEmbedding_outgoingInclusion : Manifold.IsSmoothEmbedding (𝓡 n) (𝓡∂ (n + 1)) ∞ outgoingInclusion
  disjoint_range : Disjoint (range incomingInclusion) (range outgoingInclusion)
  range_union_range_eq_boundary : range incomingInclusion ∪ range outgoingInclusion = (𝓡∂ (n + 1)).boundary total

namespace ManifoldTriad

attribute [instance] instTopologicalSpaceTotal instT2SpaceTotal instCompactSpaceTotal instChartedSpaceTotal instIsManifoldTotal instTopologicalSpaceBottom instT2SpaceBottom instCompactSpaceIncoming instChartedSpaceIncoming instIsManifoldIncoming
  instTopologicalSpaceOutgoing instT2SpaceOutgoing instCompactSpaceOutgoing instChartedSpaceOutgoing instIsManifoldOutgoing

variable {n : ℕ} (C : ManifoldTriad.{u} n)

lemma range_incomingInclusion_subset_boundary : range C.incomingInclusion ⊆ (𝓡∂ (n + 1)).boundary C.total :=
  C.range_union_range_eq_boundary ▸ subset_union_left

lemma range_outgoingInclusion_subset_boundary : range C.outgoingInclusion ⊆ (𝓡∂ (n + 1)).boundary C.total :=
  C.range_union_range_eq_boundary ▸ subset_union_right

lemma continuous_incomingInclusion : Continuous C.incomingInclusion := C.contMDiff_incomingInclusion.continuous

lemma continuous_outgoingInclusion : Continuous C.outgoingInclusion := C.contMDiff_outgoingInclusion.continuous

lemma injective_incomingInclusion : Injective C.incomingInclusion := C.isSmoothEmbedding_incomingInclusion.isEmbedding.injective

def incomingInclusionContinuousMap : C(C.bottom, C.total) := ⟨C.incomingInclusion, C.continuous_incomingInclusion⟩

def symm : ManifoldTriad.{u} n where
  total := C.total
  bottom := C.outgoing
  outgoing := C.bottom
  incomingInclusion := C.outgoingInclusion
  outgoingInclusion := C.incomingInclusion
  contMDiff_incomingInclusion := C.contMDiff_outgoingInclusion
  contMDiff_outgoingInclusion := C.contMDiff_incomingInclusion
  isSmoothEmbedding_incomingInclusion := C.isSmoothEmbedding_outgoingInclusion
  isSmoothEmbedding_outgoingInclusion := C.isSmoothEmbedding_incomingInclusion
  disjoint_range := C.disjoint_range.symm
  range_union_range_eq_boundary := by rw [union_comm]; exact C.range_union_range_eq_boundary

end ManifoldTriad

end ClassicalDifferentialTopology.ClassicalTopology

end
