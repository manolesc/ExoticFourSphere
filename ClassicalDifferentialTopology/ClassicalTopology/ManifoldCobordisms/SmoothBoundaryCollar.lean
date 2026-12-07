import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.CollarFromInwardFlow
import ClassicalDifferentialTopology.ClassicalTopology.ManifoldCobordisms.SmoothOneSidedLocalFlow

open scoped Topology Manifold ContDiff NNReal
open Set Function Filter Metric
open ClassicalDifferentialTopology.ClassicalTopology.ManifoldTriad

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W]

omit [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W] [CompactSpace W] in
lemma _root_.ContDiffOn.comp_contMDiffOn_of_mapsTo {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {M : Type*} [TopologicalSpace M] {H' : Type*}
    [TopologicalSpace H'] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {J : ModelWithCorners ℝ E' H'} [ChartedSpace H' M] {g : F → F'} {f : M → F} {s : Set M}
    {t : Set F} (hg : ContDiffOn ℝ ∞ g t) (hf : ContMDiffOn J 𝓘(ℝ, F) ∞ f s) (h : MapsTo f s t) :
    ContMDiffOn J 𝓘(ℝ, F') ∞ (g ∘ f) s := fun x hx =>
  (hg (f x) (h hx)).comp_contMDiffWithinAt (hf x hx) h

variable (n W) in
structure SmoothBoundaryFlowEmbedding extends BoundaryFlowEmbedding n W where
  contMDiffOn_map : ContMDiffOn ((𝓡 n).prod 𝓘(ℝ, ℝ)) (modelWithCornersEuclideanHalfSpace (n + 1)) ∞ map
    (univ ×ˢ Icc 0 width)
  footPoint : W → W
  footPoint_mem_boundary : ∀ w ∈ (boundaryDefiningFunction n ⁻¹' Icc 0 width : Set W),
    footPoint w ∈ (modelWithCornersEuclideanHalfSpace (n + 1)).boundary W
  map_footPoint : ∀ w (hw : w ∈ (boundaryDefiningFunction n ⁻¹' Icc 0 width : Set W)),
    map (⟨footPoint w, footPoint_mem_boundary w hw⟩, boundaryDefiningFunction n w) = w
  footPoint_map : ∀ x : ManifoldBoundary n W, ∀ t ∈ Icc 0 width, footPoint (map (x, t)) = x
  contMDiffOn_footPoint : ContMDiffOn (modelWithCornersEuclideanHalfSpace (n + 1))
    (modelWithCornersEuclideanHalfSpace (n + 1)) ∞ footPoint (boundaryDefiningFunction n ⁻¹' Icc 0 width)

end ClassicalDifferentialTopology.ClassicalTopology.ManifoldBoundaryCollar

end
