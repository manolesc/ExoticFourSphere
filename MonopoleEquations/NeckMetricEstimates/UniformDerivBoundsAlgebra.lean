import MonopoleEquations.NeckMetricEstimates.UniformDerivBoundsOperations
import MonopoleEquations.NeckMetricEstimates.UniformDerivBoundsBilinear
open scoped ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations

theorem uniformDerivBoundsClosedUnderAlgebra : UniformDerivBoundsClosedUnderAlgebra := by
  intro ι E A B D _ _ _ _ _ _ _ _ k S w w'
  exact ⟨fun c hc hw => HasUniformDerivBounds.const k S w c hc hw, fun c L hc hw => HasUniformDerivBounds.affine k S w c L hc hw,
    fun g k' S' h hk hS hw => HasUniformDerivBounds.mono w' k' S' h hk hS hw, fun g g' h hgg => HasUniformDerivBounds.congr_eventuallyEq h hgg,
    fun g κ p h => HasUniformDerivBounds.reindex p h, fun g S' hw h h' => HasUniformDerivBounds.union S' hw h h',
    fun g p hw h h' => HasUniformDerivBounds.of_subtype_of_subtype_not p hw h h', fun g g' h h' => ⟨h.add h', h.sub h'⟩,
    fun n g hw h => HasUniformDerivBounds.sum hw n g h, fun g L h => h.continuousLinearMap_comp L, fun g c h => h.smul c,
    fun g h hg hh => hg.prodMk hh, fun g h L hg hh => HasUniformDerivBounds.bilinear L hg hh, fun g => HasUniformDerivBounds.succ_iff g⟩

instance instFactUniformDerivBoundsClosedUnderAlgebra : Fact UniformDerivBoundsClosedUnderAlgebra := ⟨uniformDerivBoundsClosedUnderAlgebra⟩

end MonopoleEquations
