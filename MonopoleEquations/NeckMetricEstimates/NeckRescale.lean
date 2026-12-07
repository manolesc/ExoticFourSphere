import MonopoleEquations.NeckMetricEstimates.ScaledNeckRescaleDerivBounds
open scoped ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations

open NeckRescaleDerivBounds in
theorem neckRescale_properties [Fact UniformDerivBoundsClosedUnderComp] : NeckRescaleProperties := by
  intro G Gi h
  refine ⟨fun A A' x hA hA' hx => ⟨neckRescale_mem_Ioo h hA', neckRescale_self h hA hx, neckRescale_sub h hA,
    fun A'' _ => neckRescale_neckRescale h hA hA', fun h1 h2 => neckRescale_eq_self_of_le_quarter h hA hA' hx.1 h1 h2,
    deriv_neckRescale_pos h hA hA' hx⟩, contDiffOn_neckRescale h, fun K k hK => ?_⟩
  obtain ⟨c, hc, hl⟩ := exists_pos_le_deriv_neckRescale_and_mul_le h K hK
  exact ⟨c, hc, hasUniformDerivBounds_scaledNeckRescale h K k hK, hl⟩

instance instFactNeckMapProperties [Fact UniformDerivBoundsClosedUnderComp] : Fact NeckRescaleProperties := ⟨neckRescale_properties⟩

end MonopoleEquations
