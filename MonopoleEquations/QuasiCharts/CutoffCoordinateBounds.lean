import MonopoleEquations.QuasiCharts.CutoffCovariantDerivNorm
open scoped ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace TubeModelGeometry
open BoundedDerivCutoff

theorem cutoffCoordinateBounds_holds [Fact IsRadialChange] [Fact IsModelMetric] [Fact AdaptedChartFrameProperties] : CutoffCoordinateBounds :=
  ⟨exists_hasBoundedDerivs_cutoffs_re_im, innerCutoff_outerCutoff_spec, exists_hasBoundedDerivs_comp_norm, fun k l ε g x _ _ hx hg =>
    norm_covariantDeriv_comp_evenCoordsToComplex (Fact.out : IsRadialChange) (Fact.out : IsModelMetric) (Fact.out : AdaptedChartFrameProperties) k l ε g x hx hg,
    fun p U U' e f Λ nj u C ε m hU h => hasBoundedChartWithMultiplicity_mono_isQuasiChart p U U' e f Λ nj u C ε m hU h⟩

instance instFactCutoffCoordinateBounds [Fact IsRadialChange] [Fact IsModelMetric] [Fact AdaptedChartFrameProperties] :
    Fact CutoffCoordinateBounds := ⟨cutoffCoordinateBounds_holds⟩

end TubeModelGeometry
end MonopoleEquations
