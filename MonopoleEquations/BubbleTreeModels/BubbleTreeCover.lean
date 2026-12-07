import MonopoleEquations.BubbleTreeModels.LimitTreeCoverIndex
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open BubbleTreeCover

theorem countableDistControlledTreeCover [Fact CountableBaseChartCover] [Fact ExistsBubbleCountableCovers] [Fact CentredConnectionChartsExist] [Fact ZeroEnergyConnectionTrivial] [Fact TwoChartConnectionProperties]
    [Fact RotateAndReframeInvariance] [Fact ThickeningSpaceGaugeNaturality] [Fact MomentFunctionalIsoInvariance] [Fact MomentFunctionalEquivariance] [Fact MomentFunctionalLocallyDistControlled] [Fact IntegralOfCompatibleFamily] [Fact HasSmoothSectionCalculus]
    [Fact HasAssociatedBundleCocycles] : CountableDistControlledTreeCover := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p ε₀ k C H hε₀ b ε hch
  obtain ⟨Dt, hG⟩ := exists_isRegularCoverData hB hS p b ε hch
  refine ⟨{ix : CoverIndex Dt k // ix.paramDim < k}, inferInstance, fun i => i.1.paramDim, fun i => admissibleParamSet 𝒟 p ε₀ i.1,
    fun i => i.1.tree, fun i => ⟨i.2, exists_local_dist_le_mul_tree_section_and_moment hB hS hε₀ C H hG i.1⟩, fun T' hL => ?_⟩
  obtain ⟨ix, hdim, x, hx, g, hg, h1, h2⟩ := exists_coverIndex_of_isLimitTree hB hS hε₀ C H hch hG T' hL
  exact ⟨⟨ix, hdim⟩, x, hx, g, hg, h1, h2⟩

instance instFactTreeCovering
    [Fact CountableBaseChartCover] [Fact ExistsBubbleCountableCovers] [Fact CentredConnectionChartsExist] [Fact ZeroEnergyConnectionTrivial] [Fact TwoChartConnectionProperties]
    [Fact RotateAndReframeInvariance] [Fact ThickeningSpaceGaugeNaturality] [Fact MomentFunctionalIsoInvariance] [Fact MomentFunctionalEquivariance] [Fact MomentFunctionalLocallyDistControlled] [Fact IntegralOfCompatibleFamily] [Fact HasSmoothSectionCalculus]
    [Fact HasAssociatedBundleCocycles] : Fact CountableDistControlledTreeCover := ⟨countableDistControlledTreeCover⟩

end MonopoleEquations
