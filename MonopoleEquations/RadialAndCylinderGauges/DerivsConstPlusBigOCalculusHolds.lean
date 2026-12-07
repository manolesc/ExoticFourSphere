import MonopoleEquations.RadialAndCylinderGauges.DerivsConstPlusBigOClosure
open scoped ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DerivsConstPlusBigOUpTo

theorem derivsConstPlusBigOCalculus [Fact ScaledDerivBigOCalculus] [Fact RadialMomentIntegralBounds] : DerivsConstPlusBigOCalculus := by
  intro A _ _ _ A' _ _ _ A'' _ _ _ β ρ hβ hβ1 hρ j
  have hO : ScaledDerivBigOCalculus := Fact.out
  have hR : RadialMomentIntegralBounds := Fact.out
  refine ⟨fun f hf => derivsConstPlusBigOUpTo_of_contDiffOn hO hρ hβ1 j hf, fun f hf => ?_⟩
  refine ⟨scaledDerivBigONearOrigin_zero_of_derivsConstPlusBigOUpTo hO hρ hβ hf, derivsConstPlusBigOUpTo_of_le (Nat.zero_le j) hf, fun i hi => derivsConstPlusBigOUpTo_of_le hi hf,
    fun g he => derivsConstPlusBigOUpTo_congr hO hρ j hf he, fun g hg => derivsConstPlusBigOUpTo_add hO hρ j hf hg,
    fun L => derivsConstPlusBigOUpTo_clm_comp hO hρ L j hf, fun L g hg => derivsConstPlusBigOUpTo_bilinear hO hρ hβ L j hf hg,
    fun k => derivsConstPlusBigOUpTo_radialMomentIntegral hO hR hρ hβ j hf k⟩

instance instFactDerivsConstPlusBigOCalculus [Fact ScaledDerivBigOCalculus] [Fact RadialMomentIntegralBounds] : Fact DerivsConstPlusBigOCalculus := ⟨derivsConstPlusBigOCalculus⟩

end MonopoleEquations
