import MonopoleEquations.NeckSplicingLimits.MassConcentrationLimit
open scoped ContDiff Topology Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

theorem integralLimitWithAtoms_holds [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact IntegralTendstoOfBoundedConvergence] : IntegralLimitWithAtoms := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP hM ι l tn t' S f f' ht hf' hfn hu
  exact ⟨fun c hc => BumpLocalizedIntegral.tendsto_integral_add_sum_of_massConcentratesAt M hP hM l tn t' S f f' ht hf' hfn hu c hc,
    fun hpos hlim => BumpLocalizedIntegral.massConcentratesAt_zero_of_tendsto_integral M hP hM l tn t' S f f' ht hf' hfn hu hpos hlim⟩

instance instFactIntegralLimitWithAtoms [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [Fact IntegralTendstoOfBoundedConvergence] :
    Fact IntegralLimitWithAtoms := ⟨integralLimitWithAtoms_holds⟩

end MonopoleEquations
