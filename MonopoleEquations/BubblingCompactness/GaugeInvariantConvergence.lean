import MonopoleEquations.BubblingCompactness.FieldStrengthInvariantConvergence
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open GaugeInvariantConvergence

theorem gaugeInvariantsConverge_of_properties [Fact EquationsPassToSmoothLimit] [Fact GaugeInvarianceProperties] [Fact CurvatureGaugeCovariant] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] :
    GaugeInvariantsConverge := by
  intro r s V _ _ _ P τ hP ι l D g D' hG
  exact ⟨⟨hG.frame_isSmoothOn, hG.tendsto_potential.contDiffOn, hG.tendsto_spinor.contDiffOn⟩, eventuallyJetBoundedLocally_of_convergesAfterGauge τ hP hG,
    fun U hU ho => convergesAfterGauge_restrict hG hU ho, fun h hh => convergesAfterGauge_gaugeTransform hP hG h hh, tendstoSmoothLocally_jetNormSq τ hP hG,
    fun f => ⟨tendstoSmoothLocally_factorNormSq_selfDualFieldStrength τ hP hG f, tendstoSmoothLocally_factorNormSq_antiSelfDualFieldStrength τ hP hG f⟩, tendstoSmoothLocally_iteratedCovariantDerivNormSq_one τ hP hG, tendsto_norm_spinor_residuals_of_convergesAfterGauge τ hP hG⟩

instance instFactGaugeInvariantsConverge
    [Fact EquationsPassToSmoothLimit] [Fact GaugeInvarianceProperties] [Fact CurvatureGaugeCovariant] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] :
    Fact GaugeInvariantsConverge := ⟨gaugeInvariantsConverge_of_properties⟩

end MonopoleEquations
