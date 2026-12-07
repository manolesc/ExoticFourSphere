import MonopoleEquations.WeightedAnalysis.GaugeActionNormBound

noncomputable section

namespace MonopoleEquations

open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem gaugeNormBound [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact CovariantDerivExplicitForm] [Fact PlanarGaugeEquivariance] [Fact TipParallelSectionProperties]
    [Fact WeightedL2BoundTwoEnds] [Fact FibreAlgebraGaugeGroupProperties] : GaugeNormBound := by
  intro D hD 𝒮 h𝒮 _
  obtain ⟨C, hC⟩ := GaugeGroupL2Bounds.exists_norm_gauge_le_fieldNorm_gaugeAct D hD 𝒮 h𝒮
  exact ⟨C, fun t _ g hg u => hC t g hg u⟩

instance instFactRealizationLTwoBound
    [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact CovariantDerivExplicitForm] [Fact PlanarGaugeEquivariance] [Fact TipParallelSectionProperties]
    [Fact WeightedL2BoundTwoEnds] [Fact FibreAlgebraGaugeGroupProperties] : Fact GaugeNormBound := ⟨gaugeNormBound⟩

end MonopoleEquations
