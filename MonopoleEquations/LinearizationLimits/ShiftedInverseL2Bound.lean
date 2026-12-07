import MonopoleEquations.LinearizationLimits.ShiftedInverseTailDecay
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

theorem l2Bound_shiftedCompositeOperatorInverse [Fact ExistsTransportedSectionSequence] [Fact ConvergentSectionsCalculus] [Fact OperatorsTendstoModGauge] [Fact PointsHaveZeroCapacity] [Fact ShiftedInverseCharacterization] [Fact DeformationOperatorLocalCalculus]
    [Fact DeformationOperatorGlobalProperties] [Fact StandardRepresentationsCompatible] [Fact CurvatureVolumeBounded] [Fact IntegralPropertiesHold] [Fact IntegralOfCompatibleFamily] [Fact HasSmoothSectionCalculus]
    [Fact TendstoSmoothLocallyProperties] [Fact AtlasPropertiesHold] [Fact HasMetricConnectionCalculus] : ShiftedInverseTendstoLocallyL2 := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hR hev m f f' C hm hf hf' hfc
    a K hKU hK
  exact ShiftedInverseEnergyEstimate.tendsto_setIntegral_norm_sq_shiftedInverse_sub hP hM hR hev hm hf hf' hfc a hKU hK

instance instFactL2GradientBound
    [Fact ExistsTransportedSectionSequence] [Fact ConvergentSectionsCalculus] [Fact OperatorsTendstoModGauge] [Fact PointsHaveZeroCapacity] [Fact ShiftedInverseCharacterization] [Fact DeformationOperatorLocalCalculus]
    [Fact DeformationOperatorGlobalProperties] [Fact StandardRepresentationsCompatible] [Fact CurvatureVolumeBounded] [Fact IntegralPropertiesHold] [Fact IntegralOfCompatibleFamily] [Fact HasSmoothSectionCalculus]
    [Fact TendstoSmoothLocallyProperties] [Fact AtlasPropertiesHold] [Fact HasMetricConnectionCalculus] : Fact ShiftedInverseTendstoLocallyL2 := ⟨l2Bound_shiftedCompositeOperatorInverse⟩

end MonopoleEquations
