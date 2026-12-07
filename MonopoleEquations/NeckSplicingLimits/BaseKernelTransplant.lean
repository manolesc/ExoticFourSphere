import MonopoleEquations.NeckSplicingLimits.RootSplicingGluing
noncomputable section
namespace MonopoleEquations

theorem baseKernelTransplant_exists [Fact PointsHaveZeroCapacity] [Fact ExistsTransportedSectionSequence] [Fact ConvergentSectionsCalculus] [Fact OperatorsTendstoModGauge] [Fact StandardRepresentationsCompatible]
    [Fact DeformationOperatorGlobalProperties] [Fact DeformationOperatorLocalCalculus] [Fact WordValuesAreSections] [Fact SourcesAreSmoothSections] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact AtlasPropertiesHold]
    [Fact HasMetricConnectionCalculus] : BaseKernelTransplantExists :=
  RootSplicingLimit.gluing_at_root

instance instFactBaseKernelTransplantExists
    [Fact PointsHaveZeroCapacity] [Fact ExistsTransportedSectionSequence] [Fact ConvergentSectionsCalculus] [Fact OperatorsTendstoModGauge] [Fact StandardRepresentationsCompatible]
    [Fact DeformationOperatorGlobalProperties] [Fact DeformationOperatorLocalCalculus] [Fact WordValuesAreSections] [Fact SourcesAreSmoothSections] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact AtlasPropertiesHold]
    [Fact HasMetricConnectionCalculus] : Fact BaseKernelTransplantExists := ⟨baseKernelTransplant_exists⟩

end MonopoleEquations
