import MonopoleEquations.BundlePairOrientation.DeformationChiralOperatorExistence
import MonopoleEquations.BundlePairOrientation.CodiffSelfDualAdjointOperator
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations

theorem deformationOperators_isFirstOrderWithSymbol [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact HasSmoothOperations] [Fact HasAssociatedBundleCocycles]
    [Fact HasEquivariantBundleMaps] [Fact IntegralPropertiesHold] [Fact IntegrationByPartsIdentities] [Fact CodiffSelfDualIdentities] [Fact DeformationExpansion] [Fact GaugeConnectionIdentities] :
    ExistsOperatorsWithSymbols := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P B M hP
  exact ⟨fun t c hc => FirstOrderOperatorRepresentation.exists_deformationOperator_isFirstOrderWithSymbol M hP t c hc, fun A hA => FirstOrderOperatorRepresentation.exists_chiralOperator_isFirstOrderWithSymbol M hP A hA,
    fun W _ _ _ κ Γ hκ hΓ => FirstOrderOperatorRepresentation.exists_codiffSelfDualOperator_formalAdjoint M hP κ Γ hκ hΓ⟩

instance instFactExistsOperatorsWithSymbols
    [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] [Fact HasSmoothOperations] [Fact HasAssociatedBundleCocycles]
    [Fact HasEquivariantBundleMaps] [Fact IntegralPropertiesHold] [Fact IntegrationByPartsIdentities] [Fact CodiffSelfDualIdentities] [Fact DeformationExpansion] [Fact GaugeConnectionIdentities] :
    Fact ExistsOperatorsWithSymbols := ⟨deformationOperators_isFirstOrderWithSymbol⟩

end MonopoleEquations
