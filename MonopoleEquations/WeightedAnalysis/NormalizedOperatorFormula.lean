import MonopoleEquations.WeightedAnalysis.ModelCoefficientProperties
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
import MonopoleEquations.WeightedAnalysis.FirstOrderPartRemainingComponents
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath NormalizedDeformationOperator

theorem normalisedOperatorAtReference_holds [Fact LinearizationCoordFormulas] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] [Fact FieldComponentProperties] [Fact WeightProperties] [Fact ScaleFunctionsProperties]
    [Fact MassTermProperties] : NormalisedOperatorAtReference := by
  intro D hD s u z hz hu
  obtain ⟨hc, -, -, -⟩ := referenceConfigurationAt_components D hD s hz
  have hv := differentiableAt_variation D hD s u hz hu
  obtain ⟨-, hG, -⟩ := (Fact.out : LinearizationCoordFormulas) (D.warpedMetricAt s) originComplement (warpedMetricAt_isSmoothPositiveOn D hD s) D.couplings (D.referenceConfigurationAt s) (D.variation s u) z hz hc hv
  rw [normalizedDeformationOperator_eq, hG, map_add, normalizingMap_deformationMassPart_variation D hD s u hz, slowWeight_smul_firstOrderOperator_eq]
  show _ = firstOrderPart D s u z + _
  congr 1
  apply deformationTarget_ext
  · exact normalizingMap_deformationFirstOrderPart_fst_fst D hD s u hz hu
  · intro k; fin_cases k
    · exact normalizingMap_deformationFirstOrderPart_fst_snd_zero D hD s u hz hu
    · exact normalizingMap_deformationFirstOrderPart_fst_snd_one D hD s u hz hu
    · exact normalizingMap_deformationFirstOrderPart_fst_snd_two D hD s u hz hu
  · exact normalizingMap_deformationFirstOrderPart_snd D hD s u hz hu

instance instFactTangentOperatorFormula
    [Fact LinearizationCoordFormulas] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] [Fact FieldComponentProperties] [Fact WeightProperties] [Fact ScaleFunctionsProperties] [Fact MassTermProperties] :
    Fact NormalisedOperatorAtReference := ⟨normalisedOperatorAtReference_holds⟩

end MonopoleEquations
