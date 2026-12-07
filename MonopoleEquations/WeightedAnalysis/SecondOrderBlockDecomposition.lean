import MonopoleEquations.WeightedAnalysis.SecondOrderBlockOperatorsExistence
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath DeformationBlockOperators

set_option maxHeartbeats 1600000 in
theorem secondOrderGaugeBlockDecomposition_holds [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact CoefficientsScaledBoundedEquivariant] [Fact HomotopyCoercivity]
    [Fact DeformationTargetSplitting] [Fact WeightOperatorProperties] [Fact CodiffAdjointInfinitesimalAction] [Fact LinearizationCompActionIsMultiplication] [Fact RealizationFieldEquationFormulas] [Fact FieldComponentProperties] [Fact SymbolComplexStructureProperties]
    [Fact CutoffProperties] [Fact ExistsStandardScale] [Fact StandardScaleOperatorBounds] [Fact StandardScaleElliptic] [Fact EllipticProductBlockIndex] [Fact OperatorPathLaws] : SecondOrderGaugeBlockDecomposition := by
  intro D hD 𝒮 h𝒮 s
  obtain ⟨sW, hsW⟩ := (Fact.out : ExistsStandardScale) DeformationTarget deformationNegationSymmetry
  obtain ⟨O, hO, hE1, hE2, hk⟩ := exists_secondOrderBlockOperators hD h𝒮 s sW hsW
  have gX := ((Fact.out : StandardScaleElliptic) FieldSpace fieldNegationSymmetry 𝒮.configScale hO.configScale_isStandard FieldSpace fieldNegationSymmetry 𝒮.configScale hO.configScale_isStandard).1
  have gY := ((Fact.out : StandardScaleElliptic) EquationSpace equationNegationSymmetry 𝒮.equationScale hO.equationScale_isStandard EquationSpace equationNegationSymmetry 𝒮.equationScale hO.equationScale_isStandard).1
  have gM := ((Fact.out : StandardScaleElliptic) GaugeAlgebra gaugeNegationSymmetry 𝒮.sliceScale hO.sliceScale_isStandard GaugeAlgebra gaugeNegationSymmetry 𝒮.sliceScale hO.sliceScale_isStandard).1
  have tK : IsScaledDerivBounded 0 (fun z => -(O.pointwiseGaugeToEquation z ∘L InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling)) :=
    isScaledDerivBounded_congr (isScaledDerivBounded_map_clm (-((ContinuousLinearMap.compL ℝ GaugeAlgebra GaugeAlgebra EquationSpace).flip (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling))) (hk 0))
      (fun z _ => by simp)
  have tR2 : IsScaledDerivBounded 0 (fun z => -(InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ∘L (ContinuousLinearMap.adjoint (𝕜 := ℝ) (O.pointwiseGaugeToEquation z)))) :=
    isScaledDerivBounded_congr (isScaledDerivBounded_map_clm (-(ContinuousLinearMap.compL ℝ EquationSpace GaugeAlgebra GaugeAlgebra (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling)) ∘L adjointCLM GaugeAlgebra EquationSpace) (hk 0))
      (fun z _ => by simp [adjointMap_apply])
  have r1 : WeightedPuncturedPlane.RepresentsMultiplication (O.projEquation ∘ₗ O.deformationOperator ∘ₗ O.deformationParametrix ∘ₗ O.inclGauge) (fun z => -(O.pointwiseGaugeToEquation z ∘L InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling)) := fun γ z hz => by
    simp only [LinearMap.comp_apply]
    rw [projEquation_deformationOperator_parametrix_inclGauge hD h𝒮 hO, Submodule.coe_neg, Pi.neg_apply, equationDeriv_scaledInfinitesimalAction_apply hO γ hz]
    simp
  have r4 : WeightedPuncturedPlane.RepresentsMultiplication (O.projEquation ∘ₗ O.deformationOp ∘ₗ O.deformationAdjoint ∘ₗ O.inclGauge) (fun z => -(O.pointwiseGaugeToEquation z ∘L InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling)) := fun γ z hz => by
    simp only [LinearMap.comp_apply]
    rw [projEquation_deformationOp_adjoint_inclGauge_apply hD h𝒮 hO γ hz]
    simp
  have e3 := gaugeBlock_deformationOp_comp_adjoint_eq_equationToGauge hD h𝒮 hO
  have e2 : O.projGauge ∘ₗ O.deformationOperator ∘ₗ O.deformationParametrix ∘ₗ O.inclEquation = O.equationToGauge :=
    eq_equationToGauge_of_inner_eq hO _ (O.projEquation ∘ₗ O.deformationOp ∘ₗ O.deformationAdjoint ∘ₗ O.inclGauge) (fun γ z hz => projEquation_deformationOp_adjoint_inclGauge_apply hD h𝒮 hO γ hz)
      (fun y γ => inner_gaugeBlock_deformationOperator_comp_parametrix hO y γ)
  have b1 : 𝒮.sliceScale.IsOrderOne 𝒮.equationScale (O.projEquation ∘ₗ O.deformationOperator ∘ₗ O.deformationParametrix ∘ₗ O.inclGauge) := boundedInScale_of_pointwise_tame hO.sliceScale_isStandard hO.equationScale_isStandard r1 tK
  have b2 : 𝒮.equationScale.IsOrderOne 𝒮.sliceScale (O.projGauge ∘ₗ O.deformationOperator ∘ₗ O.deformationParametrix ∘ₗ O.inclEquation) := by
    rw [e2]; exact boundedInScale_of_pointwise_tame hO.equationScale_isStandard hO.sliceScale_isStandard hO.scaledAdjointActionCoeff_representsMultiplication tR2
  have b3 : 𝒮.equationScale.IsOrderOne 𝒮.sliceScale (O.projGauge ∘ₗ O.deformationOp ∘ₗ O.deformationAdjoint ∘ₗ O.inclEquation) := by
    rw [e3]; exact boundedInScale_of_pointwise_tame hO.equationScale_isStandard hO.sliceScale_isStandard hO.scaledAdjointActionCoeff_representsMultiplication tR2
  have b4 : 𝒮.sliceScale.IsOrderOne 𝒮.equationScale (O.projEquation ∘ₗ O.deformationOp ∘ₗ O.deformationAdjoint ∘ₗ O.inclGauge) := boundedInScale_of_pointwise_tame hO.sliceScale_isStandard hO.equationScale_isStandard r4 tK
  have H := (Fact.out : EllipticProductBlockIndex) (rapidEquivariantSubmodule fieldNegationSymmetry) 𝒮.configScale (rapidEquivariantSubmodule deformationNegationSymmetry) sW (rapidEquivariantSubmodule equationNegationSymmetry) 𝒮.equationScale (rapidEquivariantSubmodule gaugeNegationSymmetry) 𝒮.sliceScale (rapidEquivariantSubmodule deformationNegationSymmetry) sW (rapidEquivariantSubmodule equationNegationSymmetry) 𝒮.equationScale
    (rapidEquivariantSubmodule gaugeNegationSymmetry) 𝒮.sliceScale O.deformationOperator O.deformationAdjoint O.deformationParametrix O.deformationOp O.projEquation O.projGauge O.inclEquation O.inclGauge O.projEquation O.projGauge O.inclEquation O.inclGauge gX hO.deformationScale_isAdmissible gY gM hO.deformationScale_isAdmissible gY gM
    hE1 hE2 hO.deformationScale_split hO.deformationScale_split b1 b2 b3 b4
  exact ⟨O.projGauge ∘ₗ O.deformationOperator ∘ₗ O.deformationParametrix ∘ₗ O.inclGauge, O.projGauge ∘ₗ O.deformationOp ∘ₗ O.deformationAdjoint ∘ₗ O.inclGauge, O.gaugeScalar, hO.couplingScale_representsMultiplication,
    fun γ => projGauge_deformationOperator_parametrix_inclGauge hD h𝒮 hO γ, H.1, H.2.1, H.2.2, fun ζ hζ z hz => gaugeFixingCondition_eq_zero_of_gaugeBlock_eq_zero hD h𝒮 hO ζ hζ hz⟩

instance instFactSecondOrderOperatorBlockDecomposition
    [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact CoefficientsScaledBoundedEquivariant] [Fact HomotopyCoercivity]
    [Fact DeformationTargetSplitting] [Fact WeightOperatorProperties] [Fact CodiffAdjointInfinitesimalAction] [Fact LinearizationCompActionIsMultiplication] [Fact RealizationFieldEquationFormulas] [Fact FieldComponentProperties] [Fact SymbolComplexStructureProperties]
    [Fact CutoffProperties] [Fact ExistsStandardScale] [Fact StandardScaleOperatorBounds] [Fact StandardScaleElliptic] [Fact EllipticProductBlockIndex] [Fact OperatorPathLaws] : Fact SecondOrderGaugeBlockDecomposition :=
  ⟨secondOrderGaugeBlockDecomposition_holds⟩

end MonopoleEquations
