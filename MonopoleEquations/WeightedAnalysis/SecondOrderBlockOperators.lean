import MonopoleEquations.WeightedAnalysis.ScaledDerivBoundsParity
open scoped Topology RealInnerProductSpace ContDiff
open Set Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace DeformationBlockOperators
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

structure SecondOrderBlockOperators (D : CouplingPath) (𝒮 : D.GaugeSliceSystem) (s : ℝ) (sW : InnerProductScale (rapidEquivariantSubmodule deformationNegationSymmetry)) where
  projEquation : rapidEquivariantSubmodule deformationNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule equationNegationSymmetry
  projGauge : rapidEquivariantSubmodule deformationNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule gaugeNegationSymmetry
  inclEquation : rapidEquivariantSubmodule equationNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule deformationNegationSymmetry
  inclGauge : rapidEquivariantSubmodule gaugeNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule deformationNegationSymmetry
  deformationAdjoint : rapidEquivariantSubmodule deformationNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule fieldNegationSymmetry
  deformationOp : rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule deformationNegationSymmetry
  deformationParametrix : rapidEquivariantSubmodule deformationNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule fieldNegationSymmetry
  fieldSecondOrderOp : rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule fieldNegationSymmetry
  deformationSecondOrderOp : rapidEquivariantSubmodule deformationNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule deformationNegationSymmetry
  gaugeSecondOrderOp : rapidEquivariantSubmodule gaugeNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule gaugeNegationSymmetry
  gaugeScalar : rapidEquivariantSubmodule gaugeNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule gaugeNegationSymmetry
  equationToGauge : rapidEquivariantSubmodule equationNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule gaugeNegationSymmetry
  pointwiseGaugeToEquation : ℂ → GaugeAlgebra →L[ℝ] EquationSpace

namespace SecondOrderBlockOperators
variable {D : CouplingPath} {𝒮 : D.GaugeSliceSystem} {s : ℝ} {sW : InnerProductScale (rapidEquivariantSubmodule deformationNegationSymmetry)} (O : SecondOrderBlockOperators D 𝒮 s sW)
def deformationOperator : rapidEquivariantSubmodule fieldNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule deformationNegationSymmetry := O.inclEquation ∘ₗ 𝒮.equationDeriv s 0 + O.inclGauge ∘ₗ 𝒮.gaugeFixing s 0
def scaledInfinitesimalAction : rapidEquivariantSubmodule gaugeNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule fieldNegationSymmetry := 𝒮.infinitesimalAction s 0 ∘ₗ LinearMap.inr ℝ D.gaugeAlgebraLimitSubspace (rapidEquivariantSubmodule gaugeNegationSymmetry) ∘ₗ O.gaugeScalar

structure IsAdmissible : Prop where
  deformationScale_isStandard : IsStandardScale sW
  deformationScale_isAdmissible : sW.IsAdmissible
  deformationScale_split : InnerProductScale.OrthogonalSplitting sW 𝒮.equationScale 𝒮.sliceScale O.projEquation O.projGauge O.inclEquation O.inclGauge
  equationProj_representsMultiplication : WeightedPuncturedPlane.RepresentsMultiplication O.projEquation (fun _ => deformationEquationProj)
  gaugeProj_representsMultiplication : WeightedPuncturedPlane.RepresentsMultiplication O.projGauge (fun _ => deformationGaugeProj)
  equationIncl_representsMultiplication : WeightedPuncturedPlane.RepresentsMultiplication O.inclEquation (fun _ => deformationEquationIncl)
  gaugeIncl_representsMultiplication : WeightedPuncturedPlane.RepresentsMultiplication O.inclGauge (fun _ => deformationGaugeIncl)
  deformationOperator_representsFirstOrderOperator : WeightedPuncturedPlane.RepresentsFirstOrderOperator O.deformationOperator symbol (D.modelCoefficient s)
  formalAdjoint_representsFirstOrderOperator : WeightedPuncturedPlane.RepresentsFirstOrderOperator O.deformationAdjoint (fun i => -symbolAdjoint i) (adjointZerothOrderTerm symbolAdjoint fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (D.modelCoefficient s z))
  inner_deformationOperator_eq_inner_formalAdjoint : ∀ u v, sW.innerForm 0 (O.deformationOperator u) v = 𝒮.configScale.innerForm 0 u (O.deformationAdjoint v)
  conjugatedOperator_representsFirstOrderOperator : WeightedPuncturedPlane.RepresentsFirstOrderOperator O.deformationOp symbol (D.conjugatedZerothOrderPart s)
  deformationParametrix_representsFirstOrderOperator : WeightedPuncturedPlane.RepresentsFirstOrderOperator O.deformationParametrix (fun i => -symbolAdjoint i) (adjointZerothOrderTerm symbolAdjoint fun z => ContinuousLinearMap.adjoint (𝕜 := ℝ) (D.conjugatedZerothOrderPart s z))
  inner_conjugatedOperator_eq_inner_conjugatedAdjoint : ∀ u v, sW.innerForm 0 (O.deformationOp u) v = 𝒮.configScale.innerForm 0 u (O.deformationParametrix v)
  fieldPairingScale_representsMultiplication : WeightedPuncturedPlane.RepresentsMultiplication O.fieldSecondOrderOp (D.fieldPairingScale s)
  deformationPairingScale_representsMultiplication : WeightedPuncturedPlane.RepresentsMultiplication O.deformationSecondOrderOp (D.equationPairingScale s)
  gaugePairingScale_representsMultiplication : WeightedPuncturedPlane.RepresentsMultiplication O.gaugeSecondOrderOp (fun z => D.weightedPairingRatio s z • (1 : GaugeAlgebra →L[ℝ] GaugeAlgebra))
  couplingScale_representsMultiplication : WeightedPuncturedPlane.RepresentsMultiplication O.gaugeScalar (fun _ => InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling)
  fieldPairingScale_isSymmetric : ∀ u v, 𝒮.configScale.innerForm 0 (O.fieldSecondOrderOp u) v = 𝒮.configScale.innerForm 0 u (O.fieldSecondOrderOp v)
  deformationPairingScale_isSymmetric : ∀ u v, sW.innerForm 0 (O.deformationSecondOrderOp u) v = sW.innerForm 0 u (O.deformationSecondOrderOp v)
  actionCoeff_eq_zero_of_norm_lt_half : ∀ z ∈ originComplement, ‖z‖ < 1 / 2 → O.pointwiseGaugeToEquation z = 0
  equationDeriv_infinitesimalAction_apply : ∀ γ : rapidEquivariantSubmodule gaugeNegationSymmetry, ∀ z ∈ originComplement, (𝒮.equationDeriv s 0 (𝒮.infinitesimalAction s 0 (0, γ))).1 z = O.pointwiseGaugeToEquation z (γ.1 z)
  scaledAdjointActionCoeff_representsMultiplication : WeightedPuncturedPlane.RepresentsMultiplication O.equationToGauge (fun z => -(InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ∘L ContinuousLinearMap.adjoint (𝕜 := ℝ) (O.pointwiseGaugeToEquation z)))
  configScale_isStandard : IsStandardScale 𝒮.configScale
  equationScale_isStandard : IsStandardScale 𝒮.equationScale
  sliceScale_isStandard : IsStandardScale 𝒮.sliceScale
end SecondOrderBlockOperators

section
variable [Fact StandardScaleOperatorBounds] [Fact WeightOperatorProperties] [Fact CodiffAdjointInfinitesimalAction] [Fact ScaleFunctionsProperties] [Fact FieldComponentProperties]
variable {D : CouplingPath} (hD : D.IsAdmissible) {𝒮 : D.GaugeSliceSystem} (h𝒮 : D.IsConcreteRealization 𝒮) {s : ℝ} {sW : InnerProductScale (rapidEquivariantSubmodule deformationNegationSymmetry)}
  {O : SecondOrderBlockOperators D 𝒮 s sW} (hO : O.IsAdmissible)

theorem rapidEquivariantSubmodule_ext {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : W →L[ℝ] W} (t : InnerProductScale (rapidEquivariantSubmodule σ)) (ht : IsStandardScale t) {u v : rapidEquivariantSubmodule σ} (h : ∀ z ∈ originComplement, u.1 z = v.1 z) : u = v :=
  ((Fact.out : StandardScaleOperatorBounds) W σ t ht W σ t ht).1 u v h

theorem differentiableAt_rapidEquivariantSubmodule {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {σ : W →L[ℝ] W} (u : rapidEquivariantSubmodule σ)
    {z : ℂ} (hz : z ∈ originComplement) : DifferentiableAt ℝ u.1 z := differentiableAt_of_contDiffOn_puncturedPlane (u.2.1 0).contDiffOn hz

include hD hO in
theorem deformationOp_fieldSecondOrderOp (u : rapidEquivariantSubmodule fieldNegationSymmetry) : O.deformationOp (O.fieldSecondOrderOp u) = O.deformationSecondOrderOp (O.deformationOperator u) := rapidEquivariantSubmodule_ext sW hO.deformationScale_isStandard fun z hz => by
  have hL := ((Fact.out : WeightOperatorProperties) D hD s).2.2 z hz
  rw [hO.conjugatedOperator_representsFirstOrderOperator _ z hz, hO.deformationPairingScale_representsMultiplication _ z hz, hO.deformationOperator_representsFirstOrderOperator _ z hz, map_smul,
    firstOrderOperator_congr_of_eventuallyEq symbol (D.conjugatedZerothOrderPart s) (g := fun x => D.fieldPairingScale s x (u.1 x))
      (Filter.eventually_of_mem (isOpen_puncturedPlane.mem_nhds hz) fun x hx => hO.fieldPairingScale_representsMultiplication u x hx),
    hL.2.2.2.2.2.2.2 u.1 (differentiableAt_rapidEquivariantSubmodule u hz)]

include hD hO in
theorem fieldSecondOrderOp_deformationParametrix (w : rapidEquivariantSubmodule deformationNegationSymmetry) : O.fieldSecondOrderOp (O.deformationParametrix w) = O.deformationAdjoint (O.deformationSecondOrderOp w) := innerProductScale_ext_inner_left 𝒮.configScale fun v => by
  rw [← hO.fieldPairingScale_isSymmetric, ← hO.inner_conjugatedOperator_eq_inner_conjugatedAdjoint, deformationOp_fieldSecondOrderOp hD hO, hO.deformationPairingScale_isSymmetric, hO.inner_deformationOperator_eq_inner_formalAdjoint]

theorem projGauge_deformationOperator (hO : O.IsAdmissible) (u : rapidEquivariantSubmodule fieldNegationSymmetry) : O.projGauge (O.deformationOperator u) = 𝒮.gaugeFixing s 0 u := by
  simp [SecondOrderBlockOperators.deformationOperator, hO.deformationScale_split.proj_right_incl_left, hO.deformationScale_split.proj_right_incl_right]
theorem projEquation_deformationOperator (hO : O.IsAdmissible) (u : rapidEquivariantSubmodule fieldNegationSymmetry) : O.projEquation (O.deformationOperator u) = 𝒮.equationDeriv s 0 u := by
  simp [SecondOrderBlockOperators.deformationOperator, hO.deformationScale_split.proj_left_incl_left, hO.deformationScale_split.proj_left_incl_right]

include hD h𝒮 hO in
theorem deformationAdjoint_inclGauge_gaugeSecondOrderOp (γ : rapidEquivariantSubmodule gaugeNegationSymmetry) : O.deformationAdjoint (O.inclGauge (O.gaugeSecondOrderOp γ)) = -O.fieldSecondOrderOp (O.scaledInfinitesimalAction γ) := innerProductScale_ext_inner_left 𝒮.configScale fun u => by
  have h := (Fact.out : CodiffAdjointInfinitesimalAction) D hD 𝒮 h𝒮 s u γ (O.gaugeSecondOrderOp γ) (O.gaugeScalar γ) (O.fieldSecondOrderOp (O.scaledInfinitesimalAction γ))
    (fun z hz => by rw [hO.gaugePairingScale_representsMultiplication γ z hz]; simp) (fun z hz => hO.couplingScale_representsMultiplication γ z hz)
    (fun z hz => hO.fieldPairingScale_representsMultiplication _ z hz)
  rw [← hO.inner_deformationOperator_eq_inner_formalAdjoint, sW.inner_symm, hO.deformationScale_split.isOrderZeroWithAdjoint_right.inner_apply_eq_inner_adjoint, projGauge_deformationOperator hO, 𝒮.sliceScale.inner_symm, h, map_neg]

include hD hO in
theorem deformationSecondOrderOp_inclGauge (γ : rapidEquivariantSubmodule gaugeNegationSymmetry) : O.deformationSecondOrderOp (O.inclGauge γ) = O.inclGauge (O.gaugeSecondOrderOp γ) := rapidEquivariantSubmodule_ext sW hO.deformationScale_isStandard fun z hz => by
  have hL := ((Fact.out : WeightOperatorProperties) D hD s).2.2 z hz
  have h6 := congrArg (fun L : GaugeAlgebra →L[ℝ] DeformationTarget => L (γ.1 z)) hL.2.2.2.2.2.1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply] at h6
  rw [hO.deformationPairingScale_representsMultiplication _ z hz, hO.gaugeIncl_representsMultiplication _ z hz, hO.gaugeIncl_representsMultiplication _ z hz, hO.gaugePairingScale_representsMultiplication _ z hz, h6]
  simp

include hD hO in
theorem fieldSecondOrderOp_injective {a b : rapidEquivariantSubmodule fieldNegationSymmetry} (h : O.fieldSecondOrderOp a = O.fieldSecondOrderOp b) : a = b := rapidEquivariantSubmodule_ext 𝒮.configScale hO.configScale_isStandard fun z hz => by
  have := congrArg (fun u : rapidEquivariantSubmodule fieldNegationSymmetry => u.1 z) h
  simp only [hO.fieldPairingScale_representsMultiplication _ z hz] at this
  exact (((Fact.out : WeightOperatorProperties) D hD s).2.2 z hz).2.2.2.2.1 this

include hD h𝒮 hO in
theorem deformationParametrix_inclGauge (γ : rapidEquivariantSubmodule gaugeNegationSymmetry) : O.deformationParametrix (O.inclGauge γ) = -O.scaledInfinitesimalAction γ :=
  fieldSecondOrderOp_injective hD hO (by rw [fieldSecondOrderOp_deformationParametrix hD hO, deformationSecondOrderOp_inclGauge hD hO, deformationAdjoint_inclGauge_gaugeSecondOrderOp hD h𝒮 hO, map_neg])

include hD h𝒮 hO in
theorem projEquation_deformationOperator_parametrix_inclGauge (γ : rapidEquivariantSubmodule gaugeNegationSymmetry) : O.projEquation (O.deformationOperator (O.deformationParametrix (O.inclGauge γ))) = -(𝒮.equationDeriv s 0 (O.scaledInfinitesimalAction γ)) := by
  rw [deformationParametrix_inclGauge hD h𝒮 hO, map_neg, map_neg, projEquation_deformationOperator hO]

include hD h𝒮 hO in
theorem projGauge_deformationOperator_parametrix_inclGauge (γ : rapidEquivariantSubmodule gaugeNegationSymmetry) : O.projGauge (O.deformationOperator (O.deformationParametrix (O.inclGauge γ))) = -(𝒮.gaugeFixing s 0 (O.scaledInfinitesimalAction γ)) := by
  rw [deformationParametrix_inclGauge hD h𝒮 hO, map_neg, map_neg, projGauge_deformationOperator hO]

theorem equationDeriv_scaledInfinitesimalAction_apply (hO : O.IsAdmissible) (γ : rapidEquivariantSubmodule gaugeNegationSymmetry) {z : ℂ} (hz : z ∈ originComplement) :
    (𝒮.equationDeriv s 0 (O.scaledInfinitesimalAction γ)).1 z = O.pointwiseGaugeToEquation z (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (γ.1 z)) := by
  rw [← hO.couplingScale_representsMultiplication γ z hz]
  exact hO.equationDeriv_infinitesimalAction_apply (O.gaugeScalar γ) z hz

theorem inner_gaugeBlock_deformationOp_comp_adjoint (hO : O.IsAdmissible) (y : rapidEquivariantSubmodule equationNegationSymmetry) (γ : rapidEquivariantSubmodule gaugeNegationSymmetry) :
    𝒮.sliceScale.innerForm 0 (O.projGauge (O.deformationOp (O.deformationAdjoint (O.inclEquation y)))) γ = 𝒮.equationScale.innerForm 0 y (O.projEquation (O.deformationOperator (O.deformationParametrix (O.inclGauge γ)))) := by
  rw [𝒮.sliceScale.inner_symm, ← hO.deformationScale_split.isOrderZeroWithAdjoint_right.inner_apply_eq_inner_adjoint, sW.inner_symm, hO.inner_conjugatedOperator_eq_inner_conjugatedAdjoint, 𝒮.configScale.inner_symm, ← hO.inner_deformationOperator_eq_inner_formalAdjoint, sW.inner_symm, hO.deformationScale_split.isOrderZeroWithAdjoint_left.inner_apply_eq_inner_adjoint]

theorem inner_gaugeBlock_deformationOperator_comp_parametrix (hO : O.IsAdmissible) (y : rapidEquivariantSubmodule equationNegationSymmetry) (γ : rapidEquivariantSubmodule gaugeNegationSymmetry) :
    𝒮.sliceScale.innerForm 0 (O.projGauge (O.deformationOperator (O.deformationParametrix (O.inclEquation y)))) γ = 𝒮.equationScale.innerForm 0 y (O.projEquation (O.deformationOp (O.deformationAdjoint (O.inclGauge γ)))) := by
  rw [𝒮.sliceScale.inner_symm, ← hO.deformationScale_split.isOrderZeroWithAdjoint_right.inner_apply_eq_inner_adjoint, sW.inner_symm, hO.inner_deformationOperator_eq_inner_formalAdjoint, 𝒮.configScale.inner_symm, ← hO.inner_conjugatedOperator_eq_inner_conjugatedAdjoint, sW.inner_symm, hO.deformationScale_split.isOrderZeroWithAdjoint_left.inner_apply_eq_inner_adjoint]

theorem inner_eq_inner_equationToGauge_of_pointwise (hO : O.IsAdmissible) (F : rapidEquivariantSubmodule gaugeNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule equationNegationSymmetry)
    (hF : ∀ γ : rapidEquivariantSubmodule gaugeNegationSymmetry, ∀ z ∈ originComplement, (F γ).1 z = -O.pointwiseGaugeToEquation z (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (γ.1 z))) (y : rapidEquivariantSubmodule equationNegationSymmetry) (γ : rapidEquivariantSubmodule gaugeNegationSymmetry) :
    𝒮.equationScale.innerForm 0 y (F γ) = 𝒮.sliceScale.innerForm 0 (O.equationToGauge y) γ := by
  rw [hO.equationScale_isStandard.inner_zero_eq_integral, hO.sliceScale_isStandard.inner_zero_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero] with z hz
  rw [hF γ z hz, hO.scaledAdjointActionCoeff_representsMultiplication y z hz]
  simp only [inner_neg_right, inner_neg_left, ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
    InfinitesimalGaugeAlgebra.inner_couplingScale, ContinuousLinearMap.adjoint_inner_left, neg_div]

theorem eq_equationToGauge_of_inner_eq (hO : O.IsAdmissible) (X : rapidEquivariantSubmodule equationNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule gaugeNegationSymmetry) (F : rapidEquivariantSubmodule gaugeNegationSymmetry →ₗ[ℝ] rapidEquivariantSubmodule equationNegationSymmetry)
    (hF : ∀ γ : rapidEquivariantSubmodule gaugeNegationSymmetry, ∀ z ∈ originComplement, (F γ).1 z = -O.pointwiseGaugeToEquation z (InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (γ.1 z)))
    (hX : ∀ y γ, 𝒮.sliceScale.innerForm 0 (X y) γ = 𝒮.equationScale.innerForm 0 y (F γ)) : X = O.equationToGauge :=
  LinearMap.ext fun y => innerProductScale_ext_inner_right 𝒮.sliceScale fun γ => by rw [hX, inner_eq_inner_equationToGauge_of_pointwise hO F hF]

include hD h𝒮 hO in
theorem gaugeBlock_deformationOp_comp_adjoint_eq_equationToGauge : O.projGauge ∘ₗ O.deformationOp ∘ₗ O.deformationAdjoint ∘ₗ O.inclEquation = O.equationToGauge :=
  eq_equationToGauge_of_inner_eq hO _ (O.projEquation ∘ₗ O.deformationOperator ∘ₗ O.deformationParametrix ∘ₗ O.inclGauge) (fun γ z hz => by
      simp only [LinearMap.comp_apply]
      rw [projEquation_deformationOperator_parametrix_inclGauge hD h𝒮 hO, Submodule.coe_neg, Pi.neg_apply, equationDeriv_scaledInfinitesimalAction_apply hO γ hz])
    (fun y γ => inner_gaugeBlock_deformationOp_comp_adjoint hO y γ)

end

end DeformationBlockOperators
end MonopoleEquations
