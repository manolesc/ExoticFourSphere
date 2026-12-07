import MonopoleEquations.WeightedAnalysis.WeightedQuadraticFormBounds
import MonopoleEquations.WeightedAnalysis.NormalizedFieldEquations
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
open WeightedQuadraticForm

theorem quadraticTermForm_of_referenceEquations [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact WeightProperties] [Fact ScaledDerivBoundedCalculus] [Fact FieldComponentProperties] [Fact FrameChangeActionProperties]
    (hE : ∀ D : CouplingPath, D.IsAdmissible → (∀ p, IsScaledDerivBoundedFamily p fun s z => D.equationNormalization s z (fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z)) ∧ ∀ s, ∀ z ∈ originComplement,
      D.equationNormalization s z (fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z) = equationNegationSymmetry (D.equationNormalization s (-z) (fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (-z))) ∧
      (‖z‖ < 1 / 2 ∨ 1 < ‖z‖ → fieldEquations D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) z = 0)) : QuadraticTermForm := by
  intro D hD
  obtain ⟨h1, h2⟩ := hE D hD
  exact ⟨weightedQuadraticBilinear D, weightedGaugeFixingBilinear D, isScaledDerivBoundedFamily_weightedQuadraticBilinear D hD, isScaledDerivBoundedFamily_weightedGaugeFixingBilinear D hD, h1, fun s z hz =>
    ⟨fun u v => ⟨weightedQuadraticBilinear_apply D s z u v, weightedGaugeFixingBilinear_apply D s z u v, weightedQuadraticBilinear_fieldNegationSymmetry D hD s z u v, weightedGaugeFixingBilinear_fieldNegationSymmetry D hD s z u v⟩,
      (h2 s z hz).1, (h2 s z hz).2⟩⟩

theorem quadraticTermForm_holds [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact WeightProperties] [Fact ScaledDerivBoundedCalculus] [Fact FieldComponentProperties] [Fact FrameChangeActionProperties] [Fact SeedReferenceProperties]
    [Fact InterpolatedMetricFamilyProperties] [Fact FieldEquationsCoordFormulas] [Fact ConformalCoordChangeCovariance] : QuadraticTermForm := quadraticTermForm_of_referenceEquations fun D hD => normalizedFieldEquations_bounded_symm_zero_off_annulus D hD

instance instFactQuadraticTermForm
    [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact WeightProperties] [Fact ScaledDerivBoundedCalculus] [Fact FieldComponentProperties] [Fact FrameChangeActionProperties] [Fact SeedReferenceProperties]
    [Fact InterpolatedMetricFamilyProperties] [Fact FieldEquationsCoordFormulas] [Fact ConformalCoordChangeCovariance] : Fact QuadraticTermForm := ⟨quadraticTermForm_holds⟩

end MonopoleEquations
