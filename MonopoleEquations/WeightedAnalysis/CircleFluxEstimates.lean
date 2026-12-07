import MonopoleEquations.WeightedAnalysis.ConcreteRealization
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath
namespace ModelDeformationComplex
def equationRep (ξ : GaugeAlgebra) : EquationSpace →L[ℝ] EquationSpace := mkEquationCLM (fun k => InfinitesimalGaugeAlgebra.bracket ξ ∘L equationComponent k) (infinitesimalRepresentation ξ ∘L equationSpinorComponent)
def polarPoint (r θ : ℝ) : ℂ := r * Complex.exp (θ * Complex.I)
namespace CouplingPath
variable (D : CouplingPath)
def fieldPairingScale (s : ℝ) (z : ℂ) : FieldSpace →L[ℝ] FieldSpace := fieldDiagonal (D.weightedPairingRatio s z) (D.pairingRatio s z) (D.pairingRatio s z)
def equationPairingScale (s : ℝ) (z : ℂ) : DeformationTarget →L[ℝ] DeformationTarget := D.weightedPairingRatio s z • deformationGaugeIncl ∘L deformationGaugeProj + deformationEquationIncl ∘L equationDiagonal (D.weightedPairingRatio s z) (D.pairingRatio s z) (D.pairingRatio s z) ∘L deformationEquationProj
def NoFluxSmallCircles (s : ℝ) (ζ : ℂ → GaugeAlgebra) : Prop := ∀ r ∈ Ioo (0 : ℝ) (1 / 2), ∀ p ∈ D.gaugeAlgebraLimitSubspace,
  ∫ θ in (0 : ℝ)..Real.pi, (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) * couplingWeightedInner D.couplings (fderiv ℝ ζ (polarPoint r θ) (polarPoint r θ)) (D.gaugeAlgebraAngularTransport p (polarPoint r θ)) = 0
end CouplingPath
end ModelDeformationComplex

def ExistsRadialFluxWeight : Prop := ∃ φ : ℂ → ℝ, IsWeight φ ∧ (∀ z, φ z = φ (‖z‖ : ℝ)) ∧ (∀ z, 1 / 2 ≤ ‖z‖ → φ z = 1 ∧ fderiv ℝ φ z = 0) ∧
  (∀ z ∈ originComplement, 0 ≤ fderiv ℝ φ z z ∧ fderiv ℝ φ z z ≤ φ z / 5 ∧ fderiv ℝ φ z (Complex.I * z) = 0 ∧
    fderiv ℝ φ z z = fderiv ℝ φ (‖z‖ : ℝ) (‖z‖ : ℝ)) ∧
  ∃ C, ∀ z ∈ originComplement, φ z ≤ C * doubledLengthScale z ^ (1 / 5 : ℝ)
def EvenPolarIntegral : Prop := ∀ f : ℂ → ℝ, ContinuousOn f originComplement → (∀ z, f (-z) = f z) → ∀ R > (0 : ℝ),
  IntegrableOn f (Metric.ball 0 R) → IntegrableOn (fun r => r * ∫ θ in (0 : ℝ)..Real.pi, f (polarPoint r θ)) (Ioo 0 R) ∧
    ContinuousOn (fun r => ∫ θ in (0 : ℝ)..Real.pi, f (polarPoint r θ)) (Ioi 0) ∧
    ∫ z in Metric.ball 0 R, f z = 2 * ∫ r in Ioo 0 R, r * ∫ θ in (0 : ℝ)..Real.pi, f (polarPoint r θ)
def NoFluxOfOrthogonal : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ s (ζ : ℂ → GaugeAlgebra), (∀ z ∈ originComplement, ζ z = gaugeNegationSymmetry (ζ (-z))) →
  IsRapidlyDecaying (fun z => (√(coshWeight z) * doubledLengthScale z ^ (1 / 10 : ℝ)) • ζ z) →
  (∀ z ∈ originComplement, gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ) z = 0) →
  (∀ p ∈ D.gaugeAlgebraLimitSubspace, ∫ z, couplingWeightedInner D.couplings (gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) fun x => diskCutoff x • D.gaugeAlgebraAngularTransport p x) z) (ζ z) *
    (D.warpedMetricAt s).volumeDensity z = 0) → D.NoFluxSmallCircles s ζ
def CircleFluxInequality : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ s (ζ : ℂ → GaugeAlgebra), ContDiffOn ℝ ∞ ζ originComplement → (∀ z ∈ originComplement, ζ z = gaugeNegationSymmetry (ζ (-z))) → D.NoFluxSmallCircles s ζ →
  ∀ r ∈ Ioo (0 : ℝ) (1 / 2),
    |∫ θ in (0 : ℝ)..Real.pi, (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) * couplingWeightedInner D.couplings (fderiv ℝ ζ (polarPoint r θ) (polarPoint r θ)) (ζ (polarPoint r θ))| ≤
      37 / 10 * ∫ θ in (0 : ℝ)..Real.pi, (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) * r ^ 2 *
        (couplingWeightedInner D.couplings (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ)) (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ)) +
          couplingWeightedInner D.couplings (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ)) (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ)))
def LinearizationAlongGaugeOrbit : Prop := ∀ (m : WarpedMetric) (U : Set ℂ), m.IsSmoothPositiveOn U → ∀ (t₀ t' : ℝ) (c : ℂ → FieldSpace) (ξ : ℂ → GaugeAlgebra), ContDiffOn ℝ ∞ c U →
  ContDiffOn ℝ ∞ ξ U → ContDiffOn ℝ ∞ (planarInfinitesimalGaugeAction m c ξ) U ∧
    ∀ z ∈ U, linearizedEquations (doubletCouplings t₀ t') m c (planarInfinitesimalGaugeAction m c ξ) z = equationRep (ξ z) (fieldEquations (doubletCouplings t₀ t') m c z)
def WeightOperatorProperties : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ s, IsScaledDerivBounded (-2) (D.fieldPairingScale s) ∧ IsScaledDerivBounded (-2) (D.equationPairingScale s) ∧ ∀ z ∈ originComplement,
  D.fieldPairingScale s z ∘L fieldNegationSymmetry = fieldNegationSymmetry ∘L D.fieldPairingScale s (-z) ∧ D.equationPairingScale s z ∘L deformationNegationSymmetry = deformationNegationSymmetry ∘L D.equationPairingScale s (-z) ∧ IsAdjointPair (D.fieldPairingScale s z) (D.fieldPairingScale s z) ∧
  IsAdjointPair (D.equationPairingScale s z) (D.equationPairingScale s z) ∧ Function.Injective (D.fieldPairingScale s z) ∧ D.equationPairingScale s z ∘L deformationGaugeIncl = D.weightedPairingRatio s z • deformationGaugeIncl ∧
  (1 / 2 ≤ ‖z‖ → D.equationPairingScale s z = D.weightedPairingRatio s z • (1 : DeformationTarget →L[ℝ] DeformationTarget)) ∧
  ∀ u : ℂ → FieldSpace, DifferentiableAt ℝ u z →
    firstOrderOperator symbol (D.conjugatedZerothOrderPart s) (fun x => D.fieldPairingScale s x (u x)) z = D.equationPairingScale s z (firstOrderOperator symbol (D.modelCoefficient s) u z)
def CodiffAdjointInfinitesimalAction : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 →
  ∀ s (u : rapidEquivariantSubmodule fieldNegationSymmetry) (γ γN γS : rapidEquivariantSubmodule gaugeNegationSymmetry) (w : rapidEquivariantSubmodule fieldNegationSymmetry),
  (∀ z ∈ originComplement, γN.1 z = D.weightedPairingRatio s z • γ.1 z) → (∀ z ∈ originComplement, γS.1 z = InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling (γ.1 z)) →
  (∀ z ∈ originComplement, w.1 z = D.fieldPairingScale s z ((𝒮.infinitesimalAction s 0 (0, γS)).1 z)) →
  𝒮.sliceScale.innerForm 0 (𝒮.gaugeFixing s 0 u) γN = -𝒮.configScale.innerForm 0 u w
def LinearizationCompActionIsMultiplication : Prop := ∀ D : CouplingPath, CouplingPath.IsAdmissible D → ∀ 𝒮 : CouplingPath.GaugeSliceSystem D, CouplingPath.IsConcreteRealization D 𝒮 →
  ∀ s, ∃ k : ℂ → GaugeAlgebra →L[ℝ] EquationSpace, IsRapidlyDecaying k ∧ (∀ z ∈ originComplement, ‖z‖ < 1 / 2 → k z = 0) ∧
  (∀ z ∈ originComplement, k z ∘L gaugeNegationSymmetry = equationNegationSymmetry ∘L k (-z)) ∧ ∀ γ : rapidEquivariantSubmodule gaugeNegationSymmetry, ∀ z ∈ originComplement, (𝒮.equationDeriv s 0 (𝒮.infinitesimalAction s 0 (0, γ))).1 z = k z (γ.1 z)
end MonopoleEquations
