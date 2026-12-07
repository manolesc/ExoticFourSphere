import MonopoleEquations.WeightedAnalysis.RadialFluxGaugeActionInner
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace RadialFluxEstimates
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

def weightedGradientDensity (D : CouplingPath) (s : ℝ) (φ : ℂ → ℝ) (ζ : ℂ → GaugeAlgebra) (z : ℂ) : ℝ :=
  φ z * (D.warpedMetricAt s).fiberWarpProduct z * (couplingWeightedInner D.couplings (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) +
    couplingWeightedInner D.couplings (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z))

def radialFluxDensity (D : CouplingPath) (s : ℝ) (φ : ℂ → ℝ) (ζ : ℂ → GaugeAlgebra) (z : ℂ) : ℝ :=
  (D.warpedMetricAt s).fiberWarpProduct z * (fderiv ℝ φ z z / ‖z‖ ^ 2) * couplingWeightedInner D.couplings (fderiv ℝ ζ z z) (ζ z)

theorem neg_mem_puncturedPlane {z : ℂ} (hz : z ∈ originComplement) : -z ∈ originComplement := by
  simp only [originComplement, mem_compl_iff, mem_singleton_iff, neg_eq_zero] at hz ⊢; exact hz

theorem fiberWarpProduct_neg_and_logConformalFactor_neg [Fact WeightProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) :
    (D.warpedMetricAt s).fiberWarpProduct (-z) = (D.warpedMetricAt s).fiberWarpProduct z ∧ (D.warpedMetricAt s).logConformalFactor (-z) = (D.warpedMetricAt s).logConformalFactor z := by
  obtain ⟨-, -, -, -, -, -, hDD⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsym⟩ := hDD D hD
  obtain ⟨-, -, -, -, -, -, -, -, h1, h2, h3, -⟩ := hsym s z
  exact ⟨by simp only [WarpedMetric.fiberWarpProduct, h2, h3], h1⟩

theorem potentialRe_neg_and_potentialIm_neg [Fact WeightProperties] [Fact SeedReferenceProperties] [Fact FieldComponentProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) {z : ℂ} (hz : z ∈ originComplement) :
    potentialRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) (-z) = -gaugeNegationSymmetry (potentialRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) z) ∧
    potentialIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) (-z) = -gaugeNegationSymmetry (potentialIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) z) := by
  have h := referenceConfigurationAt_eq_fieldSymmetryAction_neg hD s (-z) (neg_mem_puncturedPlane hz)
  rw [neg_neg] at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hσX, -⟩ := (Fact.out : FieldComponentProperties)
  have hσ := (fiberWarpProduct_neg_and_logConformalFactor_neg hD s z).2
  unfold potentialRe potentialIm
  rw [h, show fieldSymmetryAction negationLift = fieldNegationSymmetry from rfl, hσX, hσ]
  refine ⟨?_, ?_⟩
  · change Real.exp _ • (-gaugeNegationSymmetry ((D.referenceConfigurationAt s z).fst 0)) = _; rw [map_smul, smul_neg]
  · change Real.exp _ • (-gaugeNegationSymmetry ((D.referenceConfigurationAt s z).fst 2)) = _; rw [map_smul, smul_neg]

theorem fderiv_neg_eq_gaugeNegationSymmetry_fderiv {ζ : ℂ → GaugeAlgebra} (h1 : ∀ z ∈ originComplement, ζ z = gaugeNegationSymmetry (ζ (-z))) (hζ : ContDiffOn ℝ ∞ ζ originComplement) {z : ℂ}
    (hz : z ∈ originComplement) (v : ℂ) : fderiv ℝ ζ (-z) v = gaugeNegationSymmetry (fderiv ℝ ζ z (-v)) := by
  have hd : HasFDerivAt (fun w => gaugeNegationSymmetry (ζ (-w)))
      (gaugeNegationSymmetry.comp ((fderiv ℝ ζ z).comp (-ContinuousLinearMap.id ℝ ℂ))) (-z) := by
    have h1 : HasFDerivAt ζ (fderiv ℝ ζ z) (-(-z)) := by
      rw [neg_neg]; exact (differentiableAt_of_contDiffOn_of_isOpen hζ isOpen_puncturedPlane hz).hasFDerivAt
    exact gaugeNegationSymmetry.hasFDerivAt.comp (-z) (h1.comp (-z) (hasFDerivAt_id (-z)).neg)
  have heq : ζ =ᶠ[𝓝 (-z)] fun w => gaugeNegationSymmetry (ζ (-w)) :=
    Filter.eventually_of_mem (isOpen_puncturedPlane.mem_nhds (neg_mem_puncturedPlane hz)) fun w hw => h1 w hw
  rw [(hd.congr_of_eventuallyEq heq).fderiv]
  simp

theorem adjointCovDerivRe_neg_and_adjointCovDerivIm_neg [Fact WeightProperties] [Fact SeedReferenceProperties] [Fact FieldComponentProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) {ζ : ℂ → GaugeAlgebra}
    (h1 : ∀ z ∈ originComplement, ζ z = gaugeNegationSymmetry (ζ (-z))) (hζ : ContDiffOn ℝ ∞ ζ originComplement) {z : ℂ} (hz : z ∈ originComplement) :
    adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (-z) = -gaugeNegationSymmetry (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) ∧
    adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (-z) = -gaugeNegationSymmetry (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) := by
  have hz' : ζ (-z) = gaugeNegationSymmetry (ζ z) := by rw [h1 (-z) (neg_mem_puncturedPlane hz), neg_neg]
  obtain ⟨a1, a2⟩ := potentialRe_neg_and_potentialIm_neg hD s hz
  unfold adjointCovDerivRe adjointCovDerivIm derivAlongReal derivAlongImag
  rw [fderiv_neg_eq_gaugeNegationSymmetry_fderiv h1 hζ hz, fderiv_neg_eq_gaugeNegationSymmetry_fderiv h1 hζ hz, a1, a2, hz']
  simp only [map_neg, map_add, gaugeNegationSymmetry_bracket, ContinuousLinearMap.neg_apply]
  constructor <;> abel

theorem weightedGradientDensity_neg [Fact WeightProperties] [Fact SeedReferenceProperties] [Fact FieldComponentProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) {ζ : ℂ → GaugeAlgebra}
    {φ : ℂ → ℝ} (hφr : ∀ z, φ z = φ (‖z‖ : ℝ)) (h1 : ∀ z ∈ originComplement, ζ z = gaugeNegationSymmetry (ζ (-z)))
    (hζ : ContDiffOn ℝ ∞ ζ originComplement) (z : ℂ) : weightedGradientDensity D s φ ζ (-z) = weightedGradientDensity D s φ ζ z := by
  by_cases hz : z ∈ originComplement
  · obtain ⟨d1, d2⟩ := adjointCovDerivRe_neg_and_adjointCovDerivIm_neg hD s h1 hζ hz
    unfold weightedGradientDensity
    rw [d1, d2, (fiberWarpProduct_neg_and_logConformalFactor_neg hD s z).1, hφr (-z), norm_neg, ← hφr z, couplingWeightedInner_neg_left, couplingWeightedInner_neg_right, neg_neg,
      couplingWeightedInner_neg_left, couplingWeightedInner_neg_right, neg_neg, couplingWeightedInner_gaugeNegationSymmetry, couplingWeightedInner_gaugeNegationSymmetry]
  · have : z = 0 := by simpa [originComplement] using hz
    rw [this, neg_zero]

theorem radialFluxDensity_neg [Fact WeightProperties] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) {ζ : ℂ → GaugeAlgebra} {φ : ℂ → ℝ}
    (hφX : ∀ z ∈ originComplement, fderiv ℝ φ z z = fderiv ℝ φ (‖z‖ : ℝ) (‖z‖ : ℝ)) (h1 : ∀ z ∈ originComplement, ζ z = gaugeNegationSymmetry (ζ (-z)))
    (hζ : ContDiffOn ℝ ∞ ζ originComplement) (z : ℂ) : radialFluxDensity D s φ ζ (-z) = radialFluxDensity D s φ ζ z := by
  by_cases hz : z ∈ originComplement
  · have hz' : ζ (-z) = gaugeNegationSymmetry (ζ z) := by rw [h1 (-z) (neg_mem_puncturedPlane hz), neg_neg]
    unfold radialFluxDensity
    rw [(fiberWarpProduct_neg_and_logConformalFactor_neg hD s z).1, hφX (-z) (neg_mem_puncturedPlane hz), norm_neg, ← hφX z hz, fderiv_neg_eq_gaugeNegationSymmetry_fderiv h1 hζ hz, neg_neg, hz',
      couplingWeightedInner_gaugeNegationSymmetry]
  · have : z = 0 := by simpa [originComplement] using hz
    rw [this, neg_zero]

end RadialFluxEstimates
end MonopoleEquations
