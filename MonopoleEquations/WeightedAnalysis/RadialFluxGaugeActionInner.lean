import MonopoleEquations.WeightedAnalysis.RadialFluxReferenceConfiguration
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace RadialFluxEstimates
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

def couplingWeightedNormSq (t : GaugeFactor 2 2 → ℝ) (v : ℂ → FieldSpace) (z : ℂ) : ℝ :=
  ∑ i, couplingWeightedInner t ((v z).fst i) ((v z).fst i) + 2 * ⟪(v z).snd, (v z).snd⟫

theorem adjointCovDeriv_smul (m : WarpedMetric) (c : ℂ → FieldSpace) {φ : ℂ → ℝ} {ζ : ℂ → GaugeAlgebra} {z : ℂ} (hφ : DifferentiableAt ℝ φ z)
    (hζ : DifferentiableAt ℝ ζ z) :
    adjointCovDerivRe m c (fun x => φ x • ζ x) z = φ z • adjointCovDerivRe m c ζ z + derivAlongReal φ z • ζ z ∧
    adjointCovDerivIm m c (fun x => φ x • ζ x) z = φ z • adjointCovDerivIm m c ζ z + derivAlongImag φ z • ζ z := by
  unfold adjointCovDerivRe adjointCovDerivIm derivAlongReal derivAlongImag
  rw [fderiv_smul_apply hφ hζ, fderiv_smul_apply hφ hζ, map_smul, map_smul, smul_add, smul_add]
  constructor <;> abel

theorem inner_infinitesimalGaugeAction_smul_mul_volumeDensity [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] [Fact LinearizationCoordFormulas] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ)
    {ζ : ℂ → GaugeAlgebra} {φ : ℂ → ℝ} {z : ℂ} (hz : z ∈ originComplement) (hζ : DifferentiableAt ℝ ζ z)
    (hφ : DifferentiableAt ℝ φ z) :
    (∑ i, couplingWeightedInner D.couplings ((planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z).fst i) ((planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) (fun x => φ x • ζ x) z).fst i) +
      2 * ⟪(planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z).snd, (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) (fun x => φ x • ζ x) z).snd⟫) * (D.warpedMetricAt s).volumeDensity z =
    φ z * couplingWeightedNormSq D.couplings (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ) z * (D.warpedMetricAt s).volumeDensity z +
      (D.warpedMetricAt s).fiberWarpProduct z * (derivAlongReal φ z * couplingWeightedInner D.couplings (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) (ζ z) +
        derivAlongImag φ z * couplingWeightedInner D.couplings (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) (ζ z)) := by
  have h1 := infinitesimalGaugeAction_eq_mkField hD s hz hζ
  have h2 := infinitesimalGaugeAction_eq_mkField hD s hz (ξ := fun x => φ x • ζ x) (hφ.smul hζ)
  obtain ⟨e3, e4⟩ := adjointCovDeriv_smul (D.warpedMetricAt s) (D.referenceConfigurationAt s) hφ hζ
  simp only [couplingWeightedNormSq]
  rw [h1, h2, e3, e4]
  simp only [Fin.sum_univ_four, mkField_fst, mkField_snd, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_succ, couplingWeightedInner_neg_left, couplingWeightedInner_neg_right, neg_neg,
    couplingWeightedInner_smul_left, couplingWeightedInner_smul_right, couplingWeightedInner_add_right, map_smul, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    real_inner_smul_right]
  rw [volumeDensity_eq_exp_mul_fiberWarpProduct]
  have hE : Real.exp (-(D.warpedMetricAt s).logConformalFactor z) * Real.exp (-(D.warpedMetricAt s).logConformalFactor z) * Real.exp (2 * (D.warpedMetricAt s).logConformalFactor z) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero
  linear_combination ((D.warpedMetricAt s).fiberWarpProduct z * (derivAlongReal φ z * couplingWeightedInner D.couplings (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) (ζ z) +
        derivAlongImag φ z * couplingWeightedInner D.couplings (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) (ζ z))) * hE

theorem one_and_I_eq_smul_add_smul_I_mul {z : ℂ} (hz : z ≠ 0) :
    (1 : ℂ) = (z.re / ‖z‖ ^ 2) • z + (-(z.im / ‖z‖ ^ 2)) • (Complex.I * z) ∧
    Complex.I = (z.im / ‖z‖ ^ 2) • z + (z.re / ‖z‖ ^ 2) • (Complex.I * z) := by
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hp : 0 < ‖z‖ ^ 2 := by positivity
  constructor <;> apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
    smul_eq_mul] <;> field_simp <;> nlinarith [hn]

theorem eq_re_smul_one_add_im_smul_I (z : ℂ) : z = z.re • (1 : ℂ) + z.im • Complex.I := by
  apply Complex.ext <;> simp

theorem derivAlong_inner_eq_fderiv_self_of_fderiv_I_mul_eq_zero (t : GaugeFactor 2 2 → ℝ) (W : ℝ) {φ : ℂ → ℝ} {ζ : ℂ → GaugeAlgebra} (A B : GaugeAlgebra) {z : ℂ} (hz : z ≠ 0)
    (hφI : fderiv ℝ φ z (Complex.I * z) = 0) :
    W * (derivAlongReal φ z * couplingWeightedInner t (derivAlongReal ζ z + InfinitesimalGaugeAlgebra.bracket A (ζ z)) (ζ z) + derivAlongImag φ z * couplingWeightedInner t (derivAlongImag ζ z + InfinitesimalGaugeAlgebra.bracket B (ζ z)) (ζ z)) =
    W * (fderiv ℝ φ z z / ‖z‖ ^ 2) * couplingWeightedInner t (fderiv ℝ ζ z z) (ζ z) := by
  obtain ⟨e1, e2⟩ := one_and_I_eq_smul_add_smul_I_mul hz
  have f1 := congrArg (fderiv ℝ φ z) e1
  have f2 := congrArg (fderiv ℝ φ z) e2
  have f3 := congrArg (fderiv ℝ ζ z) (eq_re_smul_one_add_im_smul_I z)
  simp only [map_add, map_smul, hφI, smul_zero, add_zero, smul_eq_mul] at f1 f2 f3
  unfold derivAlongReal derivAlongImag
  rw [f1, f2, f3, couplingWeightedInner_add_left, couplingWeightedInner_add_left, couplingWeightedInner_bracket_self, couplingWeightedInner_bracket_self, couplingWeightedInner_add_left, couplingWeightedInner_smul_left,
    couplingWeightedInner_smul_left]
  ring

end RadialFluxEstimates
end MonopoleEquations
