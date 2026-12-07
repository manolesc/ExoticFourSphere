import MonopoleEquations.WeightedAnalysis.PotentialGaugeActionDecay
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace RadialFluxEstimates
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

def energyDensity (D : CouplingPath) (s : ℝ) (φ : ℂ → ℝ) (ζ : ℂ → GaugeAlgebra) (z : ℂ) : ℝ :=
  φ z * couplingWeightedNormSq D.couplings (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ) z * (D.warpedMetricAt s).volumeDensity z

theorem continuousOn_energyDensity [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] [Fact LinearizationCoordFormulas] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ)
    {φ : ℂ → ℝ} {ζ : ℂ → GaugeAlgebra} (hφs : ContDiffOn ℝ ∞ φ originComplement) (hζ : ContDiffOn ℝ ∞ ζ originComplement) :
    ContinuousOn (energyDensity D s φ ζ) originComplement := by
  have hv := contDiffOn_infinitesimalGaugeAction hD s hζ
  have hQ : ContinuousOn (couplingWeightedNormSq D.couplings (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ)) originComplement := by
    unfold couplingWeightedNormSq
    refine (continuousOn_finset_sum _ fun i _ => (contDiffOn_couplingWeightedInner D.couplings (contDiffOn_fst_apply hv i) (contDiffOn_fst_apply hv i)).continuousOn).add
      (continuousOn_const.mul ((contDiffOn_fieldSnd_comp hv).continuousOn.inner (contDiffOn_fieldSnd_comp hv).continuousOn))
  have hvol : ContinuousOn (D.warpedMetricAt s).volumeDensity originComplement :=
    ((Real.continuous_exp.comp_continuousOn ((warpedMetricAt_isSmoothPositiveOn hD s).contDiffOn_logConformalFactor.continuousOn.const_smul (2 : ℝ))).mul
      (contDiffOn_fiberWarpProduct hD s).continuousOn)
  exact (hφs.continuousOn.mul hQ).mul hvol

theorem weightedGradientDensity_nonneg_and_le_energyDensity [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] [Fact LinearizationCoordFormulas] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ)
    {φ : ℂ → ℝ} (hφ : IsRadialFluxCutoff φ) {ζ : ℂ → GaugeAlgebra} (hζ : ContDiffOn ℝ ∞ ζ originComplement) {z : ℂ} (hz : z ∈ originComplement) :
    0 ≤ weightedGradientDensity D s φ ζ z ∧ weightedGradientDensity D s φ ζ z ≤ energyDensity D s φ ζ z := by
  have ht := couplings_pos hD
  have hφ0 := (hφ.isWeight.pos z hz).le
  have hW0 := (fiberWarpProduct_pos hD s z).le
  have hv := infinitesimalGaugeAction_eq_mkField hD s hz (differentiableAt_of_contDiffOn_of_isOpen hζ isOpen_puncturedPlane hz)
  unfold weightedGradientDensity energyDensity couplingWeightedNormSq
  rw [hv, volumeDensity_eq_exp_mul_fiberWarpProduct]
  simp only [Fin.sum_univ_four, mkField_fst, mkField_snd, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_succ, couplingWeightedInner_neg_left,
    couplingWeightedInner_neg_right, neg_neg, couplingWeightedInner_smul_left, couplingWeightedInner_smul_right]
  set e := Real.exp (-(D.warpedMetricAt s).logConformalFactor z)
  set E2 := Real.exp (2 * (D.warpedMetricAt s).logConformalFactor z)
  have hE : e * e * E2 = 1 := by
    simp only [e, E2]; rw [← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hE2 : 0 ≤ E2 := (Real.exp_pos _).le
  have n0 := couplingWeightedInner_self_nonneg ht (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z)
  have n2 := couplingWeightedInner_self_nonneg ht (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z)
  have n1 := couplingWeightedInner_self_nonneg ht (InfinitesimalGaugeAlgebra.bracket (firstFiberPotential (D.referenceConfigurationAt s) z) (ζ z))
  have n3 := couplingWeightedInner_self_nonneg ht (InfinitesimalGaugeAlgebra.bracket (secondFiberPotential (D.referenceConfigurationAt s) z) (ζ z))
  have n4 := real_inner_self_nonneg (x := infinitesimalRepresentation (ζ z) (spinorField (D.referenceConfigurationAt s) z))
  set X := couplingWeightedInner D.couplings (InfinitesimalGaugeAlgebra.bracket (firstFiberPotential (D.referenceConfigurationAt s) z) (ζ z)) (InfinitesimalGaugeAlgebra.bracket (firstFiberPotential (D.referenceConfigurationAt s) z) (ζ z)) +
    couplingWeightedInner D.couplings (InfinitesimalGaugeAlgebra.bracket (secondFiberPotential (D.referenceConfigurationAt s) z) (ζ z)) (InfinitesimalGaugeAlgebra.bracket (secondFiberPotential (D.referenceConfigurationAt s) z) (ζ z)) +
    2 * ⟪infinitesimalRepresentation (ζ z) (spinorField (D.referenceConfigurationAt s) z), infinitesimalRepresentation (ζ z) (spinorField (D.referenceConfigurationAt s) z)⟫
  have hX : 0 ≤ X := by simp only [X]; linarith
  constructor
  · exact mul_nonneg (mul_nonneg hφ0 hW0) (add_nonneg n0 n2)
  · have key : φ z * (e * (e * couplingWeightedInner D.couplings (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z)) +
        couplingWeightedInner D.couplings (InfinitesimalGaugeAlgebra.bracket (firstFiberPotential (D.referenceConfigurationAt s) z) (ζ z)) (InfinitesimalGaugeAlgebra.bracket (firstFiberPotential (D.referenceConfigurationAt s) z) (ζ z)) +
        e * (e * couplingWeightedInner D.couplings (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z)) +
        couplingWeightedInner D.couplings (InfinitesimalGaugeAlgebra.bracket (secondFiberPotential (D.referenceConfigurationAt s) z) (ζ z)) (InfinitesimalGaugeAlgebra.bracket (secondFiberPotential (D.referenceConfigurationAt s) z) (ζ z)) +
        2 * ⟪infinitesimalRepresentation (ζ z) (spinorField (D.referenceConfigurationAt s) z), infinitesimalRepresentation (ζ z) (spinorField (D.referenceConfigurationAt s) z)⟫) * (E2 * (D.warpedMetricAt s).fiberWarpProduct z) -
        φ z * (D.warpedMetricAt s).fiberWarpProduct z * (couplingWeightedInner D.couplings (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) +
          couplingWeightedInner D.couplings (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z)) = φ z * E2 * (D.warpedMetricAt s).fiberWarpProduct z * X := by
      simp only [X]
      linear_combination (φ z * (D.warpedMetricAt s).fiberWarpProduct z * (couplingWeightedInner D.couplings (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) +
          couplingWeightedInner D.couplings (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z))) * hE
    have : 0 ≤ φ z * E2 * (D.warpedMetricAt s).fiberWarpProduct z * X := mul_nonneg (mul_nonneg (mul_nonneg hφ0 hE2) hW0) hX
    linarith

theorem norm_polarPoint {r : ℝ} (hr : 0 < r) (θ : ℝ) : ‖polarPoint r θ‖ = r := by
  unfold polarPoint
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

end RadialFluxEstimates
end MonopoleEquations
