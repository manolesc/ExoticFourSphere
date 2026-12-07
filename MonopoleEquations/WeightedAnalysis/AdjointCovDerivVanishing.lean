import MonopoleEquations.WeightedAnalysis.RadialFluxCircleIntegralBound
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace RadialFluxEstimates
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem adjointCovDeriv_eq_zero_of_noFluxSmallCircles [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] [Fact LinearizationCoordFormulas] [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightClassProperties]
    [Fact ScaledJetCalculus] [Fact FieldComponentProperties] [Fact GaugeFixingIntegrationByParts] [Fact IntegralDerivVanishes] [Fact EvenPolarIntegral] [Fact CircleFluxInequality]
    {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) {φ : ℂ → ℝ} (hφ : IsRadialFluxCutoff φ) {ζ : ℂ → GaugeAlgebra}
    (h1 : ∀ z ∈ originComplement, ζ z = gaugeNegationSymmetry (ζ (-z)))
    (hR : IsRapidlyDecaying (fun z => (√(coshWeight z) * doubledLengthScale z ^ (1 / 10 : ℝ)) • ζ z))
    (h3 : ∀ z ∈ originComplement, gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ) z = 0)
    (hNF : D.NoFluxSmallCircles s ζ) :
    ∀ z ∈ originComplement, adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z = 0 ∧ adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z = 0 := by
  have hζ := contDiffOn_of_isRapidlyDecaying_smul hR
  have hφs := hφ.isWeight.contDiffOn
  have ht := couplings_pos hD
  have hv : ContDiffOn ℝ ∞ (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ) originComplement := contDiffOn_infinitesimalGaugeAction hD s hζ
  have hξ : ContDiffOn ℝ ∞ (fun x => φ x • ζ x) originComplement := hφs.smul hζ
  obtain ⟨rb1, rb2⟩ := isRapidlyDecaying_potential_inner_gaugeAction hD s hφ hR
  obtain ⟨i1, z1⟩ := (Fact.out : IntegralDerivVanishes).1 _ 1 rb1
  obtain ⟨i2, z2⟩ := (Fact.out : IntegralDerivVanishes).1 _ Complex.I rb2
  set Rf : ℂ → ℝ := fun z => -(fderiv ℝ (fun x => (D.warpedMetricAt s).fiberWarpProduct x *
      couplingWeightedInner D.couplings (potentialRe (D.warpedMetricAt s) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ) x) (φ x • ζ x)) z 1 +
    fderiv ℝ (fun x => (D.warpedMetricAt s).fiberWarpProduct x * couplingWeightedInner D.couplings (potentialIm (D.warpedMetricAt s) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ) x) (φ x • ζ x)) z Complex.I)
    with hRf
  have hRint : Integrable Rf := (i1.add i2).neg
  have hR0 : ∫ z, Rf z = 0 := by
    simp only [hRf]; rw [integral_neg, integral_add i1 i2, z1, z2]; simp
  have hpt : ∀ z ∈ originComplement, energyDensity D s φ ζ z + radialFluxDensity D s φ ζ z = Rf z := by
    intro z hz
    have hG := (Fact.out : GaugeFixingIntegrationByParts) D hD s (D.referenceConfigurationAt s) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ) (fun x => φ x • ζ x) (contDiffOn_referenceConfigurationAt hD s)
      hv hξ z hz
    rw [h3 z hz, couplingWeightedInner_zero_left, zero_add,
      inner_infinitesimalGaugeAction_smul_mul_volumeDensity hD s hz (differentiableAt_of_contDiffOn_of_isOpen hζ isOpen_puncturedPlane hz) (differentiableAt_of_contDiffOn_of_isOpen hφs isOpen_puncturedPlane hz)] at hG
    have hrad := derivAlong_inner_eq_fderiv_self_of_fderiv_I_mul_eq_zero D.couplings ((D.warpedMetricAt s).fiberWarpProduct z) (potentialRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) z) (potentialIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) z) (φ := φ) (ζ := ζ)
      hz (hφ.radial_fderiv_bounds z hz).2.2.1
    unfold energyDensity radialFluxDensity
    rw [← hrad]
    exact hG
  have hHint : Integrable (radialFluxDensity D s φ ζ) := by
    obtain ⟨C, hC⟩ := exists_abs_radialFluxDensity_le hD s hφ hζ hR
    exact integrable_of_continuousOn_of_abs_le (continuousOn_radialFluxDensity hD s hφs hζ) hC
  have hEae : energyDensity D s φ ζ =ᵐ[volume] fun z => Rf z - radialFluxDensity D s φ ζ z :=
    ae_mem_puncturedPlane.mono fun z hz => by show energyDensity D s φ ζ z = Rf z - radialFluxDensity D s φ ζ z; rw [← hpt z hz]; ring
  have hEint : Integrable (energyDensity D s φ ζ) := (hRint.sub hHint).congr hEae.symm
  have hEI : ∫ z, energyDensity D s φ ζ z = -∫ z, radialFluxDensity D s φ ζ z := by
    rw [integral_congr_ae hEae, integral_sub hRint hHint, hR0, zero_sub]
  have hFF : ∀ z ∈ originComplement, 0 ≤ weightedGradientDensity D s φ ζ z ∧ weightedGradientDensity D s φ ζ z ≤ energyDensity D s φ ζ z := fun z hz => weightedGradientDensity_nonneg_and_le_energyDensity hD s hφ hζ hz
  have hFint : Integrable (weightedGradientDensity D s φ ζ) :=
    hEint.mono' (aestronglyMeasurable_of_continuousOn_puncturedPlane (continuousOn_weightedGradientDensity hD s hφs hζ)) (ae_mem_puncturedPlane.mono fun z hz => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hFF z hz).1]; exact (hFF z hz).2)
  have hPI := (Fact.out : EvenPolarIntegral)
  obtain ⟨-, -, hH3⟩ := hPI (radialFluxDensity D s φ ζ) (continuousOn_radialFluxDensity hD s hφs hζ)
    (radialFluxDensity_neg hD s (fun z hz => (hφ.radial_fderiv_bounds z hz).2.2.2) h1 hζ) (1 / 2) (by norm_num) hHint.integrableOn
  obtain ⟨hF1, -, hF3⟩ := hPI (weightedGradientDensity D s φ ζ) (continuousOn_weightedGradientDensity hD s hφs hζ) (weightedGradientDensity_neg hD s hφ.apply_eq_apply_norm h1 hζ) (1 / 2)
    (by norm_num) hFint.integrableOn
  have hball : ∫ z, radialFluxDensity D s φ ζ z = ∫ z in Metric.ball (0 : ℂ) (1 / 2), radialFluxDensity D s φ ζ z := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
    have : 1 / 2 ≤ ‖z‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hz
    unfold radialFluxDensity; rw [(hφ.eq_one_and_fderiv_eq_zero_of_le_norm z this).2]; simp
  have hbound : |∫ z, radialFluxDensity D s φ ζ z| ≤ 37 / 50 * ∫ z in Metric.ball (0 : ℂ) (1 / 2), weightedGradientDensity D s φ ζ z := by
    have hc := norm_integral_le_of_norm_le (μ := volume.restrict (Ioo (0 : ℝ) (1 / 2)))
      (hF1.const_mul (37 / 50)) (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr =>
        norm_circle_integral_radialFluxDensity_le hD s hφ hζ h1 hNF hr)
    rw [integral_const_mul] at hc
    rw [hball, hH3, hF3, abs_mul, abs_of_pos two_pos, ← Real.norm_eq_abs]
    linarith
  have hballF : ∫ z in Metric.ball (0 : ℂ) (1 / 2), weightedGradientDensity D s φ ζ z ≤ ∫ z, energyDensity D s φ ζ z :=
    (setIntegral_le_integral hFint (ae_mem_puncturedPlane.mono fun z hz => (hFF z hz).1)).trans
      (integral_mono_ae hFint hEint (ae_mem_puncturedPlane.mono fun z hz => (hFF z hz).2))
  have hE0 : ∫ z, energyDensity D s φ ζ z = 0 := by
    have hnn : 0 ≤ ∫ z, energyDensity D s φ ζ z :=
      integral_nonneg_of_ae (ae_mem_puncturedPlane.mono fun z hz => le_trans (hFF z hz).1 (hFF z hz).2)
    have := neg_le_abs (∫ z, radialFluxDensity D s φ ζ z)
    linarith
  have hEae0 : energyDensity D s φ ζ =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_mem_puncturedPlane.mono fun z hz => le_trans (hFF z hz).1 (hFF z hz).2) hEint).1 hE0
  have hEz : ∀ z ∈ originComplement, energyDensity D s φ ζ z = 0 := fun z hz =>
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hEae0) isOpen_puncturedPlane (continuousOn_energyDensity hD s hφs hζ) continuousOn_const hz
  intro z hz
  have hF0 : weightedGradientDensity D s φ ζ z = 0 := le_antisymm ((hFF z hz).2.trans (hEz z hz).le) (hFF z hz).1
  unfold weightedGradientDensity at hF0
  have hφW : 0 < φ z * (D.warpedMetricAt s).fiberWarpProduct z := mul_pos (hφ.isWeight.pos z hz) (fiberWarpProduct_pos hD s z)
  have n0 := couplingWeightedInner_self_nonneg ht (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z)
  have n2 := couplingWeightedInner_self_nonneg ht (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z)
  have hsum : couplingWeightedInner D.couplings (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) +
      couplingWeightedInner D.couplings (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ z) = 0 := by
    rcases mul_eq_zero.1 hF0 with h | h
    · exact absurd h hφW.ne'
    · exact h
  exact ⟨eq_zero_of_couplingWeightedInner_self_eq_zero ht (by linarith), eq_zero_of_couplingWeightedInner_self_eq_zero ht (by linarith)⟩

end RadialFluxEstimates
end MonopoleEquations
