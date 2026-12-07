import MonopoleEquations.WeightedAnalysis.RadialFluxEnergyDensity
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace RadialFluxEstimates
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem norm_circle_integral_radialFluxDensity_le [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] [Fact CircleFluxInequality] {D : CouplingPath} (hD : D.IsAdmissible) (s : ℝ) {φ : ℂ → ℝ}
    (hφ : IsRadialFluxCutoff φ) {ζ : ℂ → GaugeAlgebra} (hζ : ContDiffOn ℝ ∞ ζ originComplement) (h1 : ∀ z ∈ originComplement, ζ z = gaugeNegationSymmetry (ζ (-z)))
    (hNF : D.NoFluxSmallCircles s ζ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) :
    ‖r * ∫ θ in (0 : ℝ)..Real.pi, radialFluxDensity D s φ ζ (polarPoint r θ)‖ ≤
      37 / 50 * (r * ∫ θ in (0 : ℝ)..Real.pi, weightedGradientDensity D s φ ζ (polarPoint r θ)) := by
  have hr0 := hr.1
  have ht := couplings_pos hD
  have hpol : ∀ θ, polarPoint r θ ∈ originComplement := fun θ => mem_puncturedPlane_of_norm_pos (by rw [norm_polarPoint hr0]; exact hr0)
  have hr_Om : ((r : ℝ) : ℂ) ∈ originComplement :=
    mem_puncturedPlane_of_norm_pos (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; exact hr0)
  obtain ⟨hX0, hX5, -, -⟩ := hφ.radial_fderiv_bounds _ hr_Om
  have hH : (fun θ => radialFluxDensity D s φ ζ (polarPoint r θ)) = fun θ => fderiv ℝ φ (r : ℂ) (r : ℂ) / r ^ 2 *
      ((D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) * couplingWeightedInner D.couplings (fderiv ℝ ζ (polarPoint r θ) (polarPoint r θ)) (ζ (polarPoint r θ))) := by
    funext θ; unfold radialFluxDensity; rw [(hφ.radial_fderiv_bounds _ (hpol θ)).2.2.2, norm_polarPoint hr0]; ring
  have hF : (fun θ => weightedGradientDensity D s φ ζ (polarPoint r θ)) = fun θ => φ (r : ℂ) * ((D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) *
      (couplingWeightedInner D.couplings (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ)) (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ)) +
        couplingWeightedInner D.couplings (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ)) (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ)))) := by
    funext θ; unfold weightedGradientDensity; rw [hφ.apply_eq_apply_norm (polarPoint r θ), norm_polarPoint hr0]; ring
  have hP := (Fact.out : CircleFluxInequality) D hD s ζ hζ h1 hNF r hr
  have hP' : ∫ θ in (0 : ℝ)..Real.pi, (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) * r ^ 2 *
      (couplingWeightedInner D.couplings (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ)) (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ)) +
        couplingWeightedInner D.couplings (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ)) (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ))) =
      r ^ 2 * ∫ θ in (0 : ℝ)..Real.pi, (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) *
      (couplingWeightedInner D.couplings (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ)) (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ)) +
        couplingWeightedInner D.couplings (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ)) (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ))) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; funext θ; ring
  rw [hP'] at hP
  have hJ0 : 0 ≤ ∫ θ in (0 : ℝ)..Real.pi, (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) *
      (couplingWeightedInner D.couplings (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ)) (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ)) +
        couplingWeightedInner D.couplings (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ)) (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ))) :=
    intervalIntegral.integral_nonneg Real.pi_pos.le fun θ _ =>
      mul_nonneg (fiberWarpProduct_pos hD s _).le (add_nonneg (couplingWeightedInner_self_nonneg ht _) (couplingWeightedInner_self_nonneg ht _))
  rw [hH, hF, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, Real.norm_eq_abs,
    abs_mul, abs_mul, abs_of_pos hr0, abs_of_nonneg (div_nonneg hX0 (sq_nonneg r))]
  set I1 := ∫ θ in (0 : ℝ)..Real.pi, (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) * couplingWeightedInner D.couplings (fderiv ℝ ζ (polarPoint r θ) (polarPoint r θ)) (ζ (polarPoint r θ))
  set J := ∫ θ in (0 : ℝ)..Real.pi, (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) *
      (couplingWeightedInner D.couplings (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ)) (adjointCovDerivRe (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ)) +
        couplingWeightedInner D.couplings (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ)) (adjointCovDerivIm (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ (polarPoint r θ)))
  have hr2 : 0 < r ^ 2 := by positivity
  calc r * (fderiv ℝ φ (r : ℂ) (r : ℂ) / r ^ 2 * |I1|)
      ≤ r * (fderiv ℝ φ (r : ℂ) (r : ℂ) / r ^ 2 * (37 / 10 * (r ^ 2 * J))) := by
        gcongr
    _ = 37 / 10 * r * fderiv ℝ φ (r : ℂ) (r : ℂ) * J := by field_simp
    _ ≤ 37 / 10 * r * (φ (r : ℂ) / 5) * J := by gcongr
    _ = 37 / 50 * (r * (φ (r : ℂ) * J)) := by ring

end RadialFluxEstimates
end MonopoleEquations
