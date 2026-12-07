import MonopoleEquations.WeightedAnalysis.CircleFluxAnnulusIntegral
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace CircleFluxIntegral
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem norm_polarPoint {r : ℝ} (hr : 0 < r) (θ : ℝ) : ‖polarPoint r θ‖ = r := by
  simp [polarPoint, abs_of_pos hr]

variable (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ)
include hD
variable [Fact WeightProperties] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] [Fact LinearizationCoordFormulas] [Fact TipParallelSectionProperties] [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus]
  [Fact IntegralDerivVanishes] [Fact GaugeFixingIntegrationByParts] [Fact EvenPolarIntegral]

theorem radial_mul_fiberWarpProduct_inner_transport_neg {p : GaugeAlgebra} (hp : p ∈ D.gaugeAlgebraLimitSubspace) {ζ : ℂ → GaugeAlgebra} (hζ : ContDiffOn ℝ ∞ ζ originComplement)
    (hs : ∀ z ∈ originComplement, ζ z = gaugeNegationSymmetry (ζ (-z))) (B : ℝ → ℝ) (z : ℂ) :
    B ‖-z‖ * ((D.warpedMetricAt s).fiberWarpProduct (-z) * couplingWeightedInner D.couplings (fderiv ℝ ζ (-z) (-z)) (D.gaugeAlgebraAngularTransport p (-z))) =
      B ‖z‖ * ((D.warpedMetricAt s).fiberWarpProduct z * couplingWeightedInner D.couplings (fderiv ℝ ζ z z) (D.gaugeAlgebraAngularTransport p z)) := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [norm_neg, fiberWarpProduct_mul_inner_transport_neg D hD s hp hζ hs hz]

theorem integral_polar_annulusFlux_eq_zero {p : GaugeAlgebra} (hp : p ∈ D.gaugeAlgebraLimitSubspace) {ζ : ℂ → GaugeAlgebra} (hζ : ContDiffOn ℝ ∞ ζ originComplement)
    (hs : ∀ z ∈ originComplement, ζ z = gaugeNegationSymmetry (ζ (-z)))
    (hg : ∀ z ∈ originComplement, gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ) z = 0)
    (hhyp : ∫ z, couplingWeightedInner D.couplings (gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) fun x => diskCutoff x • D.gaugeAlgebraAngularTransport p x) z) (ζ z) *
      (D.warpedMetricAt s).volumeDensity z = 0) {ε r₀ : ℝ} (hε : 0 < ε) (hεr : ε < r₀) (hr : r₀ < 1 / 2) :
    ∫ r in Ioo (0 : ℝ) (1 / 2), deriv (smoothTransitionBetween ε r₀) r * ∫ θ in (0 : ℝ)..Real.pi,
      (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) * couplingWeightedInner D.couplings (fderiv ℝ ζ (polarPoint r θ) (polarPoint r θ)) (D.gaugeAlgebraAngularTransport p (polarPoint r θ)) = 0 := by
  obtain ⟨hHi, hH0⟩ := integral_annulusFlux_eq_zero D hD s hp hζ hg hhyp hε hεr hr
  have hcont := continuousOn_radial_div_norm_mul_inner_transport D hD s hp hζ ((contDiff_smoothTransitionBetween ε r₀).continuous_deriv (by simp))
  have heven : ∀ z : ℂ, deriv (smoothTransitionBetween ε r₀) ‖-z‖ / ‖-z‖ * ((D.warpedMetricAt s).fiberWarpProduct (-z) *
      couplingWeightedInner D.couplings (fderiv ℝ ζ (-z) (-z)) (D.gaugeAlgebraAngularTransport p (-z))) =
      deriv (smoothTransitionBetween ε r₀) ‖z‖ / ‖z‖ * ((D.warpedMetricAt s).fiberWarpProduct z * couplingWeightedInner D.couplings (fderiv ℝ ζ z z) (D.gaugeAlgebraAngularTransport p z)) := fun z => by
    simpa only [norm_neg] using radial_mul_fiberWarpProduct_inner_transport_neg D hD s hp hζ hs (fun r => deriv (smoothTransitionBetween ε r₀) r / r) z
  have hpol := ((Fact.out : EvenPolarIntegral) _ hcont heven (1 / 2) (by norm_num) hHi.integrableOn).2.2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
    have : 1 / 2 ≤ ‖z‖ := by simpa using hz
    rw [deriv_smoothTransitionBetween_eq_zero hεr (Or.inr (by linarith)), zero_div, zero_mul]), hH0] at hpol
  have hin : ∫ r in Ioo (0 : ℝ) (1 / 2), r * ∫ θ in (0 : ℝ)..Real.pi, deriv (smoothTransitionBetween ε r₀) ‖polarPoint r θ‖ / ‖polarPoint r θ‖ *
      ((D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) * couplingWeightedInner D.couplings (fderiv ℝ ζ (polarPoint r θ) (polarPoint r θ)) (D.gaugeAlgebraAngularTransport p (polarPoint r θ))) =
      ∫ r in Ioo (0 : ℝ) (1 / 2), deriv (smoothTransitionBetween ε r₀) r * ∫ θ in (0 : ℝ)..Real.pi,
      (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) * couplingWeightedInner D.couplings (fderiv ℝ ζ (polarPoint r θ) (polarPoint r θ)) (D.gaugeAlgebraAngularTransport p (polarPoint r θ)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    simp only [norm_polarPoint hr.1, intervalIntegral.integral_const_mul]
    field_simp [hr.1.ne']
  rw [hin] at hpol
  linarith

theorem continuousAt_circleFlux {p : GaugeAlgebra} (hp : p ∈ D.gaugeAlgebraLimitSubspace) {ζ : ℂ → GaugeAlgebra} (hζ : ContDiffOn ℝ ∞ ζ originComplement)
    (hs : ∀ z ∈ originComplement, ζ z = gaugeNegationSymmetry (ζ (-z))) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (fun r => ∫ θ in (0 : ℝ)..Real.pi,
      (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) * couplingWeightedInner D.couplings (fderiv ℝ ζ (polarPoint r θ) (polarPoint r θ)) (D.gaugeAlgebraAngularTransport p (polarPoint r θ))) r := by
  have hab : r / 4 < r / 2 := by linarith
  have hcont : ContinuousOn (fun z => smoothTransitionBetween (r / 4) (r / 2) ‖z‖ *
      ((D.warpedMetricAt s).fiberWarpProduct z * couplingWeightedInner D.couplings (fderiv ℝ ζ z z) (D.gaugeAlgebraAngularTransport p z))) originComplement :=
    ((contDiff_smoothTransitionBetween _ _).continuous.comp continuous_norm).continuousOn.mul (continuousOn_fiberWarpProduct_mul_inner_transport D hD s hp hζ)
  have hint : IntegrableOn (fun z => smoothTransitionBetween (r / 4) (r / 2) ‖z‖ *
      ((D.warpedMetricAt s).fiberWarpProduct z * couplingWeightedInner D.couplings (fderiv ℝ ζ z z) (D.gaugeAlgebraAngularTransport p z))) (Metric.ball 0 1) :=
    (integrableOn_closedBall_of_eq_zero_near_zero hcont (a := r / 4) (by linarith) (fun z _ h => by
      rw [smoothTransitionBetween_eq_zero_of_le hab h.le, zero_mul]) 1).mono_set Metric.ball_subset_closedBall
  have hc := ((Fact.out : EvenPolarIntegral) _ hcont (radial_mul_fiberWarpProduct_inner_transport_neg D hD s hp hζ hs _) 1 (by norm_num) hint).2.1
  refine (hc.continuousAt (Ioi_mem_nhds hr)).congr ?_
  filter_upwards [Ioi_mem_nhds (show r / 2 < r by linarith)] with ρ hρ
  have hρ0 : 0 < ρ := by simp at hρ; linarith
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [norm_polarPoint hρ0]
  rw [smoothTransitionBetween_eq_one_of_le hab (le_of_lt hρ), one_mul]

theorem circleFlux_eq_zero {p : GaugeAlgebra} (hp : p ∈ D.gaugeAlgebraLimitSubspace) {ζ : ℂ → GaugeAlgebra} (hζ : ContDiffOn ℝ ∞ ζ originComplement)
    (hs : ∀ z ∈ originComplement, ζ z = gaugeNegationSymmetry (ζ (-z)))
    (hg : ∀ z ∈ originComplement, gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) ζ) z = 0)
    (hhyp : ∫ z, couplingWeightedInner D.couplings (gaugeFixingCondition D.couplings (D.warpedMetricAt s) (D.referenceConfigurationAt s) (planarInfinitesimalGaugeAction (D.warpedMetricAt s) (D.referenceConfigurationAt s) fun x => diskCutoff x • D.gaugeAlgebraAngularTransport p x) z) (ζ z) *
      (D.warpedMetricAt s).volumeDensity z = 0) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∫ θ in (0 : ℝ)..Real.pi,
      (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) * couplingWeightedInner D.couplings (fderiv ℝ ζ (polarPoint r θ) (polarPoint r θ)) (D.gaugeAlgebraAngularTransport p (polarPoint r θ)) = 0 := by
  set F : ℝ → ℝ := fun r => ∫ θ in (0 : ℝ)..Real.pi,
    (D.warpedMetricAt s).fiberWarpProduct (polarPoint r θ) * couplingWeightedInner D.couplings (fderiv ℝ ζ (polarPoint r θ) (polarPoint r θ)) (D.gaugeAlgebraAngularTransport p (polarPoint r θ)) with hF
  show F r = 0
  by_contra hne
  have hepos : 0 < |F r| := abs_pos.2 hne
  obtain ⟨δ, hδ, hcl⟩ := Metric.continuousAt_iff.1 (continuousAt_circleFlux D hD s hp hζ hs hr.1) (|F r| / 2) (by positivity)
  obtain ⟨hr0, hr1⟩ := hr
  set η := min (δ / 2) (min (r / 2) ((1 / 2 - r) / 2)) with hη
  have hη0 : 0 < η := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hη1 : η ≤ δ / 2 := min_le_left _ _
  have hη2 : η ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ (1 / 2 - r) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hε : 0 < r - η := by linarith
  have hεr : r - η < r + η := by linarith
  have hr₀ : r + η < 1 / 2 := by linarith
  have hI := integral_polar_annulusFlux_eq_zero D hD s hp hζ hs hg hhyp hε hεr hr₀
  have h1 := integral_deriv_smoothTransitionBetween_eq_one hεr hε.le hr₀.le
  have hdc : Continuous (deriv (smoothTransitionBetween (r - η) (r + η))) := (contDiff_smoothTransitionBetween _ _).continuous_deriv (by simp)
  have hi1 : IntegrableOn (deriv (smoothTransitionBetween (r - η) (r + η))) (Ioo (0 : ℝ) (1 / 2)) :=
    (hdc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hFc : ContinuousOn F (Icc (r - η) (r + η)) := fun ρ hρ =>
    (continuousAt_circleFlux D hD s hp hζ hs (by linarith [hρ.1])).continuousWithinAt
  have hi2 : IntegrableOn (fun ρ => deriv (smoothTransitionBetween (r - η) (r + η)) ρ * F ρ) (Ioo (0 : ℝ) (1 / 2)) := by
    refine ((hdc.continuousOn.mul hFc).integrableOn_compact isCompact_Icc).of_forall_sdiff_eq_zero
      measurableSet_Ioo fun ρ hρ => ?_
    have : ρ < r - η ∨ r + η < ρ := by
      by_contra hc; push_neg at hc
      exact hρ.2 ⟨hc.1, hc.2⟩
    show deriv (smoothTransitionBetween (r - η) (r + η)) ρ * F ρ = 0
    rw [deriv_smoothTransitionBetween_eq_zero hεr this, zero_mul]
  have hkey : ∫ ρ in Ioo (0 : ℝ) (1 / 2), (deriv (smoothTransitionBetween (r - η) (r + η)) ρ * F r -
      deriv (smoothTransitionBetween (r - η) (r + η)) ρ * F ρ) = F r := by
    rw [integral_sub (hi1.mul_const _) hi2, integral_mul_const, h1, hI]; ring
  have hbound : ‖∫ ρ in Ioo (0 : ℝ) (1 / 2), (deriv (smoothTransitionBetween (r - η) (r + η)) ρ * F r -
      deriv (smoothTransitionBetween (r - η) (r + η)) ρ * F ρ)‖ ≤ ∫ ρ in Ioo (0 : ℝ) (1 / 2),
      deriv (smoothTransitionBetween (r - η) (r + η)) ρ * (|F r| / 2) := by
    refine norm_integral_le_of_norm_le (hi1.mul_const _) ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun ρ hρ => ?_))
    have hd0 := deriv_smoothTransitionBetween_nonneg hεr ρ
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hd0]
    by_cases hin : r - η ≤ ρ ∧ ρ ≤ r + η
    · refine mul_le_mul_of_nonneg_left ?_ hd0
      have := hcl (x := ρ) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rw [Real.dist_eq] at this
      rw [abs_sub_comm]; exact this.le
    · have : ρ < r - η ∨ r + η < ρ := by
        by_contra hc; push_neg at hc; exact hin ⟨hc.1, hc.2⟩
      rw [deriv_smoothTransitionBetween_eq_zero hεr this]; simp
  rw [hkey, integral_mul_const, h1, one_mul, Real.norm_eq_abs] at hbound
  linarith

end CircleFluxIntegral
end MonopoleEquations
