import MonopoleEquations.ExponentialDecay.CutoffCrossTerm
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace LogarithmicCutoffEstimates
open PlanarFieldEquations

theorem contDiff_fiberWarpProduct [Fact InterpolatedMetricFamilyProperties] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : ContDiff ℝ ∞ (warpedMetric τ).fiberWarpProduct := by
  obtain ⟨-, hP, hQ, -, -⟩ := warpedMetric_isSmoothPositiveOn_and_eq_cosh hτ
  exact hP.mul hQ

theorem logCutoffGrad_eventuallyEq_zero_nhds_zero {L : ℝ} (hL : 0 < L) : logCutoffGradRe L =ᶠ[𝓝 (0 : ℂ)] (fun _ => 0) ∧ logCutoffGradIm L =ᶠ[𝓝 (0 : ℂ)] (fun _ => 0) :=
  ⟨(logCutoffGradFactor_eventuallyEq_zero hL).mono fun z hz => by simp [logCutoffGradRe, hz], (logCutoffGradFactor_eventuallyEq_zero hL).mono fun z hz => by simp [logCutoffGradIm, hz]⟩

theorem logCutoffGrad_eq_zero_of_one_lt_norm {L : ℝ} (hL : 0 < L) {z : ℂ} (hz : 1 < ‖z‖) : logCutoffGradRe L z = 0 ∧ logCutoffGradIm L z = 0 ∧ logCutoffSecondDerivTerm L z = 0 := by
  have h1 : Real.exp (-L) < ‖z‖ := lt_trans (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)) hz
  obtain ⟨hk, hl⟩ := logCutoffGradFactor_eq_zero_off_annulus hL (Or.inr h1)
  exact ⟨by simp [logCutoffGradRe, hk], by simp [logCutoffGradIm, hk], hl⟩

theorem logCutoffGrad_eq_zero_of_norm_lt_exp {L : ℝ} (hL : 0 < L) {z : ℂ} (hz : ‖z‖ < Real.exp (-2 * L)) :
    logCutoffGradRe L z = 0 ∧ logCutoffGradIm L z = 0 ∧ logCutoffSecondDerivTerm L z = 0 := by
  obtain ⟨hk, hl⟩ := logCutoffGradFactor_eq_zero_off_annulus hL (Or.inl hz)
  exact ⟨by simp [logCutoffGradRe, hk], by simp [logCutoffGradIm, hk], hl⟩

theorem integral_logRadialCutoff_mul_relativeCurrentDiv [Fact DbarIntegralIdentities] [Fact PointwiseSumOfSquaresIdentity] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] {t₀ t' τ C R L : ℝ} {c : ℂ → FieldSpace}
    (h : SeedAsymptoticSolution t₀ t' τ c R C) (hL : 0 < L) :
    Integrable (fun z => logRadialCutoff L z * relativeCurrentDiv t₀ t' τ c z) ∧
    Integrable (fun z => logCutoffGradRe L z * relativeCurrentRe t₀ t' τ c z + logCutoffGradIm L z * warpedCurrentIm t₀ t' τ c z) ∧
    ∫ z, logRadialCutoff L z * relativeCurrentDiv t₀ t' τ c z = -∫ z, (logCutoffGradRe L z * relativeCurrentRe t₀ t' τ c z + logCutoffGradIm L z * warpedCurrentIm t₀ t' τ c z) := by
  obtain ⟨-, hH, hY, hdY, -, -⟩ := contDiffOn_warpedCurrent_and_defectVolumeDensity_eq h
  have hp := contDiff_logRadialCutoff hL
  obtain ⟨hgt, hgh⟩ := contDiff_logCutoffGrad hL
  have he := Real.exp_pos (-2 * L)
  have hA : Integrable (fun z => logCutoffGradRe L z * relativeCurrentRe t₀ t' τ c z + logCutoffGradIm L z * warpedCurrentIm t₀ t' τ c z) := by
    refine integrable_of_continuousOn_puncturedPlane_of_vanishing (ε := Real.exp (-2 * L)) (R := R) ?_ he (fun z _ hz => ?_) (fun z hz => ?_)
    · exact (hgt.continuous.continuousOn.mul hY.continuousOn).add (hgh.continuous.continuousOn.mul hH.continuousOn)
    · obtain ⟨a, b, -⟩ := logCutoffGrad_eq_zero_of_norm_lt_exp hL hz; simp [a, b]
    · obtain ⟨a, b, -, -⟩ := relativeCurrent_eq_zero_of_lt_norm h hz; simp [a, b]
  have hB : Integrable (fun z => logRadialCutoff L z * relativeCurrentDiv t₀ t' τ c z) := by
    refine integrable_of_continuousOn_puncturedPlane_of_vanishing (ε := Real.exp (-2 * L)) (R := R) ?_ he (fun z _ hz => ?_) (fun z hz => ?_)
    · exact hp.continuous.continuousOn.mul hdY
    · simp [logRadialCutoff_eq_zero_of_norm_lt hL hz]
    · obtain ⟨-, -, a, -⟩ := relativeCurrent_eq_zero_of_lt_norm h hz; simp [a]
  refine ⟨hB, hA, ?_⟩
  set F1 : ℂ → ℝ := fun z => logRadialCutoff L z * relativeCurrentRe t₀ t' τ c z
  set F2 : ℂ → ℝ := fun z => logRadialCutoff L z * warpedCurrentIm t₀ t' τ c z
  have c1 : ContDiff ℝ 1 F1 := by
    refine (contDiff_of_contDiffOn_puncturedPlane_of_eventually_zero (hp.contDiffOn.mul hY) ?_).of_le (by simp)
    filter_upwards [logRadialCutoff_eventuallyEq_zero hL] with z hz; simp [F1, hz]
  have c2 : ContDiff ℝ 1 F2 := by
    refine (contDiff_of_contDiffOn_puncturedPlane_of_eventually_zero (hp.contDiffOn.mul hH) ?_).of_le (by simp)
    filter_upwards [logRadialCutoff_eventuallyEq_zero hL] with z hz; simp [F2, hz]
  have s1 : HasCompactSupport F1 := HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R)
    fun z hz => by
      have : R < ‖z‖ := by simpa using hz
      obtain ⟨a, -⟩ := relativeCurrent_eq_zero_of_lt_norm h this; simp [F1, a]
  have s2 : HasCompactSupport F2 := HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R)
    fun z hz => by
      have : R < ‖z‖ := by simpa using hz
      obtain ⟨-, a, -⟩ := relativeCurrent_eq_zero_of_lt_norm h this; simp [F2, a]
  have hI := (Fact.out : DbarIntegralIdentities).1 F1 F2 c1 c2 s1 s2
  have hpt : ∀ z ∈ puncturedPlane, derivAlongReal F1 z + derivAlongImag F2 z =
      (logCutoffGradRe L z * relativeCurrentRe t₀ t' τ c z + logCutoffGradIm L z * warpedCurrentIm t₀ t' τ c z) + logRadialCutoff L z * relativeCurrentDiv t₀ t' τ c z := by
    intro z hz
    have d1 := derivAlong_mul (hp.differentiable (by simp) z) (differentiableAt_of_contDiffOn_puncturedPlane hY hz)
    have d2 := derivAlong_mul (hp.differentiable (by simp) z) (differentiableAt_of_contDiffOn_puncturedPlane hH hz)
    rw [d1.1, d2.2, (derivAlong_logRadialCutoff hL z).1, (derivAlong_logRadialCutoff hL z).2]
    simp only [relativeCurrentDiv]; ring
  have hI' : ∫ z, ((logCutoffGradRe L z * relativeCurrentRe t₀ t' τ c z + logCutoffGradIm L z * warpedCurrentIm t₀ t' τ c z) + logRadialCutoff L z * relativeCurrentDiv t₀ t' τ c z) = 0 := by
    rw [← hI]; refine integral_congr_ae ?_
    filter_upwards [ae_mem_puncturedPlane] with z hz; exact (hpt z hz).symm
  rw [integral_add hA hB] at hI'
  linarith

theorem integral_fiberWarpProduct_mul_grad_spinorNormSq [Fact DbarIntegralIdentities] [Fact PointwiseSumOfSquaresIdentity] [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] {t₀ t' τ C R L : ℝ} {c : ℂ → FieldSpace}
    (h : SeedAsymptoticSolution t₀ t' τ c R C) (hL : 0 < L) :
    Integrable (fun z => (warpedMetric τ).fiberWarpProduct z * (logCutoffGradRe L z * derivAlongReal (spinorNormSq c) z + logCutoffGradIm L z * derivAlongImag (spinorNormSq c) z)) ∧
    Integrable (fun z => spinorNormSq c z * warpProductCutoffTerm τ L z) ∧
    ∫ z, (warpedMetric τ).fiberWarpProduct z * (logCutoffGradRe L z * derivAlongReal (spinorNormSq c) z + logCutoffGradIm L z * derivAlongImag (spinorNormSq c) z) = -∫ z, spinorNormSq c z * warpProductCutoffTerm τ L z := by
  have hW := contDiff_fiberWarpProduct h.param_mem_Icc
  have hU := contDiffOn_spinorNormSq h.contDiffOn
  obtain ⟨hgt, hgh⟩ := contDiff_logCutoffGrad hL
  have hlp := contDiff_logCutoffSecondDerivTerm hL
  have he := Real.exp_pos (-2 * L)
  have hdW := continuousOn_derivAlong_of_contDiffOn (hW.contDiffOn (s := puncturedPlane))
  have hdU := continuousOn_derivAlong_of_contDiffOn hU
  have hA : Integrable (fun z => (warpedMetric τ).fiberWarpProduct z * (logCutoffGradRe L z * derivAlongReal (spinorNormSq c) z + logCutoffGradIm L z * derivAlongImag (spinorNormSq c) z)) := by
    refine integrable_of_continuousOn_puncturedPlane_of_vanishing (ε := Real.exp (-2 * L)) (R := 1) ?_ he (fun z _ hz => ?_) (fun z hz => ?_)
    · exact hW.continuous.continuousOn.mul ((hgt.continuous.continuousOn.mul hdU.1).add
        (hgh.continuous.continuousOn.mul hdU.2))
    · obtain ⟨a, b, -⟩ := logCutoffGrad_eq_zero_of_norm_lt_exp hL hz; simp [a, b]
    · obtain ⟨a, b, -⟩ := logCutoffGrad_eq_zero_of_one_lt_norm hL hz; simp [a, b]
  have hB : Integrable (fun z => spinorNormSq c z * warpProductCutoffTerm τ L z) := by
    refine integrable_of_continuousOn_puncturedPlane_of_vanishing (ε := Real.exp (-2 * L)) (R := 1) ?_ he (fun z _ hz => ?_) (fun z hz => ?_)
    · exact hU.continuousOn.mul (((hgt.continuous.continuousOn.mul hdW.1).add
        (hgh.continuous.continuousOn.mul hdW.2)).add (hW.continuous.continuousOn.mul hlp.continuous.continuousOn))
    · obtain ⟨a, b, d⟩ := logCutoffGrad_eq_zero_of_norm_lt_exp hL hz; simp [warpProductCutoffTerm, a, b, d]
    · obtain ⟨a, b, d⟩ := logCutoffGrad_eq_zero_of_one_lt_norm hL hz; simp [warpProductCutoffTerm, a, b, d]
  refine ⟨hA, hB, ?_⟩
  set G1 : ℂ → ℝ := fun z => (warpedMetric τ).fiberWarpProduct z * spinorNormSq c z * logCutoffGradRe L z
  set G2 : ℂ → ℝ := fun z => (warpedMetric τ).fiberWarpProduct z * spinorNormSq c z * logCutoffGradIm L z
  have c1 : ContDiff ℝ 1 G1 := by
    refine (contDiff_of_contDiffOn_puncturedPlane_of_eventually_zero ((hW.contDiffOn.mul hU).mul hgt.contDiffOn) ?_).of_le (by simp)
    filter_upwards [(logCutoffGrad_eventuallyEq_zero_nhds_zero hL).1] with z hz; simp [G1, hz]
  have c2 : ContDiff ℝ 1 G2 := by
    refine (contDiff_of_contDiffOn_puncturedPlane_of_eventually_zero ((hW.contDiffOn.mul hU).mul hgh.contDiffOn) ?_).of_le (by simp)
    filter_upwards [(logCutoffGrad_eventuallyEq_zero_nhds_zero hL).2] with z hz; simp [G2, hz]
  have s1 : HasCompactSupport G1 := HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1)
    fun z hz => by
      have : 1 < ‖z‖ := by simpa using hz
      obtain ⟨a, -⟩ := logCutoffGrad_eq_zero_of_one_lt_norm hL this; simp [G1, a]
  have s2 : HasCompactSupport G2 := HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1)
    fun z hz => by
      have : 1 < ‖z‖ := by simpa using hz
      obtain ⟨-, a, -⟩ := logCutoffGrad_eq_zero_of_one_lt_norm hL this; simp [G2, a]
  have hI := (Fact.out : DbarIntegralIdentities).1 G1 G2 c1 c2 s1 s2
  have hpt : ∀ z ∈ puncturedPlane, derivAlongReal G1 z + derivAlongImag G2 z =
      (warpedMetric τ).fiberWarpProduct z * (logCutoffGradRe L z * derivAlongReal (spinorNormSq c) z + logCutoffGradIm L z * derivAlongImag (spinorNormSq c) z) + spinorNormSq c z * warpProductCutoffTerm τ L z := by
    intro z hz
    have dW := hW.differentiable (by simp) z
    have dU := differentiableAt_of_contDiffOn_puncturedPlane hU hz
    have dWU := dW.mul dU
    have e0 := derivAlong_mul dW dU
    have d1 := derivAlong_mul (f := fun y => (warpedMetric τ).fiberWarpProduct y * spinorNormSq c y) dWU (hgt.differentiable (by simp) z)
    have d2 := derivAlong_mul (f := fun y => (warpedMetric τ).fiberWarpProduct y * spinorNormSq c y) dWU (hgh.differentiable (by simp) z)
    rw [d1.1, d2.2, e0.1, e0.2]
    have hl := div_logCutoffGrad_eq_secondDerivTerm hL (mem_puncturedPlane.1 hz)
    simp only [warpProductCutoffTerm]
    linear_combination (warpedMetric τ).fiberWarpProduct z * spinorNormSq c z * hl
  have hI' : ∫ z, ((warpedMetric τ).fiberWarpProduct z * (logCutoffGradRe L z * derivAlongReal (spinorNormSq c) z + logCutoffGradIm L z * derivAlongImag (spinorNormSq c) z) + spinorNormSq c z * warpProductCutoffTerm τ L z) = 0 := by
    rw [← hI]; refine integral_congr_ae ?_
    filter_upwards [ae_mem_puncturedPlane] with z hz; exact (hpt z hz).symm
  rw [integral_add hA hB] at hI'
  linarith

end LogarithmicCutoffEstimates
end MonopoleEquations
