import MonopoleEquations.ExponentialDecay.SmallDefectDiscSolutions
import MonopoleEquations.ExponentialDecay.ExcessDensityIntegrableMajorants
open scoped ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace ExcessDensityIntegrability
open PlanarFieldEquations

theorem measurableSet_puncturedPlane : MeasurableSet (puncturedPlane : Set ℂ) := (measurableSet_singleton (0 : ℂ)).compl

theorem ne_zero_of_mem_puncturedPlane {z : ℂ} (h : z ∈ puncturedPlane) : z ≠ 0 := h

theorem exp_two_mul_logConformalFactor_le_rpow {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (h0 : 0 ≤ radialCutoff z) (h1 : radialCutoff z ≤ 1)
    (hz : z ≠ 0) (hr1 : ‖z‖ ≤ 1) : Real.exp (2 * (warpedMetric τ).logConformalFactor z) ≤ ‖z‖ ^ (-(2 / 3 : ℝ)) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hl : Real.log ‖z‖ ≤ 0 := Real.log_nonpos hr.le hr1
  rw [Real.rpow_def_of_pos hr]
  apply Real.exp_le_exp.2
  show 2 * ((coneExponent τ - 1) * radialCutoff z * Real.log ‖z‖) ≤ Real.log ‖z‖ * (-(2 / 3))
  unfold coneExponent
  obtain ⟨t0, t1⟩ := hτ
  have ha : 0 ≤ ((2 + τ) / 3 - 1) * radialCutoff z + 1 / 3 := by nlinarith
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hl]

theorem contDiffOn_derivAlongReal_derivAlongImag {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (derivAlongReal f) U ∧ ContDiffOn ℝ ∞ (derivAlongImag f) U := by
  have h := hf.fderiv_of_isOpen hU (m := ∞) (by simp)
  exact ⟨h.clm_apply contDiffOn_const, h.clm_apply contDiffOn_const⟩

theorem continuousOn_derivAlong_of_contDiffOn {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ContinuousOn (derivAlongReal (derivAlongReal f)) U ∧ ContinuousOn (derivAlongImag (derivAlongImag f)) U ∧ ContinuousOn (derivAlongReal f) U ∧
      ContinuousOn (derivAlongImag f) U := by
  obtain ⟨h1, h2⟩ := contDiffOn_derivAlongReal_derivAlongImag hU hf
  exact ⟨(contDiffOn_derivAlongReal_derivAlongImag hU h1).1.continuousOn, (contDiffOn_derivAlongReal_derivAlongImag hU h2).2.continuousOn, h1.continuousOn, h2.continuousOn⟩

theorem continuousOn_warpedMetric_scalarCurvature [Fact InterpolatedMetricFamilyProperties] [Fact WarpedCurvatureDivergenceFormulas] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (warpedMetric τ).scalarCurvature puncturedPlane := by
  have hM := (Fact.out : InterpolatedMetricFamilyProperties)
  have hτ' := hM.2.2.2.2.2.1 τ hτ
  have hs : (warpedMetric τ).IsSmoothPositiveOn puncturedPlane := hτ'.1
  have hW := (Fact.out : WarpedCurvatureDivergenceFormulas) (warpedMetric τ) puncturedPlane hs
  obtain ⟨a1, a2, a3, a4⟩ := continuousOn_derivAlong_of_contDiffOn hs.isOpen hs.contDiffOn_logConformalFactor
  obtain ⟨b1, b2, b3, b4⟩ := continuousOn_derivAlong_of_contDiffOn hs.isOpen hs.contDiffOn_firstFiberWarp
  obtain ⟨c1, c2, c3, c4⟩ := continuousOn_derivAlong_of_contDiffOn hs.isOpen hs.contDiffOn_secondFiberWarp
  have hσ := hs.contDiffOn_logConformalFactor.continuousOn
  have hP := hs.contDiffOn_firstFiberWarp.continuousOn
  have hQ := hs.contDiffOn_secondFiberWarp.continuousOn
  have hP0 : ∀ z ∈ puncturedPlane, (warpedMetric τ).firstFiberWarp z ≠ 0 := fun z hz => (hs.fiberWarps_pos z hz).1.ne'
  have hQ0 : ∀ z ∈ puncturedPlane, (warpedMetric τ).secondFiberWarp z ≠ 0 := fun z hz => (hs.fiberWarps_pos z hz).2.ne'
  have hW0 : ∀ z ∈ puncturedPlane, (warpedMetric τ).fiberWarpProduct z ≠ 0 := fun z hz => (mul_pos (hs.fiberWarps_pos z hz).1 (hs.fiberWarps_pos z hz).2).ne'
  have hWc : ContinuousOn (warpedMetric τ).fiberWarpProduct puncturedPlane := hP.mul hQ
  refine ContinuousOn.congr ?_ fun z hz => (hW z hz).1
  refine ContinuousOn.mul (Real.continuous_exp.comp_continuousOn (hσ.const_smul (-2 : ℝ))) ?_
  refine ((((a1.add a2).const_smul (-2 : ℝ)).sub ?_).sub ?_).sub ?_
  · exact ((b1.add b2).const_smul (2 : ℝ)).div hP hP0 |>.congr fun z _ => by simp [smul_eq_mul]; ring
  · exact ((c1.add c2).const_smul (2 : ℝ)).div hQ hQ0 |>.congr fun z _ => by simp [smul_eq_mul]; ring
  · exact (((b3.mul c3).add (b4.mul c4)).const_smul (2 : ℝ)).div hWc hW0 |>.congr fun z _ => by
      simp [smul_eq_mul]; ring

theorem excessDensity_eq_zero_of_one_lt_norm [Fact InterpolatedMetricFamilyProperties] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (hz : 1 < ‖z‖) :
    excessDensity τ z = 0 := by
  have hz' := (Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 τ hτ |>.2.2.2.2 z
  obtain ⟨hσ, hP, hQ⟩ := hz'.1 hz.le
  have hs := hz'.2.1 hz
  unfold excessDensity WarpedMetric.volumeDensity WarpedMetric.fiberWarpProduct coshWeight
  rw [hσ, hP, hQ, hs]
  simp
  ring

def interpolatedMetricConstant [Fact InterpolatedMetricFamilyProperties] : ℝ := (Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.2.1.choose

theorem interpolatedMetricConstant_spec [Fact InterpolatedMetricFamilyProperties] : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ puncturedPlane,
    |(warpedMetric τ).scalarCurvature z| ≤ interpolatedMetricConstant ∧ coshWeight z ≤ interpolatedMetricConstant * (warpedMetric τ).fiberWarpProduct z :=
  (Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.2.1.choose_spec

theorem interpolatedMetricConstant_nonneg [Fact InterpolatedMetricFamilyProperties] : 0 ≤ interpolatedMetricConstant :=
  (abs_nonneg _).trans (interpolatedMetricConstant_spec 0 ⟨le_rfl, zero_le_one⟩ 1 one_ne_zero).1

def derivBoundConstant [Fact InterpolatedMetricFamilyProperties] : ℝ := (3 / 16 * interpolatedMetricConstant ^ 2 + 3) * Real.cosh 1 ^ 2

theorem coshWeight_le_cosh_one_sq_of_norm_le_one {z : ℂ} (h : ‖z‖ ≤ 1) : coshWeight z ≤ Real.cosh 1 ^ 2 := by
  unfold coshWeight
  have h1 : Real.cosh z.re ≤ Real.cosh 1 := Real.cosh_le_cosh.2 (by
    rw [abs_one]; exact (Complex.abs_re_le_norm z).trans h)
  have h2 : Real.cosh z.im ≤ Real.cosh 1 := Real.cosh_le_cosh.2 (by
    rw [abs_one]; exact (Complex.abs_im_le_norm z).trans h)
  have := Real.one_le_cosh z.re
  have := Real.one_le_cosh z.im
  nlinarith

theorem abs_excessDensity_le [Fact InterpolatedMetricFamilyProperties] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ puncturedPlane) :
    |excessDensity τ z| ≤ derivBoundConstant * normRpowNegTwoThirdsOnDisc z := by
  have hM := (Fact.out : InterpolatedMetricFamilyProperties)
  have hz' := hM.2.2.2.2.2.1 τ hτ |>.2.2.2.2 z
  have hK : 0 ≤ derivBoundConstant := by unfold derivBoundConstant; positivity
  rcases le_or_gt ‖z‖ 1 with h1 | h1
  · rw [normRpowNegTwoThirdsOnDisc_of_norm_le_one h1]
    set q := ‖z‖ ^ (-(2 / 3 : ℝ)) with hq
    have hr : 0 < ‖z‖ := norm_pos_iff.2 (ne_zero_of_mem_puncturedPlane hz)
    have hq1 : 1 ≤ q := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr h1 (by norm_num)
    have hchi := hM.2.1 z
    have hE := exp_two_mul_logConformalFactor_le_rpow hτ hchi.1 hchi.2.1 (ne_zero_of_mem_puncturedPlane hz) h1
    have hP1 := hz'.2.2.2.2.1
    have hQ1 := hz'.2.2.2.2.2.1
    have hWW := hz'.2.2.2.2.2.2.1
    have hW0 : 0 ≤ (warpedMetric τ).fiberWarpProduct z := by unfold WarpedMetric.fiberWarpProduct; nlinarith
    have hW1 := coshWeight_le_cosh_one_sq_of_norm_le_one h1
    have hS := (interpolatedMetricConstant_spec τ hτ z hz).1
    have hs2 : (warpedMetric τ).scalarCurvature z ^ 2 ≤ interpolatedMetricConstant ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hS 2
    have hvol : (warpedMetric τ).volumeDensity z ≤ q * Real.cosh 1 ^ 2 :=
      mul_le_mul hE (hWW.trans hW1) hW0 (by linarith)
    have hv0 : 0 ≤ (warpedMetric τ).volumeDensity z := mul_nonneg (Real.exp_pos _).le hW0
    have hX : (warpedMetric τ).scalarCurvature z ^ 2 * (warpedMetric τ).volumeDensity z ≤ interpolatedMetricConstant ^ 2 * (q * Real.cosh 1 ^ 2) :=
      mul_le_mul hs2 hvol hv0 (sq_nonneg _)
    have hX0 : 0 ≤ (warpedMetric τ).scalarCurvature z ^ 2 * (warpedMetric τ).volumeDensity z := mul_nonneg (sq_nonneg _) hv0
    have hW1q : coshWeight z ≤ Real.cosh 1 ^ 2 * q := by
      have : 0 ≤ Real.cosh 1 ^ 2 := sq_nonneg _
      nlinarith
    have hW10 : 0 ≤ coshWeight z := by unfold coshWeight; have := Real.cosh_pos z.re; have := Real.cosh_pos z.im; positivity
    unfold excessDensity derivBoundConstant
    rw [abs_le]
    constructor <;> nlinarith
  · rw [excessDensity_eq_zero_of_one_lt_norm hτ h1, normRpowNegTwoThirdsOnDisc_of_one_lt_norm h1]; simp

theorem exp_div_fiberWarpProduct_nonneg_and_le [Fact InterpolatedMetricFamilyProperties] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ puncturedPlane) :
    0 ≤ Real.exp (2 * (warpedMetric τ).logConformalFactor z) / (warpedMetric τ).fiberWarpProduct z ∧
      Real.exp (2 * (warpedMetric τ).logConformalFactor z) / (warpedMetric τ).fiberWarpProduct z ≤ normRpowNegTwoThirdsOnDisc z + interpolatedMetricConstant * (Real.cosh z.re * Real.cosh z.im)⁻¹ := by
  have hM := (Fact.out : InterpolatedMetricFamilyProperties)
  have hz' := hM.2.2.2.2.2.1 τ hτ |>.2.2.2.2 z
  have hP1 := hz'.2.2.2.2.1
  have hQ1 := hz'.2.2.2.2.2.1
  have hWp : 1 ≤ (warpedMetric τ).fiberWarpProduct z := by unfold WarpedMetric.fiberWarpProduct; nlinarith
  have hW1p : 0 < Real.cosh z.re * Real.cosh z.im := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have hT0 : 0 ≤ interpolatedMetricConstant * (Real.cosh z.re * Real.cosh z.im)⁻¹ := mul_nonneg interpolatedMetricConstant_nonneg (inv_pos.2 hW1p).le
  refine ⟨div_nonneg (Real.exp_pos _).le (by linarith), ?_⟩
  rcases le_or_gt ‖z‖ 1 with h1 | h1
  · rw [normRpowNegTwoThirdsOnDisc_of_norm_le_one h1]
    have hchi := hM.2.1 z
    have hE := exp_two_mul_logConformalFactor_le_rpow hτ hchi.1 hchi.2.1 (ne_zero_of_mem_puncturedPlane hz) h1
    have := div_le_self (Real.exp_pos (2 * (warpedMetric τ).logConformalFactor z)).le hWp
    linarith
  · rw [normRpowNegTwoThirdsOnDisc_of_one_lt_norm h1, (hz'.1 h1.le).1, mul_zero, Real.exp_zero, zero_add, ← div_eq_mul_inv,
      div_le_div_iff₀ (by linarith) hW1p, one_mul]
    exact (interpolatedMetricConstant_spec τ hτ z hz).2

theorem continuousOn_excessDensity [Fact InterpolatedMetricFamilyProperties] [Fact WarpedCurvatureDivergenceFormulas] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (excessDensity τ) puncturedPlane := by
  have hs : (warpedMetric τ).IsSmoothPositiveOn puncturedPlane := ((Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 τ hτ).1
  have hsc := continuousOn_warpedMetric_scalarCurvature hτ
  have hσ := hs.contDiffOn_logConformalFactor.continuousOn
  have hP := hs.contDiffOn_firstFiberWarp.continuousOn
  have hQ := hs.contDiffOn_secondFiberWarp.continuousOn
  have hW1 : Continuous coshWeight := by unfold coshWeight; fun_prop
  unfold excessDensity WarpedMetric.volumeDensity WarpedMetric.fiberWarpProduct
  exact (((hsc.pow 2).const_smul (3 / 16 : ℝ)).mul
    ((Real.continuous_exp.comp_continuousOn (hσ.const_smul (2 : ℝ))).mul (hP.mul hQ))).sub
    (hW1.continuousOn.const_smul (3 : ℝ)) |>.congr fun z _ => by simp [smul_eq_mul]; ring

theorem continuousOn_exp_div_fiberWarpProduct [Fact InterpolatedMetricFamilyProperties] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (fun z => Real.exp (2 * (warpedMetric τ).logConformalFactor z) / (warpedMetric τ).fiberWarpProduct z) puncturedPlane := by
  have hs : (warpedMetric τ).IsSmoothPositiveOn puncturedPlane := ((Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 τ hτ).1
  have hσ := hs.contDiffOn_logConformalFactor.continuousOn
  exact ((Real.continuous_exp.comp_continuousOn (hσ.const_smul (2 : ℝ))).div
    (hs.contDiffOn_firstFiberWarp.continuousOn.mul hs.contDiffOn_secondFiberWarp.continuousOn)
    fun z hz => (mul_pos (hs.fiberWarps_pos z hz).1 (hs.fiberWarps_pos z hz).2).ne') |>.congr fun z _ => by
      simp [smul_eq_mul, WarpedMetric.fiberWarpProduct]

end ExcessDensityIntegrability

open ExcessDensityIntegrability PlanarFieldEquations in
theorem excessDensityBounds_of_metricFamily [Fact InterpolatedMetricFamilyProperties] [Fact WarpedCurvatureDivergenceFormulas] : ExcessDensityBounds := by
  have hM := (Fact.out : InterpolatedMetricFamilyProperties)
  have hG1 : Integrable fun z => derivBoundConstant * normRpowNegTwoThirdsOnDisc z := integrable_normRpowNegTwoThirdsOnDisc.const_mul derivBoundConstant
  have hG2 : Integrable fun z : ℂ => normRpowNegTwoThirdsOnDisc z + interpolatedMetricConstant * (Real.cosh z.re * Real.cosh z.im)⁻¹ :=
    integrable_normRpowNegTwoThirdsOnDisc.add (integrable_inv_cosh_mul_cosh.const_mul interpolatedMetricConstant)
  refine ⟨?_, max (∫ z, derivBoundConstant * normRpowNegTwoThirdsOnDisc z) (∫ z, normRpowNegTwoThirdsOnDisc z + interpolatedMetricConstant * (Real.cosh z.re * Real.cosh z.im)⁻¹),
    fun τ hτ => ?_⟩
  · funext z
    have h := hM.2.2.2.2.1 z
    unfold excessDensity
    rw [hM.2.2.2.1, h.1, h.2.1]
    simp
    ring
  have hi1 : IntegrableOn (excessDensity τ) puncturedPlane :=
    Integrable.mono' hG1.integrableOn ((continuousOn_excessDensity hτ).aestronglyMeasurable measurableSet_puncturedPlane)
      (ae_restrict_of_forall_mem measurableSet_puncturedPlane fun z hz => by
        rw [Real.norm_eq_abs]; exact abs_excessDensity_le hτ hz)
  have hi2 : IntegrableOn (fun z => Real.exp (2 * (warpedMetric τ).logConformalFactor z) / (warpedMetric τ).fiberWarpProduct z) puncturedPlane :=
    Integrable.mono' hG2.integrableOn ((continuousOn_exp_div_fiberWarpProduct hτ).aestronglyMeasurable measurableSet_puncturedPlane)
      (ae_restrict_of_forall_mem measurableSet_puncturedPlane fun z hz => by
        rw [Real.norm_eq_abs, abs_of_nonneg (exp_div_fiberWarpProduct_nonneg_and_le hτ hz).1]; exact (exp_div_fiberWarpProduct_nonneg_and_le hτ hz).2)
  refine ⟨hi1, ?_, fun z hz => excessDensity_eq_zero_of_one_lt_norm hτ hz, continuousOn_excessDensity hτ, hi2, ?_⟩
  · refine ((setIntegral_mono_on hi1 hG1.integrableOn measurableSet_puncturedPlane fun z hz =>
      (le_abs_self _).trans (abs_excessDensity_le hτ hz)).trans ?_).trans (le_max_left _ _)
    exact setIntegral_le_integral hG1 (Eventually.of_forall fun z =>
      mul_nonneg (by unfold derivBoundConstant; positivity) (normRpowNegTwoThirdsOnDisc_nonneg z))
  · refine ((setIntegral_mono_on hi2 hG2.integrableOn measurableSet_puncturedPlane fun z hz =>
      (exp_div_fiberWarpProduct_nonneg_and_le hτ hz).2).trans ?_).trans (le_max_right _ _)
    exact setIntegral_le_integral hG2 (Eventually.of_forall fun z =>
      add_nonneg (normRpowNegTwoThirdsOnDisc_nonneg z) (mul_nonneg interpolatedMetricConstant_nonneg (inv_pos.2 (mul_pos (Real.cosh_pos _) (Real.cosh_pos _))).le))

instance instFactExcessDensityBounds [Fact InterpolatedMetricFamilyProperties] [Fact WarpedCurvatureDivergenceFormulas] : Fact ExcessDensityBounds := ⟨excessDensityBounds_of_metricFamily⟩

end MonopoleEquations
