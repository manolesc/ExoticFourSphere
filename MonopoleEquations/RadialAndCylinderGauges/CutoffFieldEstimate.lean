import MonopoleEquations.RadialAndCylinderGauges.LinearizedOperatorComponents
import MonopoleEquations.RadialAndCylinderGauges.InnerAnnulusWeightIntegral
open scoped ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace AnnularCutoffEstimates
open PlanarFieldEquations

lemma hyperbolicPlaneProductMetric_isSmoothPositiveOn_univ : hyperbolicPlaneProductMetric.IsSmoothPositiveOn Set.univ where
  isOpen := isOpen_univ
  contDiffOn_logConformalFactor := contDiffOn_const
  contDiffOn_firstFiberWarp := (Real.contDiff_cosh.comp Complex.reCLM.contDiff).contDiffOn
  contDiffOn_secondFiberWarp := (Real.contDiff_cosh.comp Complex.imCLM.contDiff).contDiffOn
  fiberWarps_pos := fun z _ => ⟨Real.cosh_pos _, Real.cosh_pos _⟩

lemma one_le_coshWeight (z : ℂ) : 1 ≤ coshWeight z := by
  unfold coshWeight; have := Real.one_le_cosh z.re; have := Real.one_le_cosh z.im; nlinarith
lemma coshWeight_nonneg (z : ℂ) : 0 ≤ coshWeight z := le_trans zero_le_one (one_le_coshWeight z)
lemma continuous_coshWeight : Continuous coshWeight :=
  (Real.continuous_cosh.comp Complex.continuous_re).mul (Real.continuous_cosh.comp Complex.continuous_im)
lemma coshWeight_le_cosh_one_sq_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : coshWeight z ≤ Real.cosh 1 ^ 2 := by
  unfold coshWeight
  have h1 : Real.cosh z.re ≤ Real.cosh 1 := Real.cosh_le_cosh.2 (by
    rw [abs_one]; exact (Complex.abs_re_le_norm z).trans hz)
  have h2 : Real.cosh z.im ≤ Real.cosh 1 := Real.cosh_le_cosh.2 (by
    rw [abs_one]; exact (Complex.abs_im_le_norm z).trans hz)
  have := Real.cosh_pos z.re; have := Real.cosh_pos z.im
  nlinarith

lemma symbolBoundConstant_nonneg : 0 ≤ symbolBoundConstant := by unfold symbolBoundConstant; positivity

def cutoffField (N : ℝ) (v : ℂ → FieldSpace) (z : ℂ) : FieldSpace := annularCutoff N z • v z

lemma contDiff_cutoffField {N : ℝ} (hN : 0 < N) {v : ℂ → FieldSpace} (hv : ContDiffOn ℝ ∞ v puncturedPlane) : ContDiff ℝ ∞ (cutoffField N v) := by
  rw [contDiff_iff_contDiffAt]; intro z
  by_cases h0 : z = 0
  · subst h0
    have : cutoffField N v =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [ball_mem_nhds (0 : ℂ) (Real.exp_pos (-2 * N))] with x hx
      simp only [cutoffField, annularCutoff_eq_zero_of_norm_le_exp hN (le_of_lt (by simpa using hx)), zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq this
  · exact ((contDiff_annularCutoff hN).contDiffAt).smul (hv.contDiffAt (isOpen_compl_singleton.mem_nhds h0))

lemma cutoffField_eq_zero_of_not_mem_closedBall {N : ℝ} (v : ℂ → FieldSpace) {z : ℂ} (hz : z ∉ closedBall (0 : ℂ) (N + 2)) : cutoffField N v z = 0 := by
  rw [mem_closedBall, dist_zero_right, not_le] at hz
  simp [cutoffField, annularCutoff_eq_zero_of_le_norm (le_of_lt hz)]

lemma hasCompactSupport_cutoffField {N : ℝ} (v : ℂ → FieldSpace) : HasCompactSupport (cutoffField N v) :=
  HasCompactSupport.intro (isCompact_closedBall 0 (N + 2)) fun _ hz => cutoffField_eq_zero_of_not_mem_closedBall v hz

lemma integrable_norm_cutoffField_sq_mul_coshWeight {N : ℝ} (hN : 0 < N) {v : ℂ → FieldSpace} (hv : ContDiffOn ℝ ∞ v puncturedPlane) :
    Integrable fun z => ‖cutoffField N v z‖ ^ 2 * coshWeight z := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (((contDiff_cutoffField hN hv).continuous.norm).pow 2).mul continuous_coshWeight
  · exact HasCompactSupport.intro (isCompact_closedBall 0 (N + 2)) fun _ hz => by
      simp [cutoffField_eq_zero_of_not_mem_closedBall v hz]

lemma integral_linearizedEquations_cutoffField_le (hL : LinearizationCoordFormulas) (hsd : ContDiff ℝ ∞ hyperbolicProductSeed) (t : GaugeFactor 2 2 → ℝ) {v : ℂ → FieldSpace}
    (hv : ContDiffOn ℝ ∞ v puncturedPlane)
    (hker : ∀ z ∈ puncturedPlane, linearizedEquations t hyperbolicPlaneProductMetric hyperbolicProductSeed v z = 0 ∧ gaugeFixingCondition t hyperbolicPlaneProductMetric hyperbolicProductSeed v z = 0) {Cv : ℝ}
    (hCv : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ‖v z‖ ≤ Cv)
    (hI : IntegrableOn (fun z => ‖v z‖ ^ 2 * coshWeight z) {z : ℂ | 1 / 2 ≤ ‖z‖}) {C : ℝ}
    (hC : ∀ s, |deriv smoothStepDown s| ≤ C) {N : ℝ} (hN : 1 ≤ N) :
    ∫ z, (‖linearizedEquations t hyperbolicPlaneProductMetric hyperbolicProductSeed (cutoffField N v) z‖ ^ 2 + ‖gaugeFixingCondition t hyperbolicPlaneProductMetric hyperbolicProductSeed (cutoffField N v) z‖ ^ 2) * coshWeight z ≤
      4 * symbolBoundConstant * C ^ 2 * (Cv ^ 2 * Real.cosh 1 ^ 2 * (2 * volume.real (ball (0 : ℂ) 1) / N) +
        ∫ z in {z : ℂ | N ≤ ‖z‖}, ‖v z‖ ^ 2 * coshWeight z) := by
  have hN0 : 0 < N := by linarith
  set S := {z : ℂ | N ≤ ‖z‖} with hSdef
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  set M := Cv ^ 2 * Real.cosh 1 ^ 2 with hM
  set f : ℂ → ℝ := fun z => ‖v z‖ ^ 2 * coshWeight z with hf
  have hIS : IntegrableOn f S := hI.mono_set fun z hz => le_trans (by linarith) (show N ≤ ‖z‖ from hz)
  have hG1 : Integrable fun z : ℂ => M * innerAnnulusWeight N ‖z‖ := (integrable_innerAnnulusWeight_norm hN0).const_mul M
  have hG2 : Integrable (S.indicator f) := (integrable_indicator_iff hS).2 hIS
  have hGi : Integrable fun z : ℂ => 4 * symbolBoundConstant * C ^ 2 * (M * innerAnnulusWeight N ‖z‖ + S.indicator f z) :=
    (hG1.add hG2).const_mul _
  have hGint : ∫ z, 4 * symbolBoundConstant * C ^ 2 * (M * innerAnnulusWeight N ‖z‖ + S.indicator f z) =
      4 * symbolBoundConstant * C ^ 2 * (M * (2 * volume.real (ball (0 : ℂ) 1) / N) + ∫ z in S, f z) := by
    rw [integral_const_mul, integral_add hG1 hG2, integral_const_mul, integral_innerAnnulusWeight_norm hN0, integral_indicator hS]
  rw [← hGint]
  refine integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (by positivity) (coshWeight_nonneg z)) hGi ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℂ))] with z hz
  have hz0 : z ≠ 0 := hz
  have hvd : DifferentiableAt ℝ v z :=
    (hv.contDiffAt (isOpen_compl_singleton.mem_nhds hz0)).differentiableAt (by simp)
  have p := norm_sq_linearized_add_gaugeFixing_smul_le hL hyperbolicPlaneProductMetric_isSmoothPositiveOn_univ t v (annularCutoff N) z (hsd.differentiable (by simp) z) hvd
    ((contDiff_annularCutoff hN0).differentiable (by simp) z) (hker z hz0).1 (hker z hz0).2
  have g := sq_derivs_annularCutoff_le_annulusWeights hN0 hC hz0
  have hq : 0 ≤ f z := mul_nonneg (sq_nonneg _) (coshWeight_nonneg z)
  have hA : innerAnnulusWeight N ‖z‖ * f z ≤ innerAnnulusWeight N ‖z‖ * M := by
    by_cases h : innerAnnulusWeight N ‖z‖ = 0
    · rw [h, zero_mul, zero_mul]
    · have hm : ‖z‖ ∈ Set.Icc (Real.exp (-2 * N)) (Real.exp (-N)) := by
        by_contra hm; exact h (Set.indicator_of_notMem hm _)
      have hle : ‖z‖ ≤ 1 := hm.2.trans (by rw [Real.exp_le_one_iff]; linarith)
      have h1 : ‖v z‖ ^ 2 ≤ Cv ^ 2 := by
        have := hCv z hz0 hle
        exact pow_le_pow_left₀ (norm_nonneg _) this 2
      have h2 := coshWeight_le_cosh_one_sq_of_norm_le_one hle
      have : f z ≤ M := mul_le_mul h1 h2 (coshWeight_nonneg z) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left this (innerAnnulusWeight_nonneg _ _)
  have hB : outerAnnulusIndicator N ‖z‖ * f z ≤ S.indicator f z := by
    by_cases h : outerAnnulusIndicator N ‖z‖ = 0
    · rw [h, zero_mul]; exact Set.indicator_nonneg (fun x _ => mul_nonneg (sq_nonneg _) (coshWeight_nonneg x)) z
    · have hm : ‖z‖ ∈ Set.Icc (N + 1) (N + 2) := by
        by_contra hm; exact h (Set.indicator_of_notMem hm _)
      have e1 : outerAnnulusIndicator N ‖z‖ = 1 := by unfold outerAnnulusIndicator; rw [Set.indicator_of_mem hm]; rfl
      have hzS : z ∈ S := show N ≤ ‖z‖ by linarith [hm.1]
      rw [e1, one_mul, Set.indicator_of_mem hzS]
  have hK := symbolBoundConstant_nonneg
  have hC2 : 0 ≤ 4 * symbolBoundConstant * C ^ 2 := by positivity
  have hAn := innerAnnulusWeight_nonneg N ‖z‖
  have hBn := outerAnnulusIndicator_nonneg N ‖z‖
  rw [show cutoffField N v = fun x => annularCutoff N x • v x from rfl]
  calc (‖linearizedEquations t hyperbolicPlaneProductMetric hyperbolicProductSeed (fun x => annularCutoff N x • v x) z‖ ^ 2 + ‖gaugeFixingCondition t hyperbolicPlaneProductMetric hyperbolicProductSeed (fun x => annularCutoff N x • v x) z‖ ^ 2) * coshWeight z
      ≤ (symbolBoundConstant * (derivAlongReal (annularCutoff N) z ^ 2 + derivAlongImag (annularCutoff N) z ^ 2) * ‖v z‖ ^ 2) * coshWeight z :=
        mul_le_mul_of_nonneg_right p (coshWeight_nonneg z)
    _ = symbolBoundConstant * (derivAlongReal (annularCutoff N) z ^ 2 + derivAlongImag (annularCutoff N) z ^ 2) * f z := by simp only [hf]; ring
    _ ≤ symbolBoundConstant * (4 * C ^ 2 * (innerAnnulusWeight N ‖z‖ + outerAnnulusIndicator N ‖z‖)) * f z := by gcongr
    _ = 4 * symbolBoundConstant * C ^ 2 * (innerAnnulusWeight N ‖z‖ * f z + outerAnnulusIndicator N ‖z‖ * f z) := by ring
    _ ≤ 4 * symbolBoundConstant * C ^ 2 * (innerAnnulusWeight N ‖z‖ * M + S.indicator f z) := by gcongr
    _ = 4 * symbolBoundConstant * C ^ 2 * (M * innerAnnulusWeight N ‖z‖ + S.indicator f z) := by ring

end AnnularCutoffEstimates
end MonopoleEquations
