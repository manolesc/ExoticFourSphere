import MonopoleEquations.WeightedAnalysis.FarIntegrandComparison
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane
namespace PuncturedPlaneCutoffEstimates

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem integral_farIntegrand_outerCutoff_smul_le [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ z ∈ originComplement, 1 / 8 ≤ ‖z‖ → ‖fderiv ℝ outerCutoff z‖ ^ 2 ≤ K) {f : ℂ → W} (hf : IsRapidlyDecaying f) :
    ∫ z, farIntegrand (fun w => outerCutoff w • f w) z ≤ 2 * (∫ z in outsideUnitDisk, farIntegrand f z) + 4 * K * ∫ z in middleAnnulus, ‖f z‖ ^ 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, htr, hti, -⟩ := (Fact.out : WeightClassProperties)
  have hJ := integrable_weightedJetDensity hf
  have hsm := (hf 0).contDiffOn
  have hfc : ContinuousOn f originComplement := hsm.continuousOn
  have hDc : ContinuousOn (fderiv ℝ f) originComplement := hsm.continuousOn_fderiv_of_isOpen isOpen_puncturedPlane (by simp)
  have iF : Integrable (outsideUnitDisk.indicator (farIntegrand f)) := by
    refine (hJ.const_mul 6).mono' ((aestronglyMeasurable_of_continuousOn_puncturedPlane
      ((((hDc.clm_apply continuousOn_const).sub ((htr.contDiffOn.continuousOn.div_const 2).smul hfc)).norm.pow 2).add
       (((hDc.clm_apply continuousOn_const).sub ((hti.contDiffOn.continuousOn.div_const 2).smul hfc)).norm.pow 2))).indicator
        measurableSet_outsideUnitDisk) ?_
    filter_upwards [ae_mem_puncturedPlane] with z hz
    by_cases ht : z ∈ outsideUnitDisk
    · rw [Set.indicator_of_mem ht, Real.norm_eq_abs, abs_of_nonneg (by unfold farIntegrand; positivity)]
      have e1 := norm_apply_sub_smul_sq_le (fderiv ℝ f z) (v := 1) (by simp) (f z) (tanh_sq_le_one z.re)
      have e2 := norm_apply_sub_smul_sq_le (fderiv ℝ f z) (v := Complex.I) (by simp) (f z) (tanh_sq_le_one z.im)
      have e3 := norm_fderiv_sq_le_weightedJetDensity f z
      have e4 := norm_sq_le_weightedJetDensity f z
      unfold farIntegrand; nlinarith
    · rw [Set.indicator_of_notMem ht, norm_zero]; exact mul_nonneg (by norm_num) (weightedJetDensity_nonneg f z)
  have iM' := integrable_indicator_middleAnnulus_norm_sq hf
  rw [← integral_indicator measurableSet_outsideUnitDisk, ← integral_indicator measurableSet_middleAnnulus, ← integral_const_mul,
    ← integral_const_mul, ← integral_add (iF.const_mul _) (iM'.const_mul _)]
  refine integral_mono_of_nonneg (Eventually.of_forall fun z => by
    simp only [Pi.zero_apply]; unfold farIntegrand; positivity) ((iF.const_mul _).add (iM'.const_mul _)) ?_
  filter_upwards [ae_mem_puncturedPlane] with z hz
  have hpd := contDiff_outerCutoff.differentiable (by simp) z
  have hfd := differentiableAt_of_isRapidlyDecaying hf hz
  have key : ∀ (v : ℂ) (T : ℝ), ‖v‖ = 1 →
      ‖fderiv ℝ (fun w => outerCutoff w • f w) z v - T • (outerCutoff z • f z)‖ ^ 2 ≤
        2 * (outerCutoff z ^ 2 * ‖fderiv ℝ f z v - T • f z‖ ^ 2) +
          2 * (K * middleAnnulus.indicator (fun z => ‖f z‖ ^ 2) z) := by
    intro v T hv
    rw [fderiv_smul_apply hpd hfd v]
    have e0 : outerCutoff z • fderiv ℝ f z v + fderiv ℝ outerCutoff z v • f z - T • (outerCutoff z • f z) =
        outerCutoff z • (fderiv ℝ f z v - T • f z) + fderiv ℝ outerCutoff z v • f z := by module
    rw [e0]
    have s1 := norm_add_sq_le (outerCutoff z • (fderiv ℝ f z v - T • f z)) (fderiv ℝ outerCutoff z v • f z)
    have b2 := norm_fderiv_smul_sq_le_indicator hK0 hK mem_middleAnnulus_of_fderiv_outerCutoff_ne_zero f hz v
    rw [norm_smul (outerCutoff z), mul_pow, Real.norm_eq_abs, sq_abs] at s1
    rw [hv, one_pow, mul_one] at b2
    linarith
  have k1 := key 1 (Real.tanh z.re / 2) (by simp)
  have k2 := key Complex.I (Real.tanh z.im / 2) (by simp)
  have hF0 : 0 ≤ farIntegrand f z := by unfold farIntegrand; positivity
  have b1 : outerCutoff z ^ 2 * farIntegrand f z ≤ outsideUnitDisk.indicator (farIntegrand f) z := by
    by_cases ht : z ∈ outsideUnitDisk
    · rw [Set.indicator_of_mem ht]; obtain ⟨a, b, -, -⟩ := outerCutoff_spec z
      have : outerCutoff z ^ 2 ≤ 1 := pow_le_one₀ a b
      nlinarith
    · rw [Set.indicator_of_notMem ht, (outerCutoff_spec z).2.2.1 (not_lt.mp ht)]; simp
  have q1 : farIntegrand (fun w => outerCutoff w • f w) z =
      ‖fderiv ℝ (fun w => outerCutoff w • f w) z 1 - (Real.tanh z.re / 2) • (outerCutoff z • f z)‖ ^ 2 +
      ‖fderiv ℝ (fun w => outerCutoff w • f w) z Complex.I - (Real.tanh z.im / 2) • (outerCutoff z • f z)‖ ^ 2 := rfl
  have q2 : farIntegrand f z = ‖fderiv ℝ f z 1 - (Real.tanh z.re / 2) • f z‖ ^ 2 +
      ‖fderiv ℝ f z Complex.I - (Real.tanh z.im / 2) • f z‖ ^ 2 := rfl
  show farIntegrand (fun w => outerCutoff w • f w) z ≤ 2 * outsideUnitDisk.indicator (farIntegrand f) z +
    4 * K * middleAnnulus.indicator (fun z => ‖f z‖ ^ 2) z
  rw [q1]; rw [q2] at b1
  nlinarith [k1, k2, b1]

end PuncturedPlaneCutoffEstimates
end MonopoleEquations
