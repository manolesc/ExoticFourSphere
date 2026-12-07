import MonopoleEquations.WeightedAnalysis.InnerDiscAnnulusEstimates
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane
namespace PuncturedPlaneCutoffEstimates

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem integrable_indicator_middleAnnulus_norm_sq [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] {f : ℂ → W} (hf : IsRapidlyDecaying f) :
    Integrable (middleAnnulus.indicator fun z => ‖f z‖ ^ 2) := by
  have hJ := integrable_weightedJetDensity hf
  have hfc : ContinuousOn f originComplement := (hf 0).contDiffOn.continuousOn
  refine hJ.mono' ((aestronglyMeasurable_of_continuousOn_puncturedPlane (hfc.norm.pow 2)).indicator measurableSet_middleAnnulus) ?_
  filter_upwards [ae_mem_puncturedPlane] with z hz
  by_cases ht : z ∈ middleAnnulus
  · rw [Set.indicator_of_mem ht, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact norm_sq_le_weightedJetDensity f z
  · rw [Set.indicator_of_notMem ht, norm_zero]; exact weightedJetDensity_nonneg f z

theorem norm_fderiv_smul_sq_le_indicator {φ : ℂ → ℝ} {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ z ∈ originComplement, 1 / 8 ≤ ‖z‖ → ‖fderiv ℝ φ z‖ ^ 2 ≤ K)
    (hmid : ∀ z, fderiv ℝ φ z ≠ 0 → z ∈ middleAnnulus) (f : ℂ → W) {z : ℂ} (hz : z ∈ originComplement) (v : ℂ) :
    ‖fderiv ℝ φ z v • f z‖ ^ 2 ≤ K * ‖v‖ ^ 2 * middleAnnulus.indicator (fun z => ‖f z‖ ^ 2) z := by
  by_cases hd0 : fderiv ℝ φ z = 0
  · rw [hd0]
    have := Set.indicator_nonneg (s := middleAnnulus) (f := fun z => ‖f z‖ ^ 2) (fun _ _ => by positivity) z
    have e : ‖(0 : ℂ →L[ℝ] ℝ) v • f z‖ ^ 2 = 0 := by simp
    rw [e]; positivity
  · have hm := hmid z hd0
    rw [Set.indicator_of_mem hm, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have e1 : |fderiv ℝ φ z v| ≤ ‖fderiv ℝ φ z‖ * ‖v‖ := by
      rw [← Real.norm_eq_abs]; exact (fderiv ℝ φ z).le_opNorm v
    have e2 : (fderiv ℝ φ z v) ^ 2 ≤ K * ‖v‖ ^ 2 := by
      rw [← sq_abs]
      calc |fderiv ℝ φ z v| ^ 2 ≤ (‖fderiv ℝ φ z‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) e1 2
        _ = ‖fderiv ℝ φ z‖ ^ 2 * ‖v‖ ^ 2 := by ring
        _ ≤ K * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (hK z hz hm.1) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right e2 (sq_nonneg _)

theorem mem_middleAnnulus_of_fderiv_innerCutoff_ne_zero [Fact ScaleFunctionsProperties] (z : ℂ) (h : fderiv ℝ innerCutoff z ≠ 0) : z ∈ middleAnnulus := by
  by_cases hc : ‖z‖ < 1 / 8 ∨ 1 / 4 < ‖z‖
  · exact absurd (fderiv_innerCutoff_eq_zero hc) h
  · push Not at hc
    exact ⟨hc.1, by linarith [hc.2]⟩

theorem mem_middleAnnulus_of_fderiv_outerCutoff_ne_zero [Fact ScaleFunctionsProperties] (z : ℂ) (h : fderiv ℝ outerCutoff z ≠ 0) : z ∈ middleAnnulus := by
  by_cases hc : ‖z‖ < 1 ∨ 2 < ‖z‖
  · exact absurd (fderiv_outerCutoff_eq_zero hc) h
  · push Not at hc
    exact ⟨by linarith [hc.1], hc.2⟩

theorem integral_innerCutoff_smul_le [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ z ∈ originComplement, 1 / 8 ≤ ‖z‖ → ‖fderiv ℝ innerCutoff z‖ ^ 2 ≤ K) (η : ℝ) {f : ℂ → W} (hf : IsRapidlyDecaying f) :
    ∫ z, ‖fderiv ℝ (fun w => innerCutoff w • f w) z z + η • (innerCutoff z • f z)‖ ^ 2 / ‖z‖ ^ 2 ≤
      2 * (∫ z in innerDisc, ‖fderiv ℝ f z z + η • f z‖ ^ 2 / lengthScale z ^ 2) +
        2 * K * ∫ z in middleAnnulus, ‖f z‖ ^ 2 := by
  obtain ⟨-, -, -, -, -, hell, -⟩ := (Fact.out : ScaleFunctionsProperties)
  have hJ := integrable_weightedJetDensity hf
  have hsm := (hf 0).contDiffOn
  have hfc : ContinuousOn f originComplement := hsm.continuousOn
  have hDc : ContinuousOn (fderiv ℝ f) originComplement := hsm.continuousOn_fderiv_of_isOpen isOpen_puncturedPlane (by simp)
  have hec : ContinuousOn (fun z => lengthScale z ^ 2) originComplement := hell.contDiffOn.continuousOn.pow 2
  have he0 : ∀ z ∈ originComplement, lengthScale z ^ 2 ≠ 0 := fun z _ => pow_ne_zero 2 (lengthScale_pos z).ne'
  set T : ℂ → ℝ := fun z => ‖fderiv ℝ f z z + η • f z‖ ^ 2 / lengthScale z ^ 2 with hT
  have iT : Integrable (innerDisc.indicator T) := by
    refine (hJ.const_mul (2 + 2 * η ^ 2)).mono' ((aestronglyMeasurable_of_continuousOn_puncturedPlane
      ((((hDc.clm_apply continuousOn_id).add (hfc.const_smul η)).norm.pow 2).div hec he0)).indicator
        measurableSet_innerDisc) ?_
    filter_upwards [ae_mem_puncturedPlane] with z hz
    by_cases ht : z ∈ innerDisc
    · rw [Set.indicator_of_mem ht, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      simp only [hT]
      rw [lengthScale_eq_norm_of_norm_lt hz ht]
      have e := norm_apply_add_smul_sq_div_le (fderiv ℝ f z) (f z) η hz
      have e1 := norm_fderiv_sq_le_weightedJetDensity f z
      have e2 : ‖f z‖ ^ 2 / ‖z‖ ^ 2 ≤ weightedJetDensity f z := by rw [← lengthScale_eq_norm_of_norm_lt hz ht]; exact norm_sq_div_lengthScale_sq_le_weightedJetDensity f z
      nlinarith [mul_le_mul_of_nonneg_left e2 (sq_nonneg η)]
    · rw [Set.indicator_of_notMem ht, norm_zero]; exact mul_nonneg (by positivity) (weightedJetDensity_nonneg f z)
  have iM' := integrable_indicator_middleAnnulus_norm_sq hf
  rw [← integral_indicator measurableSet_innerDisc, ← integral_indicator measurableSet_middleAnnulus, ← integral_const_mul,
    ← integral_const_mul, ← integral_add (iT.const_mul _) (iM'.const_mul _)]
  refine integral_mono_of_nonneg (Eventually.of_forall fun z => by simp only [Pi.zero_apply]; positivity)
    ((iT.const_mul _).add (iM'.const_mul _)) ?_
  filter_upwards [ae_mem_puncturedPlane] with z hz
  have hd := fderiv_smul_apply (contDiff_innerCutoff.differentiable (by simp) z) (differentiableAt_of_isRapidlyDecaying hf hz) z
  rw [hd]
  have e0 : innerCutoff z • fderiv ℝ f z z + fderiv ℝ innerCutoff z z • f z + η • (innerCutoff z • f z) =
      innerCutoff z • (fderiv ℝ f z z + η • f z) + fderiv ℝ innerCutoff z z • f z := by module
  rw [e0]
  have htp : 0 < ‖z‖ ^ 2 := by have := norm_pos_iff.mpr hz; positivity
  have s1 := norm_add_sq_le (innerCutoff z • (fderiv ℝ f z z + η • f z)) (fderiv ℝ innerCutoff z z • f z)
  have b1 : ‖innerCutoff z • (fderiv ℝ f z z + η • f z)‖ ^ 2 / ‖z‖ ^ 2 ≤ innerDisc.indicator T z := by
    by_cases ht : z ∈ innerDisc
    · rw [Set.indicator_of_mem ht]; simp only [hT]
      rw [lengthScale_eq_norm_of_norm_lt hz ht, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      obtain ⟨a, b, -, -⟩ := innerCutoff_spec z
      gcongr
      nlinarith [mul_le_mul_of_nonneg_right (pow_le_one₀ a b : innerCutoff z ^ 2 ≤ 1)
        (sq_nonneg ‖fderiv ℝ f z z + η • f z‖)]
    · rw [Set.indicator_of_notMem ht, (innerCutoff_spec z).2.2.2 (not_lt.mp ht), zero_smul, norm_zero]; simp
  have b2 := norm_fderiv_smul_sq_le_indicator hK0 hK mem_middleAnnulus_of_fderiv_innerCutoff_ne_zero f hz z
  have b3 : ‖fderiv ℝ innerCutoff z z • f z‖ ^ 2 / ‖z‖ ^ 2 ≤ K * middleAnnulus.indicator (fun z => ‖f z‖ ^ 2) z := by
    rw [div_le_iff₀ htp]; linarith
  calc _ ≤ (2 * ‖innerCutoff z • (fderiv ℝ f z z + η • f z)‖ ^ 2 + 2 * ‖fderiv ℝ innerCutoff z z • f z‖ ^ 2) / ‖z‖ ^ 2 := by
        gcongr
    _ = 2 * (‖innerCutoff z • (fderiv ℝ f z z + η • f z)‖ ^ 2 / ‖z‖ ^ 2) +
        2 * (‖fderiv ℝ innerCutoff z z • f z‖ ^ 2 / ‖z‖ ^ 2) := by ring
    _ ≤ _ := by nlinarith [b1, b3]

end PuncturedPlaneCutoffEstimates
end MonopoleEquations
