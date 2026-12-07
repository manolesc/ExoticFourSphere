import MonopoleEquations.WeightedAnalysis.OuterCutoffIntegralBound
import MonopoleEquations.WeightedAnalysis.MollifiersAndCoercivity
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane
namespace PuncturedPlaneCutoffEstimates

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem weightedNormSq_le_inner_add_middle_add_outer [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact IntegralDerivVanishes] {f : ℂ → W} (hf : IsRapidlyDecaying f) :
    weightedNormSq 0 0 f ≤ (∫ z, ‖innerCutoff z • f z‖ ^ 2 / ‖z‖ ^ 2) + 64 * (∫ z in middleAnnulus, ‖f z‖ ^ 2) +
      ∫ z, ‖outerCutoff z • f z‖ ^ 2 := by
  obtain ⟨-, -, h3, h4, -⟩ := (Fact.out : ScaleFunctionsProperties)
  have hg := isRapidlyDecaying_smul isScaledDerivBounded_innerCutoff hf
  have hk := isRapidlyDecaying_smul isScaledDerivBounded_outerCutoff hf
  obtain ⟨ig, -, -⟩ := sq_mul_integral_div_norm_sq_le_of_small_support (1 : ℝ) hg (fun z hz => by simp [(innerCutoff_spec z).2.2.2 hz])
  obtain ⟨ik, -, -⟩ := integral_norm_sq_div_two_le_integral_farIntegrand hk (fun z hz => by simp [(outerCutoff_spec z).2.2.1 hz])
  have iM' := integrable_indicator_middleAnnulus_norm_sq hf
  have hw : weightedNormSq 0 0 f = ∫ z, ‖f z‖ ^ 2 / lengthScale z ^ 2 := by
    unfold weightedNormSq
    congr 1; funext z
    simp [weightedNormIntegrand, scaledJetNormSq]
  have i12 : Integrable (fun z => ‖innerCutoff z • f z‖ ^ 2 / ‖z‖ ^ 2 +
      64 * middleAnnulus.indicator (fun z => ‖f z‖ ^ 2) z) := ig.add (iM'.const_mul _)
  rw [hw, ← integral_indicator measurableSet_middleAnnulus, ← integral_const_mul, ← integral_add ig (iM'.const_mul _),
    ← integral_add i12 ik]
  refine integral_mono_of_nonneg (Eventually.of_forall fun z => by simp only [Pi.zero_apply]; positivity)
    (i12.add ik) ?_
  filter_upwards [ae_mem_puncturedPlane] with z hz
  have hl := lengthScale_pos z
  have hIn : 0 ≤ middleAnnulus.indicator (fun z => ‖f z‖ ^ 2) z :=
    Set.indicator_nonneg (fun _ _ => by positivity) z
  have hA : 0 ≤ ‖innerCutoff z • f z‖ ^ 2 / ‖z‖ ^ 2 := by positivity
  have hB : 0 ≤ ‖outerCutoff z • f z‖ ^ 2 := by positivity
  show ‖f z‖ ^ 2 / lengthScale z ^ 2 ≤ ‖innerCutoff z • f z‖ ^ 2 / ‖z‖ ^ 2 +
    64 * middleAnnulus.indicator (fun z => ‖f z‖ ^ 2) z + ‖outerCutoff z • f z‖ ^ 2
  by_cases c1 : ‖z‖ < 1 / 8
  · rw [(innerCutoff_spec z).2.2.1 c1.le, one_smul, ← lengthScale_eq_norm_of_norm_lt hz (by linarith)]
    linarith
  by_cases c2 : ‖z‖ ≤ 2
  · have hm : z ∈ middleAnnulus := ⟨not_lt.mp c1, c2⟩
    rw [Set.indicator_of_mem hm]
    have e3 : 1 / 8 ≤ lengthScale z := le_trans (le_min (not_lt.mp c1) (by norm_num)) (h4 z hz).2.1
    have : ‖f z‖ ^ 2 / lengthScale z ^ 2 ≤ 64 * ‖f z‖ ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : (1 / 8) ^ 2 ≤ lengthScale z ^ 2 := pow_le_pow_left₀ (by norm_num) e3 2
      nlinarith [sq_nonneg ‖f z‖]
    linarith
  · have c3 : 2 ≤ ‖z‖ := (not_le.mp c2).le
    rw [(outerCutoff_spec z).2.2.2 c3, one_smul, ((h3 z).2.2.2.2.2.2 (by linarith)).1]
    simp only [one_pow, div_one]
    linarith

end PuncturedPlaneCutoffEstimates

open PuncturedPlaneCutoffEstimates in
theorem weightedL2BoundTwoEnds [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact IntegralDerivVanishes] : WeightedL2BoundTwoEnds := by
  intro W _ _ _ η hη
  obtain ⟨K1, hK10, hK1⟩ := exists_norm_fderiv_sq_le_of_isScaledDerivBounded isScaledDerivBounded_innerCutoff
  obtain ⟨K2, hK20, hK2⟩ := exists_norm_fderiv_sq_le_of_isScaledDerivBounded isScaledDerivBounded_outerCutoff
  refine ⟨2 / η ^ 2 + 2 * K1 / η ^ 2 + 68 + 8 * K2, fun f hf => ?_⟩
  have hg := isRapidlyDecaying_smul isScaledDerivBounded_innerCutoff hf
  have hk := isRapidlyDecaying_smul isScaledDerivBounded_outerCutoff hf
  obtain ⟨-, -, tl⟩ := sq_mul_integral_div_norm_sq_le_of_small_support η hg (fun z hz => by simp [(innerCutoff_spec z).2.2.2 hz])
  obtain ⟨-, -, fl⟩ := integral_norm_sq_div_two_le_integral_farIntegrand hk (fun z hz => by simp [(outerCutoff_spec z).2.2.1 hz])
  have sp := weightedNormSq_le_inner_add_middle_add_outer hf
  have tu := integral_innerCutoff_smul_le hK10 hK1 η hf
  have fu := integral_farIntegrand_outerCutoff_smul_le hK20 hK2 hf
  set A := ∫ z in {z : ℂ | ‖z‖ < 1 / 4}, ‖fderiv ℝ f z z + η • f z‖ ^ 2 / lengthScale z ^ 2 with hAdef
  set B := ∫ z in outsideUnitDisk, (‖fderiv ℝ f z 1 - (Real.tanh z.re / 2) • f z‖ ^ 2 +
      ‖fderiv ℝ f z Complex.I - (Real.tanh z.im / 2) • f z‖ ^ 2) with hBdef
  set M := ∫ z in {z : ℂ | 1 / 8 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}, ‖f z‖ ^ 2 with hMdef
  have tu' : ∫ z, ‖fderiv ℝ (fun w => innerCutoff w • f w) z z + η • (innerCutoff z • f z)‖ ^ 2 / ‖z‖ ^ 2 ≤
      2 * A + 2 * K1 * M := tu
  have fu' : ∫ z, farIntegrand (fun w => outerCutoff w • f w) z ≤ 2 * B + 4 * K2 * M := fu
  have sp' : weightedNormSq 0 0 f ≤ (∫ z, ‖innerCutoff z • f z‖ ^ 2 / ‖z‖ ^ 2) + 64 * M + ∫ z, ‖outerCutoff z • f z‖ ^ 2 := sp
  have hA : 0 ≤ A := setIntegral_nonneg (measurableSet_lt measurable_norm measurable_const)
    (fun z _ => by positivity)
  have hB : 0 ≤ B := setIntegral_nonneg measurableSet_outsideUnitDisk (fun z _ => by positivity)
  have hM : 0 ≤ M := setIntegral_nonneg measurableSet_middleAnnulus (fun z _ => by positivity)
  have hη2 : 0 < η ^ 2 := by positivity
  set gI := ∫ z, ‖innerCutoff z • f z‖ ^ 2 / ‖z‖ ^ 2
  set kI := ∫ z, ‖outerCutoff z • f z‖ ^ 2
  have h1 : gI ≤ 2 / η ^ 2 * A + 2 * K1 / η ^ 2 * M := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hη2]
    have : η ^ 2 * gI ≤ 2 * A + 2 * K1 * M := le_trans tl tu'
    linarith
  have h2 : kI ≤ 4 * B + 8 * K2 * M := by
    have : kI / 2 ≤ 2 * B + 4 * K2 * M := le_trans fl fu'
    linarith
  have ha : 0 ≤ 2 / η ^ 2 := by positivity
  have hb : 0 ≤ 2 * K1 / η ^ 2 := by positivity
  nlinarith [mul_nonneg ha hB, mul_nonneg ha hM, mul_nonneg hb hA, mul_nonneg hb hB,
    mul_nonneg hK20 hA, mul_nonneg hK20 hB]

instance instFactWeightedL2BoundTwoEnds
    [Fact ScaleFunctionsProperties] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact IntegralDerivVanishes] : Fact WeightedL2BoundTwoEnds := ⟨weightedL2BoundTwoEnds⟩

end MonopoleEquations
