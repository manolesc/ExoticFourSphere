import MonopoleEquations.NeckMetricEstimates.ScaledChart
import MonopoleEquations.NeckMetricEstimates.FrameAndBoundCalculus
import MonopoleEquations.NeckMetricEstimates.ComplexSymmetricProduct
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ModelPotentialSwapChart
open MonopoleEquations.BubbleGluing

theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  rcases z with ⟨a, b⟩
  simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

theorem complexPairToRealFourSpace_realFourSpaceToComplexPair (x : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair x) = x := by
  ext i; fin_cases i <;> simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

theorem continuous_realFourSpaceToComplexPair : Continuous realFourSpaceToComplexPair := by
  obtain ⟨L, -, hL⟩ := orthogonalComplexStructureFacts_holds.exists_continuousLinearEquiv_complexPair
  rw [← hL]; exact L.symm.continuous

theorem isSmoothNear_of_eventuallyEq {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] {f g : A → B} {x : A} (h : f =ᶠ[𝓝 x] g) (hg : IsSmoothNear g x) : IsSmoothNear f x := by
  filter_upwards [h.eventuallyEq_nhds, hg] with y hy hgy
  exact hgy.congr_of_eventuallyEq hy

theorem ofComplexCoords_zero : ofComplexCoords 0 0 = 0 := by
  ext v i; fin_cases i <;> simp [ofComplexCoords]

theorem one_lt_log_hundred : 1 < Real.log 100 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9; linarith

theorem bounds_of_numericalHypotheses {K : BubblingData} (h : K.NumericalHypotheses) : 1 ≤ K.constants.lengthOffset ∧ 0 < K.kappa ∧ 1 ≤ K.gluing.depth ∧ 0 < K.kappa * √K.gluing.depth ∧
    K.constants.lengthOffset / (K.kappa * √K.gluing.depth) ≤ 1 / 100 := by
  obtain ⟨hA, hk, hk1, hlarge₁, hlarge₂⟩ := h
  have hs : 0 < K.kappa * √K.gluing.depth := by linarith
  refine ⟨hA, hk, ?_, hs, ?_⟩
  · by_contra hL
    push Not at hL
    have : √K.gluing.depth < 1 := by
      rcases le_or_gt K.gluing.depth 0 with h0 | h0
      · rw [Real.sqrt_eq_zero'.mpr h0]; norm_num
      · exact (Real.sqrt_lt_sqrt h0.le hL).trans_eq Real.sqrt_one
    have : K.kappa * √K.gluing.depth ≤ 1 / 10 ^ 6 * 1 :=
      mul_le_mul hk1 this.le (Real.sqrt_nonneg _) (by norm_num)
    linarith
  · rw [div_le_iff₀ hs]; linarith

theorem depthCutoff_zero {K : BubblingData} (h : K.NumericalHypotheses) : K.depthCutoff 0 = 0 := by
  obtain ⟨hA, hk, -, hs, hq⟩ := bounds_of_numericalHypotheses h
  have hpos : 0 < (K.constants.lengthOffset + 0) / (K.kappa * √K.gluing.depth) := by rw [add_zero]; positivity
  have : Real.log ((K.constants.lengthOffset + 0) / (K.kappa * √K.gluing.depth)) + 1 ≤ 0 := by
    have h1 : Real.log ((K.constants.lengthOffset + 0) / (K.kappa * √K.gluing.depth)) ≤ Real.log (1 / 100) :=
      Real.log_le_log hpos (by rw [add_zero]; exact hq)
    have h2 : Real.log (1 / 100 : ℝ) = - Real.log 100 := by
      rw [one_div, Real.log_inv]
    have := one_lt_log_hundred
    linarith
  have h0 : smoothStep (Real.log ((K.constants.lengthOffset + 0) / (K.kappa * √K.gluing.depth)) + 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos this
  simp only [BubblingData.depthCutoff, h0, zero_mul]

theorem interpolationWeight_eq_one_of_baseDepth_eq_zero {K : BubblingData} (h : K.NumericalHypotheses) (p : ℝ) (x : RealFourSpace) (hb : K.baseDepth x = 0) : K.interpolationWeight p x = 1 := by
  simp [BubblingData.interpolationWeight, BubblingData.neckCutoff, hb, depthCutoff_zero h]

theorem two_mul_lengthOffset_add_two_le_fullWidth {K : BubblingData} (h : K.NumericalHypotheses) : 2 * K.constants.lengthOffset + 2 ≤ K.fullWidth := by
  obtain ⟨hA, -, hL, -⟩ := bounds_of_numericalHypotheses h
  simp only [BubblingData.fullWidth]; linarith

theorem fullWidth_le_widthOfDepth_zero {K : BubblingData} (h : K.NumericalHypotheses) (p : ℝ) : K.fullWidth ≤ K.widthOfDepth p 0 := by
  obtain ⟨hA, -, hL, -⟩ := bounds_of_numericalHypotheses h
  have hML : 0 < K.fullWidth := by have := two_mul_lengthOffset_add_two_le_fullWidth h; linarith
  simp only [BubblingData.widthOfDepth, BubblingData.widthExponent]
  have h1 : 0 ≤ 3 * Real.log K.gluing.depth * smoothStep p *
      smoothStep (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + 0)) / (Real.log K.gluing.depth / 2)) := by
    have := Real.log_nonneg hL
    have := Real.smoothTransition.nonneg p
    have := Real.smoothTransition.nonneg
      (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + 0)) / (Real.log K.gluing.depth / 2))
    positivity
  have := Real.one_le_exp h1
  nlinarith

theorem widthOfDepth_of_nonpos (K : BubblingData) {p : ℝ} (hp : p ≤ 0) (b : ℝ) : K.widthOfDepth p b = K.fullWidth := by
  simp [BubblingData.widthOfDepth, BubblingData.widthExponent, Real.smoothTransition.zero_of_nonpos hp]

theorem contDiff_widthOfDepth_zero (K : BubblingData) : ContDiff ℝ ∞ (fun p => K.widthOfDepth p 0) := by
  simp only [BubblingData.widthOfDepth, BubblingData.widthExponent]
  apply contDiff_const.mul
  apply ContDiff.exp
  exact ((contDiff_const.mul Real.smoothTransition.contDiff).mul contDiff_const)

theorem half_le_mul_sin_div_pi_and_le {A M : ℝ} (hA : 0 < A) (hM : 2 * A ≤ M) :
    A / 2 ≤ M * Real.sin (π * A / M) / π ∧ M * Real.sin (π * A / M) / π ≤ A := by
  have hM0 : 0 < M := by linarith
  have hx0 : 0 ≤ π * A / M := by positivity
  have hx1 : π * A / M ≤ π / 2 := by
    rw [div_le_div_iff₀ hM0 (by norm_num)]; nlinarith [Real.pi_pos]
  have h1 := Real.mul_le_sin hx0 hx1
  have h2 := Real.sin_le hx0
  have hMx : M * (π * A / M) = π * A := by field_simp
  constructor
  · rw [le_div_iff₀ Real.pi_pos]
    have : M * (2 / π * (π * A / M)) ≤ M * Real.sin (π * A / M) :=
      mul_le_mul_of_nonneg_left h1 hM0.le
    have e : M * (2 / π * (π * A / M)) = 2 * A := by field_simp
    nlinarith [Real.pi_le_four]
  · rw [div_le_iff₀ Real.pi_pos]
    have : M * Real.sin (π * A / M) ≤ M * (π * A / M) := mul_le_mul_of_nonneg_left h2 hM0.le
    nlinarith

theorem abs_log_mul_sin_div_pi_le {A M : ℝ} (hA : 1 ≤ A) (hM : 2 * A ≤ M) :
    0 < M * Real.sin (π * A / M) / π ∧
      |Real.log (M * Real.sin (π * A / M) / π)| ≤ Real.log A + 1 := by
  obtain ⟨h1, h2⟩ := half_le_mul_sin_div_pi_and_le (by linarith : (0:ℝ) < A) hM
  have hp : 0 < M * Real.sin (π * A / M) / π := by linarith
  refine ⟨hp, abs_le.mpr ⟨?_, ?_⟩⟩
  · have := Real.log_le_log (by linarith) h1
    rw [Real.log_div (by linarith) (by norm_num)] at this
    have := Real.log_two_lt_d9
    have := Real.log_nonneg hA
    linarith
  · have := Real.log_le_log hp h2
    linarith

end MonopoleEquations.ModelPotentialSwapChart
