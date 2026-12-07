import MonopoleEquations.WeightedAnalysis.CouplingScale
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace GaugeFixingIndex
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem cosh_le_three_of_abs_le_one (x : ℝ) (h : |x| ≤ 1) : Real.cosh x ≤ 3 := by
  rw [Real.cosh_eq]
  have h1 : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.2 ((le_abs_self x).trans h)
  have h2 : Real.exp (-x) ≤ Real.exp 1 := Real.exp_le_exp.2 ((neg_le_abs x).trans h)
  have h3 := Real.exp_one_lt_d9
  linarith

theorem cosh_le_three_mul_one_add_mul_cosh_sub_one (c x : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (h : c < 1 → |x| ≤ 1) :
    Real.cosh x ≤ 3 * (1 + c * (Real.cosh x - 1)) := by
  have h1 := Real.one_le_cosh x
  by_cases hc : c < 1
  · have := cosh_le_three_of_abs_le_one x (h hc)
    nlinarith
  · have : c = 1 := le_antisymm hc1 (not_lt.1 hc)
    subst this; linarith

theorem coshWeight_le_nine_mul_fiberWarpProduct [Fact ScaleFunctionsProperties] (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) (z : ℂ) :
    coshWeight z ≤ 9 * (warpedMetric τ).fiberWarpProduct z ∧ 0 < (warpedMetric τ).fiberWarpProduct z := by
  obtain ⟨hc0, hc1, -, hcf⟩ := (Fact.out : ScaleFunctionsProperties).2.1 z
  have hcz : ∀ c : ℝ, c = 1 - (1 - τ) * WeightedPuncturedPlane.diskCutoff z → c < 1 → ‖z‖ < 1 := by
    intro c hc hlt
    by_contra hn
    rw [hcf (not_lt.1 hn)] at hc
    simp at hc; linarith
  set c := 1 - (1 - τ) * WeightedPuncturedPlane.diskCutoff z with hcdef
  have hc0' : 0 ≤ c := by nlinarith [hτ.1, hτ.2]
  have hc1' : c ≤ 1 := by nlinarith [hτ.1, hτ.2]
  have hP := cosh_le_three_mul_one_add_mul_cosh_sub_one c z.re hc0' hc1' fun h => (Complex.abs_re_le_norm z).trans (hcz c rfl h).le
  have hQ := cosh_le_three_mul_one_add_mul_cosh_sub_one c z.im hc0' hc1' fun h => (Complex.abs_im_le_norm z).trans (hcz c rfl h).le
  have e1 : (warpedMetric τ).fiberWarpProduct z = (1 + c * (Real.cosh z.re - 1)) * (1 + c * (Real.cosh z.im - 1)) := rfl
  have hr := Real.one_le_cosh z.re
  have hi := Real.one_le_cosh z.im
  rw [e1]; unfold coshWeight
  constructor
  · nlinarith [mul_le_mul hP hQ (by positivity) (by positivity)]
  · have : 0 ≤ c * (Real.cosh z.re - 1) := mul_nonneg hc0' (by linarith)
    have : 0 ≤ c * (Real.cosh z.im - 1) := mul_nonneg hc0' (by linarith)
    nlinarith

theorem connectionWeight_div_mul_volumeDensity [Fact WeightProperties] [Fact ScaleFunctionsProperties] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) :
    connectionWeight z / D.weightedPairingRatio s z * (D.warpedMetricAt s).volumeDensity z = D.baseConnectionDualWeight s z / lengthScale z ^ 2 := by
  obtain ⟨-, -, -, -, -, hz6, hDp⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, hτ, -, hσ, -⟩ := hDp D hD
  have hl1 : 0 < doubledLengthScale z := (hz6 z).2.2.2.1
  have hell : 0 < lengthScale z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).1
  have hrho : 1 ≤ slowWeight z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.1
  have hW1 : 0 < coshWeight z := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have hW : 0 < (D.warpedMetricAt s).fiberWarpProduct z := (coshWeight_le_nine_mul_fiberWarpProduct (D.path.tauAt s) (hτ s).1 z).2
  have hq : 0 < doubledLengthScale z ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hl1 _
  have e2 : doubledLengthScale z ^ (2 / 10 : ℝ) = doubledLengthScale z ^ (1 / 10 : ℝ) * doubledLengthScale z ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add hl1]; norm_num
  have e3 : doubledLengthScale z ^ (-(1 / 10) : ℝ) = (doubledLengthScale z ^ (1 / 10 : ℝ))⁻¹ := Real.rpow_neg hl1.le _
  have e4 : Real.exp (2 * (D.warpedMetricAt s).logConformalFactor z) = lengthScale z ^ (D.coneExponentAt s - 1) * lengthScale z ^ (D.coneExponentAt s - 1) := by
    rw [two_mul, Real.exp_add, hσ s z]
  have e5 : lengthScale z ^ (2 * D.coneExponentAt s) = lengthScale z ^ (D.coneExponentAt s - 1) * lengthScale z ^ (D.coneExponentAt s - 1) * lengthScale z ^ 2 := by
    rw [show 2 * D.coneExponentAt s = (D.coneExponentAt s - 1) + (D.coneExponentAt s - 1) + (2 : ℕ) by push_cast; ring, Real.rpow_add hell,
      Real.rpow_add hell, Real.rpow_natCast]
  have he : 0 < lengthScale z ^ (D.coneExponentAt s - 1) := Real.rpow_pos_of_pos hell _
  have hs : 0 < √(coshWeight z) := Real.sqrt_pos.2 hW1
  have hss : √(coshWeight z) * √(coshWeight z) = coshWeight z := Real.mul_self_sqrt hW1.le
  unfold connectionWeight CouplingPath.weightedPairingRatio CouplingPath.pairingRatio WarpedMetric.volumeDensity CouplingPath.baseConnectionDualWeight CouplingPath.commonDualWeight
  rw [e2, e3, e4, e5]
  generalize doubledLengthScale z ^ (1 / 10 : ℝ) = q at hq ⊢
  generalize lengthScale z ^ (D.coneExponentAt s - 1) = e at he ⊢
  generalize √(coshWeight z) = w at hs hss ⊢
  rw [← hss]
  have : 0 < slowWeight z := by linarith
  field_simp

theorem pairing_couplingScale_mul_volumeDensity [Fact WeightProperties] [Fact ScaleFunctionsProperties] (D : CouplingPath) (hD : D.IsAdmissible) (s : ℝ) (z : ℂ) (μ ζ : GaugeAlgebra) :
    couplingWeightedInner D.couplings μ ((connectionWeight z / D.weightedPairingRatio s z) • InfinitesimalGaugeAlgebra.couplingScale D.sqrtTwiceCoupling ζ) * (D.warpedMetricAt s).volumeDensity z = 2 * (⟪D.gaugeNormalization s z μ, ζ⟫ / lengthScale z ^ 2) := by
  obtain ⟨-, -, -, -, -, -, hDp⟩ := (Fact.out : WeightProperties)
  obtain ⟨-, -, -, -, ht, -⟩ := hDp D hD
  have hK := connectionWeight_div_mul_volumeDensity D hD s z
  have hell : 0 < lengthScale z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).1
  unfold couplingWeightedInner CouplingPath.gaugeNormalization
  simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, PiLp.inner_apply, PiLp.smul_apply,
    smul_eq_mul, couplingScale_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  obtain ⟨ht0, hSSi, hSS⟩ := ht α.factor
  have hS0 : D.sqrtTwiceCoupling α.factor ≠ 0 := by rintro h; rw [h] at hSSi; simp at hSSi
  have e1 : D.couplings α.factor = D.sqrtTwiceCoupling α.factor * D.sqrtTwiceCoupling α.factor / 2 := by linarith
  have e2 : D.invSqrtTwiceCoupling α.factor = (D.sqrtTwiceCoupling α.factor)⁻¹ := by field_simp; linarith
  rw [e1, e2]
  have : μ α * (connectionWeight z / D.weightedPairingRatio s z * (D.sqrtTwiceCoupling α.factor * ζ α)) / (D.sqrtTwiceCoupling α.factor * D.sqrtTwiceCoupling α.factor / 2) * (D.warpedMetricAt s).volumeDensity z =
      2 * μ α * ζ α / D.sqrtTwiceCoupling α.factor * (connectionWeight z / D.weightedPairingRatio s z * (D.warpedMetricAt s).volumeDensity z) := by
    field_simp
  rw [this, hK]
  field_simp
end GaugeFixingIndex
end MonopoleEquations
