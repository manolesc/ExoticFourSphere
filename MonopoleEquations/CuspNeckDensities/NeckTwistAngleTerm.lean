import MonopoleEquations.CuspNeckDensities.SmoothCutoffValues
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeckCollarCharts
open MonopoleEquations MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

theorem logDerivative_eq_fderiv_of_eventuallyEq_mul_exp {E Φ : ℂ → ℂ} {x : ℂ} (c : ℂ) (hc : c ≠ 0) (hE : E =ᶠ[𝓝 x] fun y => c * exp (Φ y))
    (hΦ : DifferentiableAt ℝ Φ x) : LengthIndependentData.logDerivative E x = fderiv ℝ Φ x := by
  have hd : HasFDerivAt (fun y => c * exp (Φ y)) (c • (exp (Φ x) • fderiv ℝ Φ x)) x :=
    hΦ.hasFDerivAt.cexp.const_mul c
  unfold LengthIndependentData.logDerivative
  rw [hE.eq_of_nhds, hE.fderiv_eq, hd.fderiv, smul_smul, smul_smul]
  have : (c * exp (Φ x))⁻¹ * (c * exp (Φ x)) = 1 :=
    inv_mul_cancel₀ (mul_ne_zero hc (Complex.exp_ne_zero _))
  rw [mul_assoc, this, one_smul]

def twistAngleTerm (P : LengthIndependentData) (y : ℂ) : ℂ := (π : ℂ) * (P.twists.areaTwist (y.re / P.baseModulus) : ℂ) * I

theorem fibreFactorHorizontalDeck_zero_eq (P : LengthIndependentData) (l : ℝ) (x : ℂ) (h1 : P.constants.initialDepth + 1 ≤ 2 * (P.twistedCoordinate l 1 x).re)
    (h2 : 100 ≤ ‖exp (P.twistedCoordinate l 1 x)‖) :
    P.fibreFactorHorizontalDeck l 0 x = -1 * exp (-(P.twistedCoordinate l 1 x) + -twistAngleTerm P x) := by
  simp only [LengthIndependentData.fibreFactorHorizontalDeck, Int.cast_zero, zero_mul, sub_zero]
  rw [rampedDepthCorrection_exp_eq_neg_re_of_le _ h1, cutoffOneSub_eq_neg_of_hundred_le_norm h2, inv_unitVector_neg_exp, Complex.exp_add]
  have e : ((Real.exp (-(P.twistedCoordinate l 1 x).re) : ℝ) : ℂ) * (Real.exp (P.twistedCoordinate l 1 x).re : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  have e2 : -twistAngleTerm P x = -↑π * ↑(P.twists.areaTwist (x.re / P.baseModulus)) * I := by simp [twistAngleTerm]
  rw [e2]
  linear_combination (-(exp (-↑π * ↑(P.twists.areaTwist (x.re / P.baseModulus)) * I)) * exp (-P.twistedCoordinate l 1 x)) * e

theorem fibreFactorHorizontalDeck_one_eq (P : LengthIndependentData) (l : ℝ) (x : ℂ) (hs : 0 ≤ P.constants.initialDepth) (h1 : (P.twistedCoordinate l 1 x - l).re ≤ 0)
    (h2 : ‖exp (P.twistedCoordinate l 1 x - l)‖ ≤ 1 / 100) :
    P.fibreFactorHorizontalDeck l 1 x = 1 * exp (-↑π * ↑(P.twists.areaTwist (x.re / P.baseModulus - 1)) * I) := by
  simp only [LengthIndependentData.fibreFactorHorizontalDeck, Int.cast_one, one_mul]
  rw [rampedDepthCorrection_exp_eq_zero_of_re_nonpos hs _ h1, cutoffOneSub_eq_one_of_norm_le (Complex.exp_ne_zero _) h2]
  simp [unitVector]

end MonopoleEquations.NeckCollarCharts
