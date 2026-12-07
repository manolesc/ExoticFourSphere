import MonopoleEquations.ControlledCharts.GluedFrameCarrying
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace CellToricPotential
open BubbleGluing

theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

theorem realFourSpaceToComplexPair_zero : realFourSpaceToComplexPair (0 : RealFourSpace) = 0 := by
  simp [realFourSpaceToComplexPair]; rfl

theorem complexPairToRealFourSpace_realFourSpaceToComplexPair (x : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair x) = x := by
  ext i; fin_cases i <;> simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

theorem complexPairToRealFourSpace_zero : complexPairToRealFourSpace (0 : ComplexTwoSpace) = 0 := by
  rw [← realFourSpaceToComplexPair_zero, complexPairToRealFourSpace_realFourSpaceToComplexPair]

theorem realMapOfComplexPairMap_apply (Φ : ComplexTwoSpace → ComplexTwoSpace) (x : RealFourSpace) : realMapOfComplexPairMap Φ x = complexPairToRealFourSpace (Φ (realFourSpaceToComplexPair x)) := rfl

theorem logNorm_mul_exp (z w : ℂ) (hz : z ≠ 0) : logNorm (z * Complex.exp w) = logNorm z + w.re := by
  simp only [logNorm, norm_mul, Complex.norm_exp]
  rw [Real.log_mul (norm_ne_zero_iff.mpr hz) (Real.exp_pos _).ne', Real.log_exp]

def monomialChart (a b : ℝ) (κ : ComplexTwoSpace) (ζ : ComplexTwoSpace) : ComplexTwoSpace :=
  (κ.1 * Complex.exp ((a / 2 : ℝ) * ζ.1 + (b / 2 : ℝ) * ζ.2), κ.2 * Complex.exp ((a : ℝ) * ζ.1))

theorem monomialChart_zero (a b : ℝ) (κ : ComplexTwoSpace) : monomialChart a b κ 0 = κ := by
  simp [monomialChart]

theorem monomialChart_fst_ne_zero (a b : ℝ) (κ : ComplexTwoSpace) (h : κ.1 ≠ 0) (ζ : ComplexTwoSpace) : (monomialChart a b κ ζ).1 ≠ 0 :=
  mul_ne_zero h (Complex.exp_ne_zero _)

theorem monomialChart_snd_ne_zero (a b : ℝ) (κ : ComplexTwoSpace) (h : κ.2 ≠ 0) (ζ : ComplexTwoSpace) : (monomialChart a b κ ζ).2 ≠ 0 :=
  mul_ne_zero h (Complex.exp_ne_zero _)

theorem re_ofReal_mul_realFourSpaceToComplexPair_fst (x : RealFourSpace) (a : ℝ) : ((a : ℂ) * (realFourSpaceToComplexPair x).1).re = a * x 0 := by
  simp [realFourSpaceToComplexPair]

theorem re_ofReal_mul_realFourSpaceToComplexPair_snd (x : RealFourSpace) (a : ℝ) : ((a : ℂ) * (realFourSpaceToComplexPair x).2).re = a * x 2 := by
  simp [realFourSpaceToComplexPair]

theorem logNorm_monomialChart_fst (a b : ℝ) (κ : ComplexTwoSpace) (h : κ.1 ≠ 0) (x : RealFourSpace) :
    logNorm (monomialChart a b κ (realFourSpaceToComplexPair x)).1 = logNorm κ.1 + (a / 2 * x 0 + b / 2 * x 2) := by
  simp only [monomialChart]
  rw [logNorm_mul_exp _ _ h, Complex.add_re, re_ofReal_mul_realFourSpaceToComplexPair_fst, re_ofReal_mul_realFourSpaceToComplexPair_snd]

theorem logNorm_monomialChart_snd (a b : ℝ) (κ : ComplexTwoSpace) (h : κ.2 ≠ 0) (x : RealFourSpace) :
    logNorm (monomialChart a b κ (realFourSpaceToComplexPair x)).2 = logNorm κ.2 + a * x 0 := by
  simp only [monomialChart]
  rw [logNorm_mul_exp _ _ h, re_ofReal_mul_realFourSpaceToComplexPair_fst]

def monomialChartDeriv (a b : ℝ) (κ : ComplexTwoSpace) (ζ : ComplexTwoSpace) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  ((monomialChart a b κ ζ).1 • (((a / 2 : ℝ) : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ +
      ((b / 2 : ℝ) : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ)).prod
    ((monomialChart a b κ ζ).2 • (((a : ℝ) : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ))

theorem hasFDerivAt_monomialChart (a b : ℝ) (κ : ComplexTwoSpace) (ζ : ComplexTwoSpace) : HasFDerivAt (monomialChart a b κ) (monomialChartDeriv a b κ ζ) ζ := by
  have h1 : HasFDerivAt (fun ζ : ComplexTwoSpace => κ.1 * Complex.exp ((a / 2 : ℝ) * ζ.1 + (b / 2 : ℝ) * ζ.2))
      ((κ.1 * Complex.exp ((a / 2 : ℝ) * ζ.1 + (b / 2 : ℝ) * ζ.2)) •
        (((a / 2 : ℝ) : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ + ((b / 2 : ℝ) : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ)) ζ := by
    have hl : HasFDerivAt (fun ζ : ComplexTwoSpace => ((a / 2 : ℝ) : ℂ) * ζ.1 + ((b / 2 : ℝ) : ℂ) * ζ.2)
        (((a / 2 : ℝ) : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ + ((b / 2 : ℝ) : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ) ζ :=
      (hasFDerivAt_fst.const_mul _).add (hasFDerivAt_snd.const_mul _)
    have := (hl.cexp).const_mul κ.1
    rw [smul_smul] at this
    exact this
  have h2 : HasFDerivAt (fun ζ : ComplexTwoSpace => κ.2 * Complex.exp ((a : ℝ) * ζ.1))
      ((κ.2 * Complex.exp ((a : ℝ) * ζ.1)) • (((a : ℝ) : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ)) ζ := by
    have hl : HasFDerivAt (fun ζ : ComplexTwoSpace => ((a : ℝ) : ℂ) * ζ.1) (((a : ℝ) : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ) ζ :=
      hasFDerivAt_fst.const_mul _
    have := (hl.cexp).const_mul κ.2
    rw [smul_smul] at this
    exact this
  exact h1.prodMk h2

theorem analyticAt_monomialChart (a b : ℝ) (κ : ComplexTwoSpace) (ζ : ComplexTwoSpace) : AnalyticAt ℂ (monomialChart a b κ) ζ := by
  unfold monomialChart
  apply AnalyticAt.prod
  · exact analyticAt_const.mul ((analyticAt_const.mul analyticAt_fst).add
      (analyticAt_const.mul analyticAt_snd)).cexp
  · exact analyticAt_const.mul (analyticAt_const.mul analyticAt_fst).cexp

theorem complexDerivDet_monomialChart (a b : ℝ) (κ : ComplexTwoSpace) (ζ : ComplexTwoSpace) :
    complexDerivDet (monomialChart a b κ) ζ = -((a * b / 2 : ℝ) : ℂ) * (monomialChart a b κ ζ).1 * (monomialChart a b κ ζ).2 := by
  rw [complexDerivDet, (hasFDerivAt_monomialChart a b κ ζ).fderiv]
  simp only [monomialChartDeriv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  push_cast
  ring

theorem isHolomorphicWithSignAt_monomialChart (a b : ℝ) (κ : ComplexTwoSpace) (ha : 0 < a) (hb : 0 < b) (h1 : κ.1 ≠ 0) (h2 : κ.2 ≠ 0) (ζ : ComplexTwoSpace) :
    IsHolomorphicWithSignAt (monomialChart a b κ) 1 ζ := by
  left
  refine ⟨rfl, analyticAt_monomialChart a b κ ζ, ?_⟩
  rw [complexDerivDet_monomialChart]
  have : ((a * b / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : a * b / 2 ≠ 0)
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr this) (monomialChart_fst_ne_zero a b κ h1 ζ)) (monomialChart_snd_ne_zero a b κ h2 ζ)

end CellToricPotential
end MonopoleEquations
