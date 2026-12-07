import MonopoleEquations.ControlledCharts.ScaledChartCoordinates
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ScaledChartPotentialBounds
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem scaledExpChart_apply (p : ComplexTwoSpace) (α β : ℝ) (ξ : ComplexTwoSpace) :
    scaledExpChart p α β ξ = (p.1 * Complex.exp (α * ξ.1), p.2 + β * ξ.2) := rfl

theorem logNorm_mul_exp (p : ComplexTwoSpace) (α : ℝ) (ξ : ℂ) (hp : p.1 ≠ 0) :
    logNorm (p.1 * Complex.exp (α * ξ)) = logNorm p.1 + α * ξ.re := by
  simp only [logNorm, norm_mul, Complex.norm_exp]
  rw [Real.log_mul (norm_ne_zero_iff.2 hp) (Real.exp_pos _).ne', Real.log_exp]
  simp

def scaledChartDepth (c : ConstantChoice) (D : TubeFace) (p : ComplexTwoSpace) (α β : ℝ) (x : RealFourSpace) : ℝ :=
  tubeLogWeight c.initialDepth D p - faceMultiplicity D * α * x 0 + faceMultiplicity D * (rampedDepthCorrection c.initialDepth D (p.2 + β * (realFourSpaceToComplexPair x).2) - rampedDepthCorrection c.initialDepth D p.2)

theorem tubeLogWeight_scaledExpChart (c : ConstantChoice) (D : TubeFace) (p : ComplexTwoSpace) (α β : ℝ) (x : RealFourSpace) (hp : p.1 ≠ 0) :
    tubeLogWeight c.initialDepth D (scaledExpChart p α β (realFourSpaceToComplexPair x)) = scaledChartDepth c D p α β x := by
  simp only [tubeLogWeight, scaledExpChart_apply, scaledChartDepth, logNorm_mul_exp p α _ hp]
  rw [realFourSpaceToComplexPair_fst]; ring

theorem complexDerivDet_scaledExpChart (p : ComplexTwoSpace) (α β : ℝ) (ξ : ComplexTwoSpace) :
    complexDerivDet (scaledExpChart p α β) ξ = p.1 * (Complex.exp (α * ξ.1) * α) * β := by
  have h1 := ((hasFDerivAt_fst (𝕜 := ℂ) (p := ξ)).const_mul (α : ℂ)).cexp.const_mul p.1
  have h2 := ((hasFDerivAt_snd (𝕜 := ℂ) (p := ξ)).const_mul (β : ℂ)).const_add p.2
  have h := h1.prodMk h2
  have e : scaledExpChart p α β = fun y : ComplexTwoSpace => (p.1 * Complex.exp (α * y.1), p.2 + β * y.2) := rfl
  rw [complexDerivDet, e, h.fderiv]
  simp

theorem analyticAt_scaledExpChart (p : ComplexTwoSpace) (α β : ℝ) (ξ : ComplexTwoSpace) : AnalyticAt ℂ (scaledExpChart p α β) ξ := by
  have h1 : AnalyticAt ℂ (fun z : ComplexTwoSpace => p.1 * Complex.exp (α * z.1)) ξ :=
    analyticAt_const.mul (analyticAt_const.mul analyticAt_fst).cexp'
  have h2 : AnalyticAt ℂ (fun z : ComplexTwoSpace => p.2 + β * z.2) ξ :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_snd)
  exact h1.prod h2

theorem logAbsDetFDeriv_scaledExpChart [Fact LogAbsDetFDerivPullbackProperties] (p : ComplexTwoSpace) (α β : ℝ) (x : RealFourSpace) (hp : p.1 ≠ 0) (hα : 0 < α) (hβ : 0 < β) :
    logAbsDetFDeriv (scaledExpChart p α β) (realFourSpaceToComplexPair x) = 2 * logNorm p.1 + 2 * α * x 0 + 2 * Real.log α + 2 * Real.log β := by
  have hJ : complexDerivDet (scaledExpChart p α β) (realFourSpaceToComplexPair x) ≠ 0 := by
    rw [complexDerivDet_scaledExpChart]
    have : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
    have : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    have := Complex.exp_ne_zero (α * (realFourSpaceToComplexPair x).1)
    simp_all
  have hh : IsHolomorphicWithSignAt (scaledExpChart p α β) 1 (realFourSpaceToComplexPair x) := Or.inl ⟨rfl, analyticAt_scaledExpChart p α β _, hJ⟩
  rw [(((Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt _ _ _ hh).2.2.2 rfl).1, complexDerivDet_scaledExpChart]
  have e1 : logNorm (p.1 * (Complex.exp (α * (realFourSpaceToComplexPair x).1) * α) * β) =
      logNorm (p.1 * Complex.exp (α * (realFourSpaceToComplexPair x).1)) + Real.log α + Real.log β := by
    simp only [logNorm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα, abs_of_pos hβ]
    have h1 : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.2 hp
    have h2 : ‖Complex.exp (α * (realFourSpaceToComplexPair x).1)‖ ≠ 0 := norm_ne_zero_iff.2 (Complex.exp_ne_zero _)
    rw [Real.log_mul (mul_ne_zero h1 (mul_ne_zero h2 hα.ne')) hβ.ne',
      Real.log_mul h1 (mul_ne_zero h2 hα.ne'), Real.log_mul h2 hα.ne', Real.log_mul h1 h2]; ring
  rw [e1, logNorm_mul_exp p α _ hp, realFourSpaceToComplexPair_fst]; ring

theorem pullbackPotential_scaledExpChart_eq_sum [Fact LogAbsDetFDerivPullbackProperties] (c : ConstantChoice) (t : ℝ) (D : TubeFace) (p : ComplexTwoSpace) (α β : ℝ) (x : RealFourSpace) (hp : p.1 ≠ 0)
    (hα : 0 < α) (hβ : 0 < β) :
    volumeFormPullback (c.tubeModelPotential t D) (scaledExpChart p α β) (realFourSpaceToComplexPair x) = 2 * Real.log α + 2 * Real.log β +
      c.basePotential t D (p.2 + β * (realFourSpaceToComplexPair x).2) + selfInteractionTerm c.lengthOffset t (scaledChartDepth c D p α β x) +
      farInteractionTerm c.lengthOffset t (scaledChartDepth c D p α β x + c.triangularEndDepthSum D (p.2 + β * (realFourSpaceToComplexPair x).2)) := by
  have hr := tubeLogWeight_scaledExpChart c D p α β x hp
  simp only [volumeFormPullback, ConstantChoice.tubeModelPotential] at *
  rw [hr, logAbsDetFDeriv_scaledExpChart p α β x hp hα hβ, scaledExpChart_apply, logNorm_mul_exp p α _ hp, realFourSpaceToComplexPair_fst]
  ring

theorem basePotential_eq_basePotential_zero_add_sum (c : ConstantChoice) (t : ℝ) (D : TubeFace) (w : ℂ) : c.basePotential t D w = c.basePotential 0 D w +
    ∑ j, (regularizedLogSincProfile (t * (c.lengthOffset + c.neighbourDepth D j w)) - regularizedLogSincProfile (t * c.lengthOffset) + if cornerInTriangle D j then 0 else farInteractionTerm c.lengthOffset t (c.neighbourDepth D j w)) := by
  simp only [ConstantChoice.basePotential, selfInteractionTerm, farInteractionTerm, zero_mul, sub_zero, sub_self, add_zero]
  simp only [Fin.sum_univ_three]
  split_ifs <;> ring

theorem selfInteractionTerm_eq_of_add_eq_mul (A t l a y : ℝ) (hA : 0 < A) (ha : 0 < a) (hy : 0 < y) (hl : A + l = a * y) :
    selfInteractionTerm A t l = -2 * Real.log y - 2 * Real.log a + 2 * Real.log A + regularizedLogSincProfile (t * a * y) - regularizedLogSincProfile (t * A) := by
  simp only [selfInteractionTerm, hl]
  rw [Real.log_div (by positivity) hA.ne', Real.log_mul ha.ne' hy.ne', mul_assoc]; ring

def normalizedScaledDepth (c : ConstantChoice) (D : TubeFace) (p : ComplexTwoSpace) (β : ℝ) (x : RealFourSpace) : ℝ :=
  1 - faceMultiplicity D * c.radius * x 0 + faceMultiplicity D / (c.lengthOffset + tubeLogWeight c.initialDepth D p) * (rampedDepthCorrection c.initialDepth D (p.2 + β * (realFourSpaceToComplexPair x).2) - rampedDepthCorrection c.initialDepth D p.2)

theorem lengthOffset_add_scaledChartDepth_eq_mul (c : ConstantChoice) (D : TubeFace) (p : ComplexTwoSpace) (β : ℝ) (x : RealFourSpace) (ha : 0 < c.lengthOffset + tubeLogWeight c.initialDepth D p) :
    c.lengthOffset + scaledChartDepth c D p (c.radius * (c.lengthOffset + tubeLogWeight c.initialDepth D p)) β x = (c.lengthOffset + tubeLogWeight c.initialDepth D p) * normalizedScaledDepth c D p β x := by
  simp only [scaledChartDepth, normalizedScaledDepth]; field_simp; ring

end MonopoleEquations.ScaledChartPotentialBounds
