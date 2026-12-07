import MonopoleEquations.CollarDepthCharts.DepthAndGeometricChartDefs
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.DepthChartInverse
open MonopoleEquations.BubbleGluing

def firstStepDepth (S : StepFunctionPair) (D a2 p : ℝ) : ℝ := p - D * S.nearIsometricStep ((p - a2) / ((1 + 1 / 10 ^ 6) * (D + a2)))

def secondStepDepth (S : StepFunctionPair) (M ML P : ℝ) : ℝ := P + (M - ML) * S.symmetricStep (P / ML)

def firstCoordOfTransform (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ) (z : ℂ) (s : ℝ) : ℝ :=
  -(c.lengthOffset + (secondStepDepth S (widthScale c g.depth cW y (be z)) (lengthScale c g.depth)
    (firstStepDepth S (heightExcess c g be z) (g.depth / 10 ^ 6) (c.lengthOffset + (piecewiseDepth c g z - s) + be z / 2)) - c.lengthOffset - be z / 2))

theorem geometricDepth_eq (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ) (x : RealFourSpace) :
    geometricDepth c g be S cW y x = secondStepDepth S (widthScale c g.depth cW y (be (secondComplexCoordinate x))) (lengthScale c g.depth)
      (firstStepDepth S (heightExcess c g be (secondComplexCoordinate x)) (g.depth / 10 ^ 6) (c.lengthOffset + logConformalFactor c g x + be (secondComplexCoordinate x) / 2)) - c.lengthOffset - be (secondComplexCoordinate x) / 2 := rfl

theorem cappedShiftedDepth_eq (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (x : RealFourSpace) :
    cappedShiftedDepth c g be S x = firstStepDepth S (heightExcess c g be (secondComplexCoordinate x)) (g.depth / 10 ^ 6) (c.lengthOffset + logConformalFactor c g x + be (secondComplexCoordinate x) / 2) := rfl

theorem geometricChart_apply_zero (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW y : ℝ) (x : RealFourSpace) :
    geometricChart c g be S cW y x 0 = firstCoordOfTransform c g be S cW y (secondComplexCoordinate x) (x 0) := by
  simp only [geometricChart, firstCoordOfTransform, geometricDepth_eq, logConformalFactor]
  rfl

theorem differentiable_nearIsometricStep (S : StepFunctionPair) : Differentiable ℝ S.nearIsometricStep := S.contDiff_nearIsometricStep.differentiable (by simp)
theorem differentiable_symmetricStep (S : StepFunctionPair) : Differentiable ℝ S.symmetricStep := S.contDiff_symmetricStep.differentiable (by simp)

theorem hasDerivAt_firstStepDepth (S : StepFunctionPair) (D a2 p : ℝ) :
    HasDerivAt (firstStepDepth S D a2) (1 - D * (deriv S.nearIsometricStep ((p - a2) / ((1 + 1 / 10 ^ 6) * (D + a2))) *
      (1 / ((1 + 1 / 10 ^ 6) * (D + a2))))) p := by
  have hi : HasDerivAt (fun p : ℝ => (p - a2) / ((1 + 1 / 10 ^ 6) * (D + a2)))
      (1 / ((1 + 1 / 10 ^ 6) * (D + a2))) p := by
    have := ((hasDerivAt_id p).sub_const a2).div_const ((1 + 1 / 10 ^ 6) * (D + a2))
    exact this
  have hk := ((differentiable_nearIsometricStep S) ((p - a2) / ((1 + 1 / 10 ^ 6) * (D + a2)))).hasDerivAt.comp p hi
  exact (hasDerivAt_id p).sub (hk.const_mul D)

theorem div_le_deriv_firstStepDepth (S : StepFunctionPair) (D a2 u : ℝ) (ha : 0 < a2) (hD : 0 < D + a2) :
    a2 / (|D| + a2) ≤ 1 - D * (deriv S.nearIsometricStep u * (1 / ((1 + 1 / 10 ^ 6) * (D + a2)))) := by
  obtain ⟨h0, h1⟩ := S.deriv_nearIsometricStep_bounds u
  have hk : 0 < (1 + 1 / 10 ^ 6 : ℝ) * (D + a2) := by positivity
  rcases le_or_gt 0 D with hD0 | hD0
  · rw [abs_of_nonneg hD0]
    have e : D * (deriv S.nearIsometricStep u * (1 / ((1 + 1 / 10 ^ 6) * (D + a2)))) =
        D * deriv S.nearIsometricStep u / ((1 + 1 / 10 ^ 6) * (D + a2)) := by ring
    have e2 : a2 / (D + a2) = 1 - D / (D + a2) := by field_simp; ring
    rw [e, e2]
    have : D * deriv S.nearIsometricStep u / ((1 + 1 / 10 ^ 6) * (D + a2)) ≤ D / (D + a2) := by
      rw [div_le_div_iff₀ hk hD]
      nlinarith [mul_nonneg (mul_nonneg hD0 hD.le) (sub_nonneg.2 h1)]
    linarith
  · have hpos : 0 < |D| + a2 := by positivity
    have : a2 / (|D| + a2) ≤ 1 := by
      rw [div_le_one hpos]; linarith [abs_nonneg D]
    have : D * (deriv S.nearIsometricStep u * (1 / ((1 + 1 / 10 ^ 6) * (D + a2)))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hD0.le (mul_nonneg h0 (by positivity))
    linarith

theorem hasDerivAt_secondStepDepth (S : StepFunctionPair) (M ML P : ℝ) :
    HasDerivAt (secondStepDepth S M ML) (1 + (M - ML) * (deriv S.symmetricStep (P / ML) * (1 / ML))) P := by
  have hi : HasDerivAt (fun P : ℝ => P / ML) (1 / ML) P := by
    have := (hasDerivAt_id P).div_const ML
    exact this
  have hk := ((differentiable_symmetricStep S) (P / ML)).hasDerivAt.comp P hi
  exact (hasDerivAt_id P).add (hk.const_mul (M - ML))

theorem one_le_deriv_secondStepDepth (S : StepFunctionPair) (M ML u : ℝ) (hML : 0 < ML) (hM : ML ≤ M) :
    1 ≤ 1 + (M - ML) * (deriv S.symmetricStep u * (1 / ML)) := by
  have := S.deriv_symmetricStep_nonneg u
  have : 0 ≤ (M - ML) * (deriv S.symmetricStep u * (1 / ML)) :=
    mul_nonneg (by linarith) (mul_nonneg this (by positivity))
  linarith

end MonopoleEquations.DepthChartInverse
