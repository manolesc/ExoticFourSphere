import MonopoleEquations.ExponentialDecay.FieldStrengthAntisymmetry
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace PolynomialPerturbationJets
open PlanarFieldEquations

theorem derivAlong_comp_re (h : ℝ → ℝ) (z : ℂ) (hd : DifferentiableAt ℝ h z.re) :
    derivAlongReal (fun w : ℂ => h w.re) z = deriv h z.re ∧ derivAlongImag (fun w : ℂ => h w.re) z = 0 := by
  have hf : HasFDerivAt (fun w : ℂ => h w.re) (deriv h z.re • Complex.reCLM) z :=
    hd.hasDerivAt.comp_hasFDerivAt (f := fun w : ℂ => Complex.reCLM w) z Complex.reCLM.hasFDerivAt
  simp [derivAlongReal, derivAlongImag, hf.fderiv]

theorem derivAlong_comp_im (h : ℝ → ℝ) (z : ℂ) (hd : DifferentiableAt ℝ h z.im) :
    derivAlongReal (fun w : ℂ => h w.im) z = 0 ∧ derivAlongImag (fun w : ℂ => h w.im) z = deriv h z.im := by
  have hf : HasFDerivAt (fun w : ℂ => h w.im) (deriv h z.im • Complex.imCLM) z :=
    hd.hasDerivAt.comp_hasFDerivAt (f := fun w : ℂ => Complex.imCLM w) z Complex.imCLM.hasFDerivAt
  simp [derivAlongReal, derivAlongImag, hf.fderiv]

theorem hasDerivAt_log_cosh_div (C : ℝ) (hC : 0 < C) (s : ℝ) :
    HasDerivAt (fun s => Real.log (Real.cosh s / C)) (Real.tanh s) s := by
  have h := ((Real.hasDerivAt_cosh s).div_const C).log (div_pos (Real.cosh_pos s) hC).ne'
  refine h.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  have := (Real.cosh_pos s).ne'
  field_simp

theorem derivAlong_logFirstFiberWarp_normalizedMetric (z₀ z : ℂ) : derivAlongReal (logFirstFiberWarp (normalizedHyperbolicProductMetric z₀)) z = Real.tanh z.re ∧ derivAlongImag (logFirstFiberWarp (normalizedHyperbolicProductMetric z₀)) z = 0 := by
  have h := derivAlong_comp_re (fun s => Real.log (Real.cosh s / Real.cosh z₀.re)) z
    (hasDerivAt_log_cosh_div _ (Real.cosh_pos _) z.re).differentiableAt
  rw [(hasDerivAt_log_cosh_div _ (Real.cosh_pos _) z.re).deriv] at h
  exact h

theorem derivAlong_logSecondFiberWarp_normalizedMetric (z₀ z : ℂ) : derivAlongReal (logSecondFiberWarp (normalizedHyperbolicProductMetric z₀)) z = 0 ∧ derivAlongImag (logSecondFiberWarp (normalizedHyperbolicProductMetric z₀)) z = Real.tanh z.im := by
  have h := derivAlong_comp_im (fun s => Real.log (Real.cosh s / Real.cosh z₀.im)) z
    (hasDerivAt_log_cosh_div _ (Real.cosh_pos _) z.im).differentiableAt
  rw [(hasDerivAt_log_cosh_div _ (Real.cosh_pos _) z.im).deriv] at h
  exact h

theorem derivAlong_logConformalFactor_normalizedMetric (z₀ z : ℂ) : derivAlongReal (normalizedHyperbolicProductMetric z₀).logConformalFactor z = 0 ∧ derivAlongImag (normalizedHyperbolicProductMetric z₀).logConformalFactor z = 0 := by
  simp [derivAlongReal, derivAlongImag, normalizedHyperbolicProductMetric]

theorem norm_selfDualConnectionForm_le [Fact NormalizedMetricIdentities] [Fact WarpedFrameFormulas] (z₀ : ℂ) (y : RealFourSpace) (hy : planeComplexCoord y ∈ ball z₀ 5) (i : Fin 4) :
    ‖(normalizedHyperbolicProductMetric z₀).orthonormalFrame.selfDualConnectionForm y i‖ ≤ ‖imaginaryUnits 0‖ := by
  have hW := ((Fact.out : WarpedFrameFormulas) (normalizedHyperbolicProductMetric z₀) (ball z₀ 5) (isSmoothPositiveOn_normalizedHyperbolicProductMetric z₀ _ isOpen_ball)).2.2.2 y hy
  rw [hW.2.2.2.2 i]
  obtain ⟨p1, p2⟩ := derivAlong_logFirstFiberWarp_normalizedMetric z₀ (planeComplexCoord y)
  obtain ⟨q1, q2⟩ := derivAlong_logSecondFiberWarp_normalizedMetric z₀ (planeComplexCoord y)
  obtain ⟨s1, s2⟩ := derivAlong_logConformalFactor_normalizedMetric z₀ (planeComplexCoord y)
  rw [p1, p2, q1, q2, s1, s2]
  have hs : (normalizedHyperbolicProductMetric z₀).logConformalFactor (planeComplexCoord y) = 0 := rfl
  rw [hs]
  have ht : ∀ s : ℝ, ‖(Real.exp (-0) / 2) • (Real.tanh s • imaginaryUnits 0)‖ ≤ ‖imaginaryUnits 0‖ := fun s => by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, neg_zero, Real.exp_zero]
    have := abs_tanh_le_one s
    have h0 := norm_nonneg (imaginaryUnits 0)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith [abs_nonneg (Real.tanh s)]
  fin_cases i
  · simp
  · simpa using ht (planeComplexCoord y).re
  · simp
  · simpa using ht (planeComplexCoord y).im

theorem covariantDerivAlong_positiveSpinorConnection (e : Frame) (A : GaugePotential 2 2) (Φ : RealFourSpace → MatterSpace) (i : Fin 4) (y : RealFourSpace) :
    covariantDerivAlong e (bifundamentalDoubletFirstRep.positiveSpinorConnection e A) i Φ y = covariantDerivAlong e (bifundamentalDoubletFirstRep.gaugeConnection A) i Φ y + bifundamentalDoubletFirstRep.quaternionMul (e.selfDualConnectionForm y i) (Φ y) := by
  simp only [covariantDerivAlong, QuaternionicRepresentation.positiveSpinorConnection, QuaternionicRepresentation.gaugeConnection, ContinuousLinearMap.add_apply]
  abel

end PolynomialPerturbationJets
end MonopoleEquations
