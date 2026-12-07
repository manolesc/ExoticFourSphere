import MonopoleEquations.ExponentialDecay.ComplexCoordinatesAndFrames
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace SpinConnectionCoefficientBounds
open PlanarFieldEquations

def spinConnectionCoeffs (i : Fin 4) (z : ℂ) : ℍ := (Real.exp (-hyperbolicPlaneProductMetric.logConformalFactor z) / 2) •
  ![-derivAlongImag hyperbolicPlaneProductMetric.logConformalFactor z • imaginaryUnits 1, derivAlongReal (logFirstFiberWarp hyperbolicPlaneProductMetric) z • imaginaryUnits 0 - derivAlongImag (logFirstFiberWarp hyperbolicPlaneProductMetric) z • imaginaryUnits 2, derivAlongReal hyperbolicPlaneProductMetric.logConformalFactor z • imaginaryUnits 1,
    derivAlongImag (logSecondFiberWarp hyperbolicPlaneProductMetric) z • imaginaryUnits 0 + derivAlongReal (logSecondFiberWarp hyperbolicPlaneProductMetric) z • imaginaryUnits 2] i

theorem logFirstFiberWarp_normalized (z₀ : ℂ) : logFirstFiberWarp (normalizedHyperbolicProductMetric z₀) = fun z => logFirstFiberWarp hyperbolicPlaneProductMetric z - Real.log (Real.cosh z₀.re) := by
  funext z
  simp only [logFirstFiberWarp, normalizedHyperbolicProductMetric, hyperbolicPlaneProductMetric]
  rw [Real.log_div (Real.cosh_pos _).ne' (Real.cosh_pos _).ne']

theorem logSecondFiberWarp_normalized (z₀ : ℂ) : logSecondFiberWarp (normalizedHyperbolicProductMetric z₀) = fun z => logSecondFiberWarp hyperbolicPlaneProductMetric z - Real.log (Real.cosh z₀.im) := by
  funext z
  simp only [logSecondFiberWarp, normalizedHyperbolicProductMetric, hyperbolicPlaneProductMetric]
  rw [Real.log_div (Real.cosh_pos _).ne' (Real.cosh_pos _).ne']

theorem derivAlongReal_sub_const (f : ℂ → ℝ) (a : ℝ) : derivAlongReal (fun z => f z - a) = derivAlongReal f := by
  funext z; simp [derivAlongReal, fderiv_sub_const]

theorem derivAlongImag_sub_const (f : ℂ → ℝ) (a : ℝ) : derivAlongImag (fun z => f z - a) = derivAlongImag f := by
  funext z; simp [derivAlongImag, fderiv_sub_const]

theorem selfDualConnectionForm_normalized_eq (hW : WarpedFrameFormulas) (hLA : NormalizedMetricIdentities) (z₀ : ℂ) (x : RealFourSpace) (i : Fin 4) :
    (normalizedHyperbolicProductMetric z₀).orthonormalFrame.selfDualConnectionForm x i = spinConnectionCoeffs i (planeComplexCoord x) := by
  obtain ⟨-, -, -, h⟩ := hW (normalizedHyperbolicProductMetric z₀) univ (hLA z₀).1
  obtain ⟨-, -, -, -, hsp⟩ := h x (mem_univ _)
  rw [hsp i, logFirstFiberWarp_normalized, logSecondFiberWarp_normalized, derivAlongReal_sub_const, derivAlongImag_sub_const, derivAlongReal_sub_const, derivAlongImag_sub_const]
  rfl

theorem structureCoeff_normalized_eq (hW : WarpedFrameFormulas) (hLA : NormalizedMetricIdentities) (z₀ : ℂ) (x : RealFourSpace) (i j k : Fin 4) :
    (normalizedHyperbolicProductMetric z₀).orthonormalFrame.structureCoeff i j k x = Real.exp (-hyperbolicPlaneProductMetric.logConformalFactor (planeComplexCoord x)) *
    (![![![0, 0, 0, 0], ![0, -derivAlongReal (logFirstFiberWarp hyperbolicPlaneProductMetric) (planeComplexCoord x), 0, 0], ![derivAlongImag hyperbolicPlaneProductMetric.logConformalFactor (planeComplexCoord x), 0, -derivAlongReal hyperbolicPlaneProductMetric.logConformalFactor (planeComplexCoord x), 0],
        ![0, 0, 0, -derivAlongReal (logSecondFiberWarp hyperbolicPlaneProductMetric) (planeComplexCoord x)]],
      ![![0, derivAlongReal (logFirstFiberWarp hyperbolicPlaneProductMetric) (planeComplexCoord x), 0, 0], ![0, 0, 0, 0], ![0, derivAlongImag (logFirstFiberWarp hyperbolicPlaneProductMetric) (planeComplexCoord x), 0, 0], ![0, 0, 0, 0]],
      ![![-derivAlongImag hyperbolicPlaneProductMetric.logConformalFactor (planeComplexCoord x), 0, derivAlongReal hyperbolicPlaneProductMetric.logConformalFactor (planeComplexCoord x), 0], ![0, -derivAlongImag (logFirstFiberWarp hyperbolicPlaneProductMetric) (planeComplexCoord x), 0, 0], ![0, 0, 0, 0],
        ![0, 0, 0, -derivAlongImag (logSecondFiberWarp hyperbolicPlaneProductMetric) (planeComplexCoord x)]],
      ![![0, 0, 0, derivAlongReal (logSecondFiberWarp hyperbolicPlaneProductMetric) (planeComplexCoord x)], ![0, 0, 0, 0], ![0, 0, 0, derivAlongImag (logSecondFiberWarp hyperbolicPlaneProductMetric) (planeComplexCoord x)], ![0, 0, 0, 0]]]
      i j k : ℝ) := by
  obtain ⟨-, -, -, h⟩ := hW (normalizedHyperbolicProductMetric z₀) univ (hLA z₀).1
  obtain ⟨-, -, -, hc, -⟩ := h x (mem_univ _)
  rw [hc i j k, logFirstFiberWarp_normalized, logSecondFiberWarp_normalized, derivAlongReal_sub_const, derivAlongImag_sub_const, derivAlongReal_sub_const, derivAlongImag_sub_const]
  rfl

theorem derivAlong_logConformalFactor_hyperbolic_eq_zero (z : ℂ) : derivAlongReal hyperbolicPlaneProductMetric.logConformalFactor z = 0 ∧ derivAlongImag hyperbolicPlaneProductMetric.logConformalFactor z = 0 := by
  simp [derivAlongReal, derivAlongImag, hyperbolicPlaneProductMetric]

theorem contDiff_derivAlongReal {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (derivAlongReal f) :=
  (contDiff_infty_iff_fderiv.1 hf).2.clm_apply contDiff_const

theorem contDiff_derivAlongImag {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (derivAlongImag f) :=
  (contDiff_infty_iff_fderiv.1 hf).2.clm_apply contDiff_const

theorem contDiff_logFirstFiberWarp_hyperbolic : ContDiff ℝ ∞ (logFirstFiberWarp hyperbolicPlaneProductMetric) := by
  have : logFirstFiberWarp hyperbolicPlaneProductMetric = fun z => Real.log (Real.cosh z.re) := rfl
  rw [this]
  exact (Real.contDiff_cosh.comp Complex.reCLM.contDiff).log fun z => (Real.cosh_pos _).ne'

theorem contDiff_logSecondFiberWarp_hyperbolic : ContDiff ℝ ∞ (logSecondFiberWarp hyperbolicPlaneProductMetric) := by
  have : logSecondFiberWarp hyperbolicPlaneProductMetric = fun z => Real.log (Real.cosh z.im) := rfl
  rw [this]
  exact (Real.contDiff_cosh.comp Complex.imCLM.contDiff).log fun z => (Real.cosh_pos _).ne'

def derivRealFirstImagSecondLogWarp : Fin 4 → ℂ → ℝ := ![fun _ => 0, derivAlongReal (logFirstFiberWarp hyperbolicPlaneProductMetric), fun _ => 0, derivAlongImag (logSecondFiberWarp hyperbolicPlaneProductMetric)]
def derivImagFirstRealSecondLogWarp : Fin 4 → ℂ → ℝ := ![fun _ => 0, derivAlongImag (logFirstFiberWarp hyperbolicPlaneProductMetric), fun _ => 0, derivAlongReal (logSecondFiberWarp hyperbolicPlaneProductMetric)]
def halfImagICoeffs : Fin 4 → ℍ := ![0, (1 / 2 : ℝ) • imaginaryUnits 0, 0, (1 / 2 : ℝ) • imaginaryUnits 0]
def signedHalfImagKCoeffs : Fin 4 → ℍ := ![0, (-1 / 2 : ℝ) • imaginaryUnits 2, 0, (1 / 2 : ℝ) • imaginaryUnits 2]

theorem spinConnectionCoeffs_eq_smul_add_smul (i : Fin 4) : spinConnectionCoeffs i = fun z => derivRealFirstImagSecondLogWarp i z • halfImagICoeffs i + derivImagFirstRealSecondLogWarp i z • signedHalfImagKCoeffs i := by
  funext z
  have h0 : hyperbolicPlaneProductMetric.logConformalFactor z = 0 := rfl
  fin_cases i <;> simp [spinConnectionCoeffs, derivRealFirstImagSecondLogWarp, derivImagFirstRealSecondLogWarp, halfImagICoeffs, signedHalfImagKCoeffs, h0, derivAlong_logConformalFactor_hyperbolic_eq_zero] <;> module

theorem norm_imaginaryUnits (k : Fin 3) : ‖imaginaryUnits k‖ = 1 := by
  have h : ‖imaginaryUnits k‖ * ‖imaginaryUnits k‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self]
    fin_cases k <;> simp [imaginaryUnits, Quaternion.normSq_def']
  have := norm_nonneg (imaginaryUnits k)
  nlinarith

theorem norm_halfImagCoeffs_le_one (i : Fin 4) : ‖halfImagICoeffs i‖ ≤ 1 ∧ ‖signedHalfImagKCoeffs i‖ ≤ 1 := by
  fin_cases i <;> simp [halfImagICoeffs, signedHalfImagKCoeffs, norm_smul, norm_imaginaryUnits] <;> norm_num

theorem contDiff_derivLogWarpCombinations (i : Fin 4) : ContDiff ℝ ∞ (derivRealFirstImagSecondLogWarp i) ∧ ContDiff ℝ ∞ (derivImagFirstRealSecondLogWarp i) := by
  fin_cases i <;> simp [derivRealFirstImagSecondLogWarp, derivImagFirstRealSecondLogWarp, contDiff_const, contDiff_derivAlongReal, contDiff_derivAlongImag, contDiff_logFirstFiberWarp_hyperbolic, contDiff_logSecondFiberWarp_hyperbolic]

theorem contDiff_spinConnectionCoeffs (i : Fin 4) : ContDiff ℝ ∞ (spinConnectionCoeffs i) := by
  rw [spinConnectionCoeffs_eq_smul_add_smul]
  exact ((contDiff_derivLogWarpCombinations i).1.smul contDiff_const).add ((contDiff_derivLogWarpCombinations i).2.smul contDiff_const)

theorem iteratedFDerivNorm_smul_add_smul_le (n : ℕ) {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (q₁ q₂ : ℍ)
    (z : ℂ) : iteratedFDerivNorm n (fun z => f z • q₁ + g z • q₂) z ≤ ‖q₁‖ * iteratedFDerivNorm n f z + ‖q₂‖ * iteratedFDerivNorm n g z := by
  have e : (fun z => f z • q₁ + g z • q₂) =
      (⇑(ContinuousLinearMap.toSpanSingleton ℝ q₁) ∘ f) +
        (⇑(ContinuousLinearMap.toSpanSingleton ℝ q₂) ∘ g) := by
    funext z; simp
  have h1 : ContDiff ℝ ∞ (⇑(ContinuousLinearMap.toSpanSingleton ℝ q₁) ∘ f) :=
    (ContinuousLinearMap.toSpanSingleton ℝ q₁).contDiff.comp hf
  have h2 : ContDiff ℝ ∞ (⇑(ContinuousLinearMap.toSpanSingleton ℝ q₂) ∘ g) :=
    (ContinuousLinearMap.toSpanSingleton ℝ q₂).contDiff.comp hg
  simp only [iteratedFDerivNorm]
  rw [e, iteratedFDeriv_add_apply (h1.contDiffAt.of_le (by exact_mod_cast le_top))
      (h2.contDiffAt.of_le (by exact_mod_cast le_top)),
    ContinuousLinearMap.iteratedFDeriv_comp_left _ hf.contDiffAt (by exact_mod_cast le_top),
    ContinuousLinearMap.iteratedFDeriv_comp_left _ hg.contDiffAt (by exact_mod_cast le_top)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((ContinuousLinearMap.toSpanSingleton ℝ q₁).norm_compContinuousMultilinearMap_le _).trans
      (by rw [ContinuousLinearMap.norm_toSpanSingleton])
  · exact ((ContinuousLinearMap.toSpanSingleton ℝ q₂).norm_compContinuousMultilinearMap_le _).trans
      (by rw [ContinuousLinearMap.norm_toSpanSingleton])

end SpinConnectionCoefficientBounds
end MonopoleEquations
