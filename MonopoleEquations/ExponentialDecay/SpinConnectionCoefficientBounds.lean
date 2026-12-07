import MonopoleEquations.ExponentialDecay.SpinConnectionCoefficients
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace SpinConnectionCoefficientBounds
open PlanarFieldEquations

theorem exists_bound_iteratedFDerivNorm_derivLogWarps (hMZ : InterpolatedMetricFamilyProperties) : ∃ B : ℝ, 0 ≤ B ∧ ∀ i : Fin 4, ∀ n ≤ 2, ∀ z,
    iteratedFDerivNorm n (derivRealFirstImagSecondLogWarp i) z ≤ B ∧ iteratedFDerivNorm n (derivImagFirstRealSecondLogWarp i) z ≤ B := by
  obtain ⟨-, -, -, h1, -, -, -, hj, -⟩ := hMZ
  obtain ⟨C0, hC0⟩ := hj 0
  obtain ⟨C1, hC1⟩ := hj 1
  obtain ⟨C2, hC2⟩ := hj 2
  have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨max 0 (max C0 (max C1 C2)), le_max_left _ _, fun i n hn z => ?_⟩
  have key : ∀ f ∈ ({derivAlongReal (logFirstFiberWarp hyperbolicPlaneProductMetric), derivAlongImag (logFirstFiberWarp hyperbolicPlaneProductMetric), derivAlongReal (logSecondFiberWarp hyperbolicPlaneProductMetric), derivAlongImag (logSecondFiberWarp hyperbolicPlaneProductMetric)} : Set (ℂ → ℝ)),
      iteratedFDerivNorm n f z ≤ max 0 (max C0 (max C1 C2)) := by
    intro f hf
    have hb : ∀ C : ℝ, (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, iteratedFDerivNorm n (derivAlongReal (logFirstFiberWarp (warpedMetric τ))) z ≤ C ∧
        iteratedFDerivNorm n (derivAlongImag (logFirstFiberWarp (warpedMetric τ))) z ≤ C ∧ iteratedFDerivNorm n (derivAlongReal (logSecondFiberWarp (warpedMetric τ))) z ≤ C ∧ iteratedFDerivNorm n (derivAlongImag (logSecondFiberWarp (warpedMetric τ))) z ≤ C) →
        C ≤ max 0 (max C0 (max C1 C2)) → iteratedFDerivNorm n f z ≤ max 0 (max C0 (max C1 C2)) := by
      intro C hC hCle
      obtain ⟨a, b, c, d⟩ := hC 1 h1m z
      rw [h1] at a b c d
      rcases hf with rfl | rfl | rfl | rfl
      · exact a.trans hCle
      · exact b.trans hCle
      · exact c.trans hCle
      · exact d.trans hCle
    interval_cases n
    · exact hb C0 (fun τ hτ z => by obtain ⟨a, b, c, d, -⟩ := hC0 τ hτ z; exact ⟨a, b, c, d⟩)
        (le_max_of_le_right (le_max_left _ _))
    · exact hb C1 (fun τ hτ z => by obtain ⟨a, b, c, d, -⟩ := hC1 τ hτ z; exact ⟨a, b, c, d⟩)
        (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    · exact hb C2 (fun τ hτ z => by obtain ⟨a, b, c, d, -⟩ := hC2 τ hτ z; exact ⟨a, b, c, d⟩)
        (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have h0 : iteratedFDerivNorm n (fun _ : ℂ => (0 : ℝ)) z ≤ max 0 (max C0 (max C1 C2)) := by
    simp [iteratedFDerivNorm]
  fin_cases i
  · exact ⟨h0, h0⟩
  · exact ⟨key _ (by simp [derivRealFirstImagSecondLogWarp]), key _ (by simp [derivImagFirstRealSecondLogWarp])⟩
  · exact ⟨h0, h0⟩
  · exact ⟨key _ (by simp [derivRealFirstImagSecondLogWarp]), key _ (by simp [derivImagFirstRealSecondLogWarp])⟩

theorem exists_bound_iteratedFDerivNorm_spinConnectionCoeffs (hMZ : InterpolatedMetricFamilyProperties) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i : Fin 4, ∀ n ≤ 2, ∀ z, iteratedFDerivNorm n (spinConnectionCoeffs i) z ≤ C := by
  obtain ⟨B, hB, hb⟩ := exists_bound_iteratedFDerivNorm_derivLogWarps hMZ
  refine ⟨2 * B, by positivity, fun i n hn z => ?_⟩
  rw [spinConnectionCoeffs_eq_smul_add_smul]
  refine (iteratedFDerivNorm_smul_add_smul_le n (contDiff_derivLogWarpCombinations i).1 (contDiff_derivLogWarpCombinations i).2 _ _ z).trans ?_
  obtain ⟨h1, h2⟩ := hb i n hn z
  obtain ⟨q1, q2⟩ := norm_halfImagCoeffs_le_one i
  have := iteratedFDerivNorm n (derivRealFirstImagSecondLogWarp i) z
  have p1 : 0 ≤ iteratedFDerivNorm n (derivRealFirstImagSecondLogWarp i) z := norm_nonneg _
  have p2 : 0 ≤ iteratedFDerivNorm n (derivImagFirstRealSecondLogWarp i) z := norm_nonneg _
  nlinarith [norm_nonneg (halfImagICoeffs i), norm_nonneg (signedHalfImagKCoeffs i)]

theorem exists_bound_spinConnectionCoeffs_fderiv (hMZ : InterpolatedMetricFamilyProperties) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Fin 4) (z v w : ℂ), ‖spinConnectionCoeffs i z‖ ≤ C ∧
    ‖fderiv ℝ (spinConnectionCoeffs i) z v‖ ≤ C * ‖v‖ ∧
    ‖fderiv ℝ (fun y => fderiv ℝ (spinConnectionCoeffs i) y v) z w‖ ≤ C * ‖v‖ * ‖w‖ := by
  obtain ⟨C, hC, hb⟩ := exists_bound_iteratedFDerivNorm_spinConnectionCoeffs hMZ
  refine ⟨C, hC, fun i z v w => ⟨?_, ?_, ?_⟩⟩
  · have := hb i 0 (by norm_num) z
    simpa [iteratedFDerivNorm, norm_iteratedFDeriv_zero] using this
  · have := hb i 1 (by norm_num) z
    simp only [iteratedFDerivNorm, norm_iteratedFDeriv_one] at this
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right this (norm_nonneg _))
  · have hs := contDiff_spinConnectionCoeffs i
    have hd1 : Differentiable ℝ (fderiv ℝ (spinConnectionCoeffs i)) :=
      ((contDiff_infty_iff_fderiv.1 hs).2).differentiable (by simp)
    have hfd : fderiv ℝ (fun y => fderiv ℝ (spinConnectionCoeffs i) y v) z = (fderiv ℝ (fderiv ℝ (spinConnectionCoeffs i)) z).flip v := by
      rw [fderiv_clm_apply (hd1 z) (differentiableAt_const v)]
      simp
    rw [hfd, ContinuousLinearMap.flip_apply]
    have h2 := hb i 2 (by norm_num) z
    simp only [iteratedFDerivNorm] at h2
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at h2
    calc ‖(fderiv ℝ (fderiv ℝ (spinConnectionCoeffs i)) z w) v‖ ≤ ‖fderiv ℝ (fderiv ℝ (spinConnectionCoeffs i)) z w‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ (fderiv ℝ (spinConnectionCoeffs i)) z‖ * ‖w‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ C * ‖w‖ * ‖v‖ := by gcongr
      _ = C * ‖v‖ * ‖w‖ := by ring

theorem exists_bound_abs_structureCoeff (hW : WarpedFrameFormulas) (hLA : NormalizedMetricIdentities) (hMZ : InterpolatedMetricFamilyProperties) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z₀ : ℂ) (x : RealFourSpace) (i j k : Fin 4), |(normalizedHyperbolicProductMetric z₀).orthonormalFrame.structureCoeff i j k x| ≤ C := by
  obtain ⟨B, hB, hb⟩ := exists_bound_iteratedFDerivNorm_derivLogWarps hMZ
  refine ⟨B, hB, fun z₀ x i j k => ?_⟩
  have hv : ∀ f ∈ ({derivAlongReal (logFirstFiberWarp hyperbolicPlaneProductMetric), derivAlongImag (logFirstFiberWarp hyperbolicPlaneProductMetric), derivAlongReal (logSecondFiberWarp hyperbolicPlaneProductMetric), derivAlongImag (logSecondFiberWarp hyperbolicPlaneProductMetric)} : Set (ℂ → ℝ)),
      |f (planeComplexCoord x)| ≤ B := by
    intro f hf
    have e1 := hb 1 0 (by norm_num) (planeComplexCoord x)
    have e3 := hb 3 0 (by norm_num) (planeComplexCoord x)
    simp only [iteratedFDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs, derivRealFirstImagSecondLogWarp, derivImagFirstRealSecondLogWarp] at e1 e3
    simp at e1 e3
    rcases hf with rfl | rfl | rfl | rfl
    · exact e1.1
    · exact e1.2
    · exact e3.2
    · exact e3.1
  have ha := hv (derivAlongReal (logFirstFiberWarp hyperbolicPlaneProductMetric)) (by simp)
  have hb' := hv (derivAlongImag (logFirstFiberWarp hyperbolicPlaneProductMetric)) (by simp)
  have hc := hv (derivAlongReal (logSecondFiberWarp hyperbolicPlaneProductMetric)) (by simp)
  have hd := hv (derivAlongImag (logSecondFiberWarp hyperbolicPlaneProductMetric)) (by simp)
  rw [structureCoeff_normalized_eq hW hLA]
  obtain ⟨s1, s2⟩ := derivAlong_logConformalFactor_hyperbolic_eq_zero (planeComplexCoord x)
  have h0 : hyperbolicPlaneProductMetric.logConformalFactor (planeComplexCoord x) = 0 := rfl
  generalize derivAlongReal (logFirstFiberWarp hyperbolicPlaneProductMetric) (planeComplexCoord x) = a at ha
  generalize derivAlongImag (logFirstFiberWarp hyperbolicPlaneProductMetric) (planeComplexCoord x) = b at hb'
  generalize derivAlongReal (logSecondFiberWarp hyperbolicPlaneProductMetric) (planeComplexCoord x) = c at hc
  generalize derivAlongImag (logSecondFiberWarp hyperbolicPlaneProductMetric) (planeComplexCoord x) = d at hd
  rw [s1, s2, h0]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [abs_neg] <;> assumption

end SpinConnectionCoefficientBounds
end MonopoleEquations
