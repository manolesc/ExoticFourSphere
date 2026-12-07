import MonopoleEquations.WeightedAnalysis.LogarithmicNormDerivatives
open scoped Quaternion Topology RealInnerProductSpace ContDiff
open Filter
noncomputable section
namespace MonopoleEquations
namespace WarpedMetricAsymptotics
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem slowWeight_pos (hG : ScaleFunctionsProperties) (z : ℂ) : 0 < slowWeight z := lt_of_lt_of_le one_pos (hG.2.2.1 z).2.2.1
theorem lengthScale_pos (hG : ScaleFunctionsProperties) (z : ℂ) : 0 < lengthScale z := (hG.2.2.1 z).1
theorem coshWeight_pos (z : ℂ) : 0 < coshWeight z := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)
theorem fiberWarpProduct_warpedMetric_pos (hZ : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) : 0 < (warpedMetric τ).fiberWarpProduct z := by
  have h := (hZ.2.2.2.2.2.1 τ hτ).2.2.2.2 z
  have hP := h.2.2.2.2.1
  have hQ := h.2.2.2.2.2.1
  show 0 < (warpedMetric τ).firstFiberWarp z * (warpedMetric τ).secondFiberWarp z
  exact mul_pos (by linarith) (by linarith)
theorem coshWeight_eq_fiberWarpProduct_warpedMetric_one (hZ : InterpolatedMetricFamilyProperties) : (fun w => coshWeight w) = fun w => (warpedMetric 1).fiberWarpProduct w := by
  funext w; rw [hZ.2.2.2.1]; rfl

theorem differentiableAt_slowWeight (hG : ScaleFunctionsProperties) {z : ℂ} (hz : z ∈ originComplement) : DifferentiableAt ℝ slowWeight z :=
  ((hG.2.2.2.2.2.2.1 : IsWeight slowWeight).contDiffOn.contDiffAt (isOpen_puncturedPlane.mem_nhds hz)).differentiableAt (by simp)
theorem differentiableAt_firstFiberWarp (hZ : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) :
    DifferentiableAt ℝ (warpedMetric τ).firstFiberWarp z := ((hZ.2.2.2.2.2.1 τ hτ).2.1.differentiable (by simp)) z
theorem differentiableAt_secondFiberWarp (hZ : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) :
    DifferentiableAt ℝ (warpedMetric τ).secondFiberWarp z := ((hZ.2.2.2.2.2.1 τ hτ).2.2.1.differentiable (by simp)) z

theorem firstFiberWarp_pos (hZ : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) : 0 < (warpedMetric τ).firstFiberWarp z := by
  have h := ((hZ.2.2.2.2.2.1 τ hτ).2.2.2.2 z).2.2.2.2.1; linarith
theorem secondFiberWarp_pos (hZ : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) : 0 < (warpedMetric τ).secondFiberWarp z := by
  have h := ((hZ.2.2.2.2.2.1 τ hτ).2.2.2.2 z).2.2.2.2.2.1; linarith

theorem log_fiberWarpProduct_eq_add (hZ : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    (fun w => Real.log ((warpedMetric τ).fiberWarpProduct w)) = fun w => logFirstFiberWarp (warpedMetric τ) w + logSecondFiberWarp (warpedMetric τ) w := by
  funext w
  show Real.log ((warpedMetric τ).firstFiberWarp w * (warpedMetric τ).secondFiberWarp w) = _
  rw [Real.log_mul (firstFiberWarp_pos hZ hτ w).ne' (secondFiberWarp_pos hZ hτ w).ne']; rfl

theorem differentiableAt_logFirstFiberWarp (hZ : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) :
    DifferentiableAt ℝ (logFirstFiberWarp (warpedMetric τ)) z := (differentiableAt_firstFiberWarp hZ hτ z).log (firstFiberWarp_pos hZ hτ z).ne'
theorem differentiableAt_logSecondFiberWarp (hZ : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) :
    DifferentiableAt ℝ (logSecondFiberWarp (warpedMetric τ)) z := (differentiableAt_secondFiberWarp hZ hτ z).log (secondFiberWarp_pos hZ hτ z).ne'

theorem differentiableAt_logWeights (hG : ScaleFunctionsProperties) (hZ : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ originComplement)
    (i : Fin 4) : DifferentiableAt ℝ (logWeights τ i) z := by
  fin_cases i
  · exact (differentiableAt_slowWeight hG hz).log (slowWeight_pos hG z).ne'
  · show DifferentiableAt ℝ (fun w => Real.log ((warpedMetric τ).fiberWarpProduct w)) z
    rw [log_fiberWarpProduct_eq_add hZ hτ]; exact (differentiableAt_logFirstFiberWarp hZ hτ z).add (differentiableAt_logSecondFiberWarp hZ hτ z)
  · show DifferentiableAt ℝ (fun w => Real.log (coshWeight w)) z
    have e : (fun w => Real.log (coshWeight w)) = fun w => Real.log ((warpedMetric 1).fiberWarpProduct w) := by
      funext w; rw [congrFun (coshWeight_eq_fiberWarpProduct_warpedMetric_one hZ) w]
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rw [e, log_fiberWarpProduct_eq_add hZ h1]; exact (differentiableAt_logFirstFiberWarp hZ h1 z).add (differentiableAt_logSecondFiberWarp hZ h1 z)
  · exact (hasFDerivAt_log_norm hz).differentiableAt

theorem hasFDerivAt_logWeights (hG : ScaleFunctionsProperties) (hZ : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ originComplement)
    (i : Fin 4) : HasFDerivAt (logWeights τ i) (logWeightDeriv τ z i) z := (differentiableAt_logWeights hG hZ hτ hz i).hasFDerivAt

theorem logWeightDeriv_three {τ : ℝ} {z : ℂ} (hz : z ≠ 0) : logWeightDeriv τ z 3 = fderivLogNorm z := (hasFDerivAt_log_norm hz).fderiv

theorem logWeightDeriv_zero_apply (hG : ScaleFunctionsProperties) {τ : ℝ} {z : ℂ} (hz : z ∈ originComplement) (v : ℂ) :
    logWeightDeriv τ z 0 v = (slowWeight z)⁻¹ * fderiv ℝ slowWeight z v := by
  have h := ((differentiableAt_slowWeight hG hz).hasFDerivAt).log (slowWeight_pos hG z).ne'
  show fderiv ℝ (fun w => Real.log (slowWeight w)) z v = _
  rw [h.fderiv]; rfl

theorem abs_logWeightDeriv_one_le (hZ : InterpolatedMetricFamilyProperties) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) (j : Fin 2) :
    |logWeightDeriv τ z 1 (coordDirection j)| ≤ |derivAlongReal (logFirstFiberWarp (warpedMetric τ)) z| + |derivAlongImag (logFirstFiberWarp (warpedMetric τ)) z| + |derivAlongReal (logSecondFiberWarp (warpedMetric τ)) z| +
      |derivAlongImag (logSecondFiberWarp (warpedMetric τ)) z| := by
  have e : logWeightDeriv τ z 1 = fderiv ℝ (logFirstFiberWarp (warpedMetric τ)) z + fderiv ℝ (logSecondFiberWarp (warpedMetric τ)) z := by
    show fderiv ℝ (fun w => Real.log ((warpedMetric τ).fiberWarpProduct w)) z = _
    rw [log_fiberWarpProduct_eq_add hZ hτ]; exact fderiv_add (differentiableAt_logFirstFiberWarp hZ hτ z) (differentiableAt_logSecondFiberWarp hZ hτ z)
  rw [e]
  fin_cases j
  · simp only [coordDirection, ContinuousLinearMap.add_apply]
    have := abs_add_le (derivAlongReal (logFirstFiberWarp (warpedMetric τ)) z) (derivAlongReal (logSecondFiberWarp (warpedMetric τ)) z)
    simp only [derivAlongReal, derivAlongImag] at this ⊢
    simp only [Fin.zero_eta, Matrix.cons_val_zero]
    linarith [abs_nonneg (fderiv ℝ (logFirstFiberWarp (warpedMetric τ)) z Complex.I), abs_nonneg (fderiv ℝ (logSecondFiberWarp (warpedMetric τ)) z Complex.I)]
  · simp only [coordDirection, ContinuousLinearMap.add_apply]
    have := abs_add_le (derivAlongImag (logFirstFiberWarp (warpedMetric τ)) z) (derivAlongImag (logSecondFiberWarp (warpedMetric τ)) z)
    simp only [derivAlongReal, derivAlongImag] at this ⊢
    simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith [abs_nonneg (fderiv ℝ (logFirstFiberWarp (warpedMetric τ)) z 1), abs_nonneg (fderiv ℝ (logSecondFiberWarp (warpedMetric τ)) z 1)]

theorem exists_abs_logWeightDeriv_fiberWarp_le (hZ : InterpolatedMetricFamilyProperties) : ∃ C, 0 ≤ C ∧ ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ j,
    |logWeightDeriv τ z 1 (coordDirection j)| ≤ C * ‖z‖ ∧ |logWeightDeriv τ z 2 (coordDirection j)| ≤ C * ‖z‖ := by
  obtain ⟨C, hC⟩ := hZ.2.2.2.2.2.2.2.1 0
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨max C 0, le_max_right _ _, fun τ hτ z hz j => ⟨?_, ?_⟩⟩
  · refine (abs_logWeightDeriv_one_le hZ hτ z j).trans ?_
    exact ((hC τ hτ z).2.2.2.2.2 hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have e : logWeightDeriv τ z 2 = logWeightDeriv 1 z 1 := by
      show fderiv ℝ (fun w => Real.log (coshWeight w)) z = fderiv ℝ (fun w => Real.log ((warpedMetric 1).fiberWarpProduct w)) z
      congr 1; funext w; rw [congrFun (coshWeight_eq_fiberWarpProduct_warpedMetric_one hZ) w]
    rw [e]
    refine (abs_logWeightDeriv_one_le hZ h1 z j).trans ?_
    exact ((hC 1 h1 z).2.2.2.2.2 hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

theorem exists_lengthScale_mul_logWeightDeriv_slowWeight_le (hG : ScaleFunctionsProperties) (hT : ScaledDerivBoundedCalculus) : ∃ C, 0 ≤ C ∧ ∀ τ : ℝ, ∀ z ∈ originComplement, ∀ j,
    |lengthScale z * logWeightDeriv τ z 0 (coordDirection j)| ≤ C / slowWeight z := by
  obtain ⟨C, hC⟩ := ((hT (ℂ →L[ℝ] ℝ) ℝ ℝ).2.2.2.1 0 _ hG.2.2.2.2.2.2.2.2.1).2.1
  refine ⟨max C 0, le_max_right _ _, fun τ z hz j => ?_⟩
  have h := hC z hz
  rw [Real.rpow_zero, mul_one, norm_smul, Real.norm_eq_abs, abs_of_pos (lengthScale_pos hG z)] at h
  have hr := slowWeight_pos hG z
  rw [logWeightDeriv_zero_apply hG hz, le_div_iff₀ hr]
  have h2 : |fderiv ℝ slowWeight z (coordDirection j)| ≤ ‖fderiv ℝ slowWeight z‖ := by
    have := (fderiv ℝ slowWeight z).le_opNorm (coordDirection j)
    rw [norm_coordDirection, mul_one, Real.norm_eq_abs] at this; exact this
  calc |lengthScale z * ((slowWeight z)⁻¹ * fderiv ℝ slowWeight z (coordDirection j))| * slowWeight z
      = lengthScale z * |fderiv ℝ slowWeight z (coordDirection j)| := by
        rw [abs_mul, abs_mul, abs_of_pos (lengthScale_pos hG z), abs_inv, abs_of_pos hr]
        field_simp
    _ ≤ lengthScale z * ‖fderiv ℝ slowWeight z‖ := mul_le_mul_of_nonneg_left h2 (lengthScale_pos hG z).le
    _ ≤ max C 0 := h.trans (le_max_left _ _)

end WarpedMetricAsymptotics
end MonopoleEquations
