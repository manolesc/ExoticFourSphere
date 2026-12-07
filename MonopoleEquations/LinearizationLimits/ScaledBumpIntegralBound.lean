import MonopoleEquations.LinearizationLimits.ScaledBumpFunction
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ScaledBumpFunction

theorem det_ne_zero_of_isInvertible {F : RealFourSpace →L[ℝ] RealFourSpace} (h : F.IsInvertible) : F.det ≠ 0 := by
  obtain ⟨e, rfl⟩ := h
  exact (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero

theorem continuousOn_volumeDensity (e : Frame) {U : Set RealFourSpace} (he : e.IsSmoothOn U) : ContinuousOn e.volumeDensity U := by
  have hd : ContinuousOn (fun y => (e y).det) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn he.contDiffOn.continuousOn
  exact hd.abs.inv₀ fun y hy => abs_ne_zero.mpr (det_ne_zero_of_isInvertible (he.isInvertible y hy))

theorem setIntegral_le_mul_volume_closedBall {U : Set RealFourSpace} (hU : MeasurableSet U) {x : RealFourSpace} {r H : ℝ} (hB : closedBall x r ⊆ U)
    {h : RealFourSpace → ℝ} (h0 : ∀ y ∈ U \ closedBall x r, h y = 0) (hH : ∀ y ∈ closedBall x r, ‖h y‖ ≤ H) :
    ∫ y in U, h y ≤ H * volume.real (closedBall x r) := by
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU hB h0]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top hH

theorem volume_real_closedBall_eq_pow_mul (x : RealFourSpace) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall x r) = r ^ 4 * volume.real (ball (0 : RealFourSpace) 1) := by
  simp only [Measure.real, Measure.addHaar_closedBall _ x hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr 4)]

theorem exists_radius_integral_scaledBump_le (e : Frame) {U : Set RealFourSpace} (he : e.IsSmoothOn U) {x : RealFourSpace} {R : ℝ} (hR : 0 < R)
    (hB : closedBall x R ⊆ U) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, 2 * ρ ≤ R ∧ ∫ y in U, scaledBump ρ x y * e.volumeDensity y ≤ η ∧
      ∫ y in U, ‖covariantDeriv e (0 : Connection ℝ) (scaledBump ρ x) y‖ ^ 2 * e.volumeDensity y ≤ η := by
  have hQ : IsCompact (closedBall x R) := isCompact_closedBall x R
  obtain ⟨Vm', hVm'⟩ := hQ.exists_bound_of_continuousOn ((continuousOn_volumeDensity e he).mono hB)
  obtain ⟨Em', hEm'⟩ := hQ.exists_bound_of_continuousOn (he.contDiffOn.continuousOn.mono hB)
  obtain ⟨C0, hC00, hC0⟩ := exists_bound_norm_fderiv_unitBump
  set Vm := max Vm' 0
  set Em := max Em' 0
  have hVm : ∀ y ∈ closedBall x R, ‖e.volumeDensity y‖ ≤ Vm := fun y hy => (hVm' y hy).trans (le_max_left _ _)
  have hEm : ∀ y ∈ closedBall x R, ‖e y‖ ≤ Em := fun y hy => (hEm' y hy).trans (le_max_left _ _)
  have hVm0 : 0 ≤ Vm := le_max_right _ _
  have hEm0 : 0 ≤ Em := le_max_right _ _
  set c1 := volume.real (ball (0 : RealFourSpace) 1)
  have hc1 : 0 ≤ c1 := measureReal_nonneg
  set A1 := 16 * Vm * c1
  set A2 := 64 * C0 ^ 2 * Em ^ 2 * Vm * c1
  have hA1 : 0 ≤ A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  set q := η / (A1 + A2 + 1)
  have hq : 0 < q := by positivity
  set ρ := min (min (R / 2) 1) (Real.sqrt q)
  have hρ : 0 < ρ := lt_min (lt_min (by linarith) one_pos) (Real.sqrt_pos.2 hq)
  have hρR : 2 * ρ ≤ R := by
    have := (min_le_left _ _).trans (min_le_left (R / 2) 1) (a := ρ)
    linarith
  have hρ1 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hρq : ρ ^ 2 ≤ q := by
    have h1 : ρ ≤ Real.sqrt q := min_le_right _ _
    calc ρ ^ 2 ≤ Real.sqrt q ^ 2 := pow_le_pow_left₀ hρ.le h1 2
      _ = q := Real.sq_sqrt hq.le
  have hq' : q * (A1 + A2 + 1) = η := by simp only [q]; field_simp
  have h2ρ : closedBall x (2 * ρ) ⊆ U := (closedBall_subset_closedBall hρR).trans hB
  have h2ρQ : closedBall x (2 * ρ) ⊆ closedBall x R := closedBall_subset_closedBall hρR
  have hvb := volume_real_closedBall_eq_pow_mul x (r := 2 * ρ) (by positivity)
  have hout : ∀ y ∈ U \ closedBall x (2 * ρ), 2 * ρ < dist y x := fun y hy => by
    have := hy.2; rw [mem_closedBall, not_le] at this; exact this
  refine ⟨ρ, hρ, hρR, ?_, ?_⟩
  · refine (setIntegral_le_mul_volume_closedBall he.isOpen.measurableSet h2ρ (H := 1 * Vm) ?_ ?_).trans ?_
    · intro y hy; rw [scaledBump_eq_zero_of_two_mul_le_dist hρ (hout y hy).le, zero_mul]
    · intro y hy
      rw [norm_mul]
      refine mul_le_mul ?_ (hVm y (h2ρQ hy)) (norm_nonneg _) zero_le_one
      rw [Real.norm_eq_abs, abs_of_nonneg (scaledBump_nonneg _ _ _)]; exact scaledBump_le_one _ _ _
    · rw [hvb]
      have h4 : ρ ^ 4 ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ.le hρ1 (by norm_num)
      calc 1 * Vm * ((2 * ρ) ^ 4 * c1) = A1 * ρ ^ 4 := by simp only [A1]; ring
        _ ≤ A1 * q := by gcongr; exact h4.trans hρq
        _ ≤ q * (A1 + A2 + 1) := by nlinarith
        _ = η := hq'
  · refine (setIntegral_le_mul_volume_closedBall he.isOpen.measurableSet h2ρ (H := 4 * (C0 / ρ * Em) ^ 2 * Vm) ?_ ?_).trans ?_
    · intro y hy
      rw [covariantDeriv_zero_eq_zero_of_eventuallyEq_zero e (scaledBump_eventuallyEq_zero_of_two_mul_lt_dist hρ (hout y hy)), norm_zero]; ring
    · intro y hy
      rw [norm_mul, norm_pow, norm_norm]
      refine mul_le_mul ((norm_covariantDeriv_zero_sq_le e _ y).trans ?_) (hVm y (h2ρQ hy)) (norm_nonneg _) (by positivity)
      gcongr
      · exact norm_fderiv_scaledBump_le hC0 hρ x y
      · exact hEm y (h2ρQ hy)
    · rw [hvb]
      calc 4 * (C0 / ρ * Em) ^ 2 * Vm * ((2 * ρ) ^ 4 * c1) = A2 * ρ ^ 2 := by
            simp only [A2]; field_simp; ring
        _ ≤ A2 * q := by gcongr
        _ ≤ q * (A1 + A2 + 1) := by nlinarith
        _ = η := hq'

end ScaledBumpFunction
end MonopoleEquations
