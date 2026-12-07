import MonopoleEquations.BubblingCompactness.SubsolutionEllipsoidMeanDerivative
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open EllipsoidMeanDerivative

theorem meanValueInequality : MeanValueInequality := by
  intro K
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = max K 1 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K₁ := hK₁ ▸ le_max_right _ _
  have hKK : K ≤ K₁ := hK₁ ▸ le_max_left _ _
  obtain ⟨P, hP0, hP⟩ := exists_norm_iteratedFDeriv_radialBump_le
  obtain ⟨Q, hQ⟩ := exists_radialBumpWeight_le
  have hQ0 : 0 ≤ Q := (radialBumpWeight_nonneg 0).trans (hQ 0)
  have hIχ0 : 0 < ∫ z, radialBumpWeight z := integral_radialBumpWeight_pos
  have hIψ0 : 0 ≤ ∫ z, radialBump z := integral_nonneg radialBump_nonneg
  have hvol₀ : 0 ≤ volume.real (closedBall (0 : RealFourSpace) 1) := measureReal_nonneg
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = 1408 * P * K₁ ^ 4 * volume.real (closedBall (0 : RealFourSpace) 1) := ⟨_, rfl⟩
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  obtain ⟨A1, hA1⟩ : ∃ A1, A1 = 4096 * K₁ ^ 20 * Q := ⟨_, rfl⟩
  have hA10 : 0 ≤ A1 := by rw [hA1]; positivity
  refine ⟨(A1 + (∫ z, radialBump z) + C1 + 1) / ∫ z, radialBumpWeight z, by positivity, ?_⟩
  intro e u x ρ S B hρ hρ1 hB he hK hu hsub
  have hx : x ∈ ball x ρ := mem_ball_self hρ
  obtain ⟨Tq, hTq⟩ := he.isInvertible x hx
  have hT : e x = Tq := hTq.symm
  have hTn : ‖(Tq : RealFourSpace →L[ℝ] RealFourSpace)‖ ≤ K₁ := by
    rw [← hT]
    have := (hK x hx).2 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at this; linarith
  have hTi : ‖(Tq.symm : RealFourSpace →L[ℝ] RealFourSpace)‖ ≤ K₁ := by
    have h1 := (hK x hx).1
    have : e.coframe x = (Tq.symm : RealFourSpace →L[ℝ] RealFourSpace) := by
      simp only [Frame.coframe, hT, ContinuousLinearMap.inverse_equiv]
    rw [this] at h1; linarith
  have hS0 : 0 ≤ S := (hsub x hx).1.trans (hsub x hx).2.1
  have hK4 : 1 ≤ K₁ ^ 4 := one_le_pow₀ hK1
  have hK4p : 0 < K₁ ^ 4 := by linarith
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 = ρ / (8 * K₁ ^ 4) := ⟨_, rfl⟩
  have ht0p : 0 < t0 := by rw [ht0]; positivity
  have ht0ρ : t0 ≤ ρ / 8 := by
    rw [ht0]; exact div_le_div_of_nonneg_left hρ.le (by norm_num) (by linarith)
  have hK1K4 : K₁ ≤ K₁ ^ 4 := le_self_pow₀ hK1 (by norm_num)
  have ht0K : t0 * K₁ ≤ ρ / 8 := by
    rw [ht0, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have ht0K4 : 2 * K₁ ^ 4 * t0 ≤ 1 := by
    rw [ht0]; field_simp; linarith
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * t0 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hrK : r * K₁ ≤ ρ / 4 := by rw [hr]; nlinarith
  have hderiv : ∀ t, |t| < r → HasDerivAt (fun t => weightedEllipsoidMean u x Tq t + B * (∫ z, radialBump z) * t ^ 2 / 2 +
      C1 * S * t) (weightedEllipsoidMeanDeriv u x Tq t + B * (∫ z, radialBump z) * t + C1 * S) t := by
    intro t ht
    have h1 := hasDerivAt_weightedEllipsoidMean hρ hu hTn hr0 hrK ht
    have h2 : HasDerivAt (fun t : ℝ => B * (∫ z, radialBump z) * t ^ 2 / 2) (B * (∫ z, radialBump z) * t) t := by
      refine (((hasDerivAt_pow 2 t).const_mul (B * ∫ z, radialBump z)).div_const 2).congr_deriv ?_
      norm_num; ring
    have h3 : HasDerivAt (fun t : ℝ => C1 * S * t) (C1 * S) t := by
      simpa using (hasDerivAt_id t).const_mul (C1 * S)
    exact (h1.add h2).add h3
  have hin : ∀ t ∈ Icc 0 t0, |t| < r := fun t ht => by
    rw [abs_of_nonneg ht.1, hr]; linarith [ht.2]
  have hmono : MonotoneOn (fun t => weightedEllipsoidMean u x Tq t + B * (∫ z, radialBump z) * t ^ 2 / 2 + C1 * S * t)
      (Icc 0 t0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t0)
    · intro t ht; exact (hderiv t (hin t ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t (hin t (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t (hin t (Ioo_subset_Icc_self ht))).deriv]
      have hta : 2 * K₁ ^ 4 * t ≤ 1 := by nlinarith [ht.2]
      have htK : t * K₁ ≤ ρ / 4 := by nlinarith [ht.2]
      have := le_weightedEllipsoidMeanDeriv_of_subsolution he hK hKK hK1 hρ hT hTi hTn hu hsub ht.1 hta htK hP
      have hc : C1 * S = 1408 * P * K₁ ^ 4 * S * volume.real (closedBall (0 : RealFourSpace) 1) := by
        rw [hC1]; ring
      linarith [this]
  have hN := hmono ⟨le_rfl, ht0p.le⟩ ⟨ht0p.le, le_rfl⟩ ht0p.le
  simp only at hN
  have hM0 : weightedEllipsoidMean u x Tq 0 = u x * ∫ z, radialBumpWeight z := by
    simp only [weightedEllipsoidMean, zero_smul, add_zero]; rw [integral_mul_const, mul_comm]
  have hint : IntegrableOn u (ball x ρ) :=
    IntegrableOn.of_bound measure_ball_lt_top
      (hu.continuousOn.aestronglyMeasurable measurableSet_ball) S
      ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun y hy => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hsub y hy).1]; exact (hsub y hy).2.1))
  have hhi : Integrable ((ball x ρ).indicator u) := hint.integrable_indicator measurableSet_ball
  have hh0 : ∀ y, 0 ≤ (ball x ρ).indicator u y := fun y => by
    by_cases hy : y ∈ ball x ρ
    · rw [indicator_of_mem hy]; exact (hsub y hy).1
    · rw [indicator_of_notMem hy]
  have ht0r : |t0| < r := by rw [abs_of_pos ht0p, hr]; linarith
  have hLc : Continuous (fun z => radialBumpWeight z * u (x + t0 • Tq z)) :=
    continuous_of_continuousOn_of_zero_outside isOpen_ball_zero_two isClosed_closedBall closedBall_zero_one_subset_ball_zero_two
      (continuous_radialBumpWeight.continuousOn.mul (hu.continuousOn.comp (by fun_prop)
        (mapsTo_add_smul_ball_two hρ hu hTn hr0 hrK ht0r))) fun z hz => by simp [radialBumpWeight_eq_zero_of_not_mem_closedBall hz]
  have hLi : Integrable (fun z => radialBumpWeight z * u (x + t0 • Tq z)) :=
    hLc.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall 0 1) fun z hz => by simp [radialBumpWeight_eq_zero_of_not_mem_closedBall hz])
  have hRi := (integrable_comp_add_smul_linearEquiv Tq x ht0p.ne' hhi).const_mul Q
  have hI0 : 0 ≤ ∫ y in ball x ρ, u y := setIntegral_nonneg measurableSet_ball fun y hy => (hsub y hy).1
  have hMt0 : weightedEllipsoidMean u x Tq t0 ≤ Q * ((t0 ^ 4)⁻¹ * (K₁ ^ 4 * ∫ y in ball x ρ, u y)) := by
    unfold weightedEllipsoidMean
    refine (integral_mono hLi hRi fun z => ?_).trans ?_
    · show radialBumpWeight z * u (x + t0 • Tq z) ≤ Q * (ball x ρ).indicator u (x + t0 • Tq z)
      by_cases hz : z ∈ closedBall (0 : RealFourSpace) 1
      · have hy := closedBall_subset_ball (half_lt_self hρ) (mapsTo_add_smul_closedBall hρ hu hTn hr0 hrK ht0r hz)
        rw [indicator_of_mem hy]
        exact mul_le_mul_of_nonneg_right (hQ z) (hsub _ hy).1
      · rw [radialBumpWeight_eq_zero_of_not_mem_closedBall hz, zero_mul]; exact mul_nonneg hQ0 (hh0 _)
    · rw [integral_const_mul, EllipsoidMeanDerivative.integral_comp_add_smul_linearEquiv Tq x t0, integral_indicator measurableSet_ball,
        abs_of_pos (by positivity : (0 : ℝ) < (t0 ^ 4)⁻¹)]
      have hd := abs_inv_det_le Tq hTi
      gcongr
  have hkey : u x * (∫ z, radialBumpWeight z) ≤ Q * ((t0 ^ 4)⁻¹ * (K₁ ^ 4 * ∫ y in ball x ρ, u y)) +
      B * (∫ z, radialBump z) * t0 ^ 2 / 2 + C1 * S * t0 := by
    rw [← hM0]; simp at hN; linarith
  have ht04 : (t0 ^ 4)⁻¹ = 4096 * K₁ ^ 16 / ρ ^ 4 := by
    rw [ht0]; field_simp; ring
  have e1 : Q * ((t0 ^ 4)⁻¹ * (K₁ ^ 4 * ∫ y in ball x ρ, u y)) =
      A1 * ((∫ y in ball x ρ, u y) / ρ ^ 4) := by
    rw [ht04, hA1]; field_simp
  have e2 : B * (∫ z, radialBump z) * t0 ^ 2 / 2 ≤ (∫ z, radialBump z) * (B * ρ ^ 2) := by
    have : t0 ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ ht0p.le (by linarith) 2
    have hBI : 0 ≤ B * ∫ z, radialBump z := mul_nonneg hB hIψ0
    nlinarith [mul_le_mul_of_nonneg_left this hBI, sq_nonneg t0]
  have e3 : C1 * S * t0 ≤ C1 * (ρ * S) := by
    have := mul_le_mul_of_nonneg_left (show t0 ≤ ρ by linarith) (mul_nonneg hC10 hS0)
    calc C1 * S * t0 ≤ C1 * S * ρ := this
      _ = C1 * (ρ * S) := by ring
  have X1 : 0 ≤ (∫ y in ball x ρ, u y) / ρ ^ 4 := by positivity
  have X2 : 0 ≤ B * ρ ^ 2 := by positivity
  have X3 : 0 ≤ ρ * S := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hIχ0]
  rw [e1] at hkey
  have f1 : A1 * ((∫ y in ball x ρ, u y) / ρ ^ 4) ≤
      (A1 + (∫ z, radialBump z) + C1 + 1) * ((∫ y in ball x ρ, u y) / ρ ^ 4) :=
    mul_le_mul_of_nonneg_right (by linarith) X1
  have f2 : (∫ z, radialBump z) * (B * ρ ^ 2) ≤ (A1 + (∫ z, radialBump z) + C1 + 1) * (B * ρ ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) X2
  have f3 : C1 * (ρ * S) ≤ (A1 + (∫ z, radialBump z) + C1 + 1) * (ρ * S) :=
    mul_le_mul_of_nonneg_right (by linarith) X3
  have f4 : (A1 + (∫ z, radialBump z) + C1 + 1) * ((∫ y in ball x ρ, u y) / ρ ^ 4 + B * ρ ^ 2 + ρ * S) =
      (A1 + (∫ z, radialBump z) + C1 + 1) * ((∫ y in ball x ρ, u y) / ρ ^ 4) +
      (A1 + (∫ z, radialBump z) + C1 + 1) * (B * ρ ^ 2) + (A1 + (∫ z, radialBump z) + C1 + 1) * (ρ * S) := by ring
  rw [f4]; linarith

instance instFactMeanValueInequality : Fact MeanValueInequality := ⟨meanValueInequality⟩

end MonopoleEquations
