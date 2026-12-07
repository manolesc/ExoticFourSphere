import MonopoleEquations.LinearizationLimits.RegularizedBallPowFourBound
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BallIntegralPowFourBound

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {R : ℝ}

theorem integral_norm_pow_four_le (hSC : ScalarIdentities) (c : BallCutoff R) (hR : 0 < R) {CS : ℝ} (hCS0 : 0 ≤ CS)
    (hCS : ∀ F : RealFourSpace → ℝ, ContDiff ℝ 1 F → HasCompactSupport F →
      ∫ y, F y ^ 4 ≤ CS * (∫ y, ‖fderiv ℝ F y‖ ^ 2) ^ 2)
    {e : Frame} {Γ : Connection W} {u : RealFourSpace → W} {z : RealFourSpace} {K : ℝ} (he : e.IsSmoothOn (ball z (3 * R)))
    (hK : FrameBoundedOn e (ball z (3 * R)) 0 K) (hΓ : Γ.IsMetricOn (ball z (3 * R)))
    (hu : ContDiffOn ℝ ∞ u (ball z (3 * R))) :
    (∫ x in ball z R, ‖u x‖ ^ 4) ≤ CS * (2 * (K ^ 2 + c.derivBound ^ 2)) ^ 2 *
      (∫ x in ball z (2 * R), ‖u x‖ ^ 2 + ‖covariantDeriv e Γ u x‖ ^ 2) ^ 2 := by
  set I := ∫ x in ball z (2 * R), ‖u x‖ ^ 2 + ‖covariantDeriv e Γ u x‖ ^ 2
  set V := volume.real (ball z (2 * R))
  have hc : Continuous fun δ : ℝ => CS * (2 * (K ^ 2 + c.derivBound ^ 2) * I + 2 * c.derivBound ^ 2 * δ ^ 2 * V) ^ 2 := by
    fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h := ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun δ hδ =>
    integral_norm_pow_four_le_regularized hSC c hR hCS0 hCS he hK hΓ hu (δ := δ) hδ)
  calc _ ≤ _ := h
    _ = _ := by ring

theorem volumeReal_ball_eq_pow_four_mul (z : RealFourSpace) {ρ : ℝ} (hρ : 0 < ρ) :
    volume.real (ball z ρ) = ρ ^ 4 * volume.real (ball (0 : RealFourSpace) 1) := by
  rw [measureReal_def, measureReal_def, Measure.addHaar_ball_of_pos _ _ hρ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp

theorem setIntegral_le_mul_sq_radius {z : RealFourSpace} {ρ R C1 I : ℝ} (f : RealFourSpace → ℝ) (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (_hf0 : ∀ x, 0 ≤ f x) (hfi : IntegrableOn f (ball z ρ))
    (hf2i : IntegrableOn (fun x => f x ^ 2) (ball z R))
    (hA : ∫ x in ball z R, f x ^ 2 ≤ C1 * I ^ 2) (hI : ∫ x in ball z ρ, f x ≤ I) (hI0 : 0 ≤ I) :
    ∫ x in ball z ρ, f x ≤ (C1 + volume.real (ball (0 : RealFourSpace) 1)) / 2 * ρ ^ 2 * I := by
  rcases hI0.eq_or_lt with h0 | hpos
  · rw [← h0] at hI ⊢; simpa using hI
  set t := ρ ^ 2 / I with ht
  have ht0 : 0 < t := by positivity
  have hpt : ∀ x, f x ≤ t / 2 * f x ^ 2 + 1 / (2 * t) := fun x => by
    have h : t / 2 * f x ^ 2 + 1 / (2 * t) - f x = (t * f x - 1) ^ 2 / (2 * t) := by
      field_simp; ring
    linarith [div_nonneg (sq_nonneg (t * f x - 1)) (by positivity : (0 : ℝ) ≤ 2 * t)]
  have hf2ρ : IntegrableOn (fun x => f x ^ 2) (ball z ρ) := hf2i.mono_set (ball_subset_ball hρR)
  have h1 : ∫ x in ball z ρ, f x ≤ ∫ x in ball z ρ, (t / 2 * f x ^ 2 + 1 / (2 * t)) :=
    setIntegral_mono_on hfi ((Integrable.const_mul hf2ρ _).add (integrableOn_const measure_ball_lt_top.ne))
      measurableSet_ball fun x _ => hpt x
  have h2 : ∫ x in ball z ρ, f x ^ 2 ≤ ∫ x in ball z R, f x ^ 2 :=
    setIntegral_mono_set hf2i (Eventually.of_forall fun x => by simp only [Pi.zero_apply]; positivity)
      (Eventually.of_forall (ball_subset_ball hρR))
  rw [integral_add (Integrable.const_mul hf2ρ _) (integrableOn_const measure_ball_lt_top.ne),
    integral_const_mul, setIntegral_const, smul_eq_mul, volumeReal_ball_eq_pow_four_mul z hρ] at h1
  set c4 := volume.real (ball (0 : RealFourSpace) 1)
  calc _ ≤ _ := h1
    _ ≤ t / 2 * (C1 * I ^ 2) + ρ ^ 4 * c4 * (1 / (2 * t)) := by gcongr; exact h2.trans hA
    _ = _ := by rw [ht]; field_simp

end BallIntegralPowFourBound

open BallIntegralPowFourBound in
theorem covariantBallEstimate [Fact ScalarIdentities] : CovariantBallEstimate := by
  intro K R hR
  obtain ⟨c⟩ := nonempty_ballCutoff hR
  obtain ⟨CS, hCS0, hCS⟩ := exists_integral_pow_four_le_fderiv
  set C1 := CS * (2 * (K ^ 2 + c.derivBound ^ 2)) ^ 2
  set c4 := volume.real (ball (0 : RealFourSpace) 1)
  have hC1 : 0 ≤ C1 := mul_nonneg hCS0 (by positivity)
  have hc4 : 0 ≤ c4 := measureReal_nonneg
  refine ⟨C1 + (C1 + c4) / 2 + 1, by linarith [div_nonneg (add_nonneg hC1 hc4) zero_le_two], ?_⟩
  intro W _ _ _ e Γ u z he hK hΓ hu
  have hSC : ScalarIdentities := Fact.out
  have h1 := integral_norm_pow_four_le hSC c hR hCS0 hCS he hK hΓ hu
  set I := ∫ x in ball z (2 * R), ‖u x‖ ^ 2 + ‖covariantDeriv e Γ u x‖ ^ 2
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_ball fun x _ => by positivity
  have hcu : ContinuousOn (fun x => ‖u x‖) (ball z (3 * R)) := hu.continuousOn.norm
  have hcc : ContinuousOn (fun x => ‖covariantDeriv e Γ u x‖) (ball z (3 * R)) := (continuousOn_covariantDeriv he hΓ hu).norm
  have hCge : C1 ≤ C1 + (C1 + c4) / 2 + 1 := by
    have := div_nonneg (add_nonneg hC1 hc4) (zero_le_two (α := ℝ)); linarith
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right hCge (sq_nonneg I)), fun ρ hρ => ?_⟩
  have hI2 : ∫ x in ball z ρ, ‖u x‖ ^ 2 ≤ I := by
    calc _ ≤ ∫ x in ball z (2 * R), ‖u x‖ ^ 2 :=
          setIntegral_mono_set (integrableOn_ball_of_continuousOn (hcu.pow 2) (by linarith))
            (Eventually.of_forall fun x => by simp only [Pi.zero_apply]; positivity)
            (Eventually.of_forall (ball_subset_ball (by linarith [hρ.2])))
      _ ≤ I := setIntegral_mono_on (integrableOn_ball_of_continuousOn (hcu.pow 2) (by linarith))
            (integrableOn_ball_of_continuousOn ((hcu.pow 2).add (hcc.pow 2)) (by linarith)) measurableSet_ball
            fun x _ => by nlinarith [sq_nonneg ‖covariantDeriv e Γ u x‖]
  have hA : ∫ x in ball z R, (‖u x‖ ^ 2) ^ 2 ≤ C1 * I ^ 2 := by
    simpa only [← pow_mul] using h1
  have h2 := setIntegral_le_mul_sq_radius (z := z) (R := R) (fun x => ‖u x‖ ^ 2) hρ.1 hρ.2 (fun x => by positivity)
    (integrableOn_ball_of_continuousOn (hcu.pow 2) (by linarith [hρ.2])) (integrableOn_ball_of_continuousOn ((hcu.pow 2).pow 2) (by linarith)) hA hI2 hI0
  calc _ ≤ _ := h2
    _ ≤ (C1 + (C1 + c4) / 2 + 1) * ρ ^ 2 * I := by
        gcongr; linarith

instance instFactBallEmbeddingInequality [Fact ScalarIdentities] : Fact CovariantBallEstimate := ⟨covariantBallEstimate⟩

end MonopoleEquations
