import MonopoleEquations.LinearizationLimits.BallCutoffRegularizedNorm
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BallIntegralPowFourBound

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {R : ℝ}

theorem integral_norm_pow_four_le_regularized (hSC : ScalarIdentities) (c : BallCutoff R) (hR : 0 < R) {CS : ℝ} (hCS0 : 0 ≤ CS)
    (hCS : ∀ F : RealFourSpace → ℝ, ContDiff ℝ 1 F → HasCompactSupport F →
      ∫ y, F y ^ 4 ≤ CS * (∫ y, ‖fderiv ℝ F y‖ ^ 2) ^ 2)
    {e : Frame} {Γ : Connection W} {u : RealFourSpace → W} {z : RealFourSpace} {K : ℝ} (he : e.IsSmoothOn (ball z (3 * R)))
    (hK : FrameBoundedOn e (ball z (3 * R)) 0 K) (hΓ : Γ.IsMetricOn (ball z (3 * R)))
    (hu : ContDiffOn ℝ ∞ u (ball z (3 * R))) {δ : ℝ} (hδ : 0 < δ) :
    (∫ x in ball z R, ‖u x‖ ^ 4) ≤ CS * (2 * (K ^ 2 + c.derivBound ^ 2) *
      (∫ x in ball z (2 * R), ‖u x‖ ^ 2 + ‖covariantDeriv e Γ u x‖ ^ 2) +
        2 * c.derivBound ^ 2 * δ ^ 2 * volume.real (ball z (2 * R))) ^ 2 := by
  set F := cutoffRegularizedNorm c z u δ with hFdef
  have hF := contDiff_cutoffRegularizedNorm c hR hu hδ
  have hFc : HasCompactSupport F := hasCompactSupport_cutoffRegularizedNorm c z u δ
  have hcu : ContinuousOn (fun x => ‖u x‖) (ball z (3 * R)) := hu.continuousOn.norm
  have hcc : ContinuousOn (fun x => ‖covariantDeriv e Γ u x‖) (ball z (3 * R)) := (continuousOn_covariantDeriv he hΓ hu).norm
  have hI : IntegrableOn (fun x => ‖u x‖ ^ 2 + ‖covariantDeriv e Γ u x‖ ^ 2) (ball z (2 * R)) :=
    integrableOn_ball_of_continuousOn ((hcu.pow 2).add (hcc.pow 2)) (by linarith)
  have hF4c : HasCompactSupport (fun x => F x ^ 4) := by
    simpa [Function.comp_def] using hFc.comp_left (g := fun t : ℝ => t ^ 4) (by simp)
  have hF4i : Integrable (fun x => F x ^ 4) :=
    (hF.continuous.pow 4).integrable_of_hasCompactSupport hF4c
  have hD2c : HasCompactSupport (fun y => ‖fderiv ℝ F y‖ ^ 2) := by
    simpa [Function.comp_def] using (hFc.fderiv ℝ).comp_left (g := fun t : RealFourSpace →L[ℝ] ℝ => ‖t‖ ^ 2) (by simp)
  have hD2i : Integrable (fun y => ‖fderiv ℝ F y‖ ^ 2) :=
    ((hF.continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport hD2c
  have s1 : (∫ x in ball z R, ‖u x‖ ^ 4) ≤ ∫ x in ball z R, F x ^ 4 := by
    refine setIntegral_mono_on (integrableOn_ball_of_continuousOn (hcu.pow 4) (by linarith)) hF4i.integrableOn measurableSet_ball
      fun x hx => ?_
    simp only [hFdef, cutoffRegularizedNorm, (cutoffAt_spec c z).2.2.1 x hx, one_mul]
    have hus : ‖u x‖ ≤ √(‖u x‖ ^ 2 + δ ^ 2) := by
      have := Real.abs_le_sqrt (x := ‖u x‖) (y := ‖u x‖ ^ 2 + δ ^ 2) (by nlinarith)
      rwa [abs_of_nonneg (norm_nonneg _)] at this
    exact pow_le_pow_left₀ (norm_nonneg _) hus 4
  have s2 : (∫ x in ball z R, F x ^ 4) ≤ ∫ x, F x ^ 4 :=
    setIntegral_le_integral hF4i (Eventually.of_forall fun x => by simp only [Pi.zero_apply]; positivity)
  have s4 : ∫ y, ‖fderiv ℝ F y‖ ^ 2 ≤ 2 * (K ^ 2 + c.derivBound ^ 2) *
      (∫ x in ball z (2 * R), ‖u x‖ ^ 2 + ‖covariantDeriv e Γ u x‖ ^ 2) +
        2 * c.derivBound ^ 2 * δ ^ 2 * volume.real (ball z (2 * R)) := by
    have hc : IntegrableOn (fun _ : RealFourSpace => 2 * c.derivBound ^ 2 * δ ^ 2) (ball z (2 * R)) :=
      integrableOn_const measure_ball_lt_top.ne
    have hM : IntegrableOn (fun x => 2 * (K ^ 2 + c.derivBound ^ 2) * (‖u x‖ ^ 2 + ‖covariantDeriv e Γ u x‖ ^ 2))
      (ball z (2 * R)) := Integrable.const_mul hI _
    calc _ ≤ ∫ y, (ball z (2 * R)).indicator (fun x =>
          2 * (K ^ 2 + c.derivBound ^ 2) * (‖u x‖ ^ 2 + ‖covariantDeriv e Γ u x‖ ^ 2) + 2 * c.derivBound ^ 2 * δ ^ 2) y :=
          integral_mono hD2i ((integrable_indicator_iff measurableSet_ball).2 (hM.add hc))
            fun y => sq_norm_fderiv_cutoffRegularizedNorm_le hSC c hR he hK hΓ hu hδ y
      _ = ∫ x in ball z (2 * R),
          (2 * (K ^ 2 + c.derivBound ^ 2) * (‖u x‖ ^ 2 + ‖covariantDeriv e Γ u x‖ ^ 2) + 2 * c.derivBound ^ 2 * δ ^ 2) :=
          integral_indicator measurableSet_ball
      _ = _ := by
          rw [integral_add hM hc, integral_const_mul, setIntegral_const, smul_eq_mul]; ring
  calc _ ≤ CS * (∫ y, ‖fderiv ℝ F y‖ ^ 2) ^ 2 := s1.trans (s2.trans (hCS F hF hFc))
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (integral_nonneg fun _ => by positivity) s4 2) hCS0

end BallIntegralPowFourBound
end MonopoleEquations
