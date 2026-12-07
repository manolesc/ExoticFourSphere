import MonopoleEquations.PhaseTransitionEnergy.BallOscillationDoubleIntegral
open scoped ENNReal Topology
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace BallOscillationBound

theorem integral_integral_abs_sub_le_mul_integral_norm_fderiv {x : RealFourSpace} {ρ : ℝ} (hρ : 0 < ρ) {W' : Set RealFourSpace} {u : RealFourSpace → ℝ} (hW : IsOpen W')
    (hBW : Metric.closedBall x ρ ⊆ W') (hu : ContDiffOn ℝ 1 u W') :
    ∫ y in Metric.closedBall x ρ, ∫ z in Metric.closedBall x ρ, |u y - u z| ≤
      (2 * ρ * 16 * (volume (Metric.closedBall x ρ)).toReal) *
        ∫ y in Metric.closedBall x ρ, ‖fderiv ℝ u y‖ := by
  have hVt : volume (Metric.closedBall x ρ) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hLe0 := lintegral_lintegral_enorm_sub_le_mul_lintegral_enorm_fderiv hW hBW hu
  set B := Metric.closedBall x ρ with hB
  have hBc : IsCompact B := isCompact_closedBall x ρ
  have hcu : ContinuousOn u B := hu.continuousOn.mono hBW
  have hcd : ContinuousOn (fderiv ℝ u) B := (hu.continuousOn_fderiv_of_isOpen hW le_rfl).mono hBW
  have hI : Integrable (fderiv ℝ u) (volume.restrict B) := hcd.integrableOn_compact hBc
  let F : RealFourSpace × RealFourSpace → ℝ := fun p => u p.1 - u p.2
  have hF : Integrable F ((volume.restrict B).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict]
    exact ContinuousOn.integrableOn_compact (hBc.prod hBc)
      ((hcu.comp continuousOn_fst (fun p hp => hp.1)).sub (hcu.comp continuousOn_snd (fun p hp => hp.2)))
  have hL : ∫ y in B, ∫ z in B, |u y - u z| =
      ∫ p, ‖F p‖ ∂((volume.restrict B).prod (volume.restrict B)) := by
    rw [integral_prod _ hF.norm]
    simp [F, Real.norm_eq_abs]
  have hLe : ENNReal.ofReal (∫ y in B, ∫ z in B, |u y - u z|) ≤
      ENNReal.ofReal (2 * ρ) * (16 * ENNReal.ofReal (∫ y in B, ‖fderiv ℝ u y‖) * volume B) := by
    rw [hL, ofReal_integral_norm_eq_lintegral_enorm hF, lintegral_prod _ hF.aemeasurable.enorm,
      ofReal_integral_norm_eq_lintegral_enorm hI]
    exact hLe0
  rw [← ENNReal.ofReal_toReal hVt] at hLe
  have hI0 : 0 ≤ ∫ y in B, ‖fderiv ℝ u y‖ := integral_nonneg fun _ => norm_nonneg _
  have hvol_nonneg : 0 ≤ (volume B).toReal := ENNReal.toReal_nonneg
  rw [show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (p := 16 * ∫ y in B, ‖fderiv ℝ u y‖) (by positivity),
    ← ENNReal.ofReal_mul (p := 2 * ρ) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hLe
  exact hLe.trans (le_of_eq (by ring))

end BallOscillationBound

theorem ballL1OscillationBound : BallL1OscillationBound := by
  intro x ρ hρ
  refine ⟨2 * ρ * 16 * (volume (Metric.closedBall x ρ)).toReal + 1, by positivity, ?_⟩
  intro W' u hW hBW hu
  have hI0 : 0 ≤ ∫ y in Metric.closedBall x ρ, ‖fderiv ℝ u y‖ :=
    integral_nonneg fun _ => norm_nonneg _
  exact (BallOscillationBound.integral_integral_abs_sub_le_mul_integral_norm_fderiv hρ hW hBW hu).trans (mul_le_mul_of_nonneg_right (by linarith) hI0)

instance instFactBallMeanDeviationInequality : Fact BallL1OscillationBound := ⟨ballL1OscillationBound⟩

end MonopoleEquations
