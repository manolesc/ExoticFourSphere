import MonopoleEquations.CuspNeckDensities.CuspDepthLatticeReduction
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDepth
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

theorem puncturePos_pos_and_le_and_norm_eq {l : ℝ} (hPu : LengthIndependentData.PunctureCoordSpec l) (hl : 30 ≤ l) :
    0 < puncturePos l ∧ puncturePos l ≤ 1 / 60 ∧ ‖(puncturePos l : ℂ)‖ = puncturePos l := by
  have hp0 : 0 < puncturePos l := lt_of_lt_of_le (by positivity) hPu.puncturePos_bounds.1
  have := sixty_mul_exp_neg_two_mul_le_one hl
  refine ⟨hp0, by linarith [hPu.puncturePos_bounds.2], ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp0]

theorem eventually_lt_abs_logNorm_twistCoordOfLog_near_puncturePos {l : ℝ} (hPu : LengthIndependentData.PunctureCoordSpec l) (hl : 30 ≤ l) (M : ℝ) :
    ∀ᶠ W : ℂ in 𝓝 (puncturePos l : ℂ), W ≠ puncturePos l → M < |logNorm (twistCoordOfLog l W)| := by
  obtain ⟨hp0, hp1, hpn⟩ := puncturePos_pos_and_le_and_norm_eq hPu hl
  have hn : ‖(puncturePos l : ℂ)‖ < 2 := by rw [hpn]; linarith
  have hne : (puncturePos l : ℂ) ≠ -puncturePos l := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have ha := hPu.analyticAt_twistCoordOfLog _ hn hne
  have h0 : twistCoordOfLog l (puncturePos l) = 0 := (ha.2.2.2.1).2 rfl
  have ht : Tendsto (twistCoordOfLog l) (𝓝 (puncturePos l : ℂ)) (𝓝 0) := h0 ▸ ha.1.continuousAt.tendsto
  have e1 : ∀ᶠ W : ℂ in 𝓝 (puncturePos l : ℂ), ‖twistCoordOfLog l W‖ < Real.exp (-(|M| + 1)) :=
    (ht.eventually (Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos (-(|M| + 1))))).mono
      fun W h => mem_ball_zero_iff.1 h
  have e2 : ∀ᶠ W : ℂ in 𝓝 (puncturePos l : ℂ), ‖W‖ < 2 :=
    (continuous_norm.tendsto _).eventually_lt_const hn
  filter_upwards [e1, e2, eventually_ne_nhds hne] with W h1 h2 h3 h4
  have hv : twistCoordOfLog l W ≠ 0 := fun h => h4 ((hPu.analyticAt_twistCoordOfLog W h2 h3).2.2.2.1.1 h)
  have : logNorm (twistCoordOfLog l W) < -(|M| + 1) := by
    unfold logNorm; rw [← Real.log_exp (-(|M| + 1))]; exact Real.log_lt_log (norm_pos_iff.2 hv) h1
  linarith [le_abs_self M, neg_le_abs (logNorm (twistCoordOfLog l W))]

theorem eventually_lt_abs_logNorm_twistCoordOfLog_near_punctures {l : ℝ} (hPu : LengthIndependentData.PunctureCoordSpec l) (hl : 30 ≤ l) (M : ℝ) {W0 : ℂ}
    (hW0 : W0 = puncturePos l ∨ W0 = -puncturePos l) :
    ∀ᶠ W : ℂ in 𝓝 W0, W ≠ puncturePos l → W ≠ -puncturePos l → M < |logNorm (twistCoordOfLog l W)| := by
  rcases hW0 with rfl | rfl
  · exact (eventually_lt_abs_logNorm_twistCoordOfLog_near_puncturePos hPu hl M).mono fun W h h1 _ => h h1
  · obtain ⟨hp0, hp1, hpn⟩ := puncturePos_pos_and_le_and_norm_eq hPu hl
    have hn : ‖-(puncturePos l : ℂ)‖ < 2 := by rw [norm_neg, hpn]; linarith
    have ht : Tendsto (fun W : ℂ => -W) (𝓝 (-(puncturePos l : ℂ))) (𝓝 (puncturePos l : ℂ)) := by
      simpa using (continuous_neg.tendsto (-(puncturePos l : ℂ)))
    have e2 : ∀ᶠ W : ℂ in 𝓝 (-(puncturePos l : ℂ)), ‖W‖ < 2 :=
      (continuous_norm.tendsto _).eventually_lt_const hn
    filter_upwards [ht.eventually (eventually_lt_abs_logNorm_twistCoordOfLog_near_puncturePos hPu hl M), e2] with W h h2 h3 h4
    have hs := (hPu.twistCoordOfLog_neg_and_conj W h2 h3 h4).1
    have h5 : -W ≠ puncturePos l := fun e => h4 (by rw [← e, neg_neg])
    have := h h5
    rwa [hs, logNorm_inv, abs_neg] at this

end MonopoleEquations.CuspDepth
