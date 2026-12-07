import MonopoleEquations.ControlledCharts.TraceSecondDerivLogRatioBounds
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LogEndCoordinateBounds
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

def smoothStepBoundConst : ℝ := Classical.choose exists_bound_abs_derivs_smoothStep
theorem abs_derivs_smoothStep_le_smoothStepBoundConst : 0 ≤ smoothStepBoundConst ∧ ∀ x, |deriv smoothStep x| ≤ smoothStepBoundConst ∧ |deriv (deriv smoothStep) x| ≤ smoothStepBoundConst :=
  Classical.choose_spec exists_bound_abs_derivs_smoothStep

theorem isSmoothNear_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : E → ℝ} {z : E}
    (hu : IsSmoothNear u z) (hv : IsSmoothNear v z) : IsSmoothNear (fun y => u y - v y) z := by
  filter_upwards [hu, hv] with y h1 h2 using h1.sub h2
theorem isSmoothNear_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : E → ℝ} {z : E}
    (hu : IsSmoothNear u z) (hv : IsSmoothNear v z) : IsSmoothNear (fun y => u y * v y) z := by
  filter_upwards [hu, hv] with y h1 h2 using h1.mul h2

theorem basePotential_zero (c : ConstantChoice) (D : TubeFace) (w : ℂ) : c.basePotential 0 D w =
    pantsLogDensity w + ∑ j, (-(smoothStep (c.neighbourDepth D j w - c.terminalDepth) * pantsEndLogDensity D j w) + logRatioTermAtZero c.lengthOffset (c.neighbourDepth D j w)) := by
  simp [ConstantChoice.basePotential, selfInteractionTerm, farInteractionTerm, logRatioTermAtZero]

theorem basePotential_zero_of_neighbourDepth_eq_zero_of_ne (c : ConstantChoice) (hA : 0 < c.lengthOffset) (hs3 : 0 < c.terminalDepth) (D : TubeFace) (j : Fin 3) (w : ℂ)
    (h : ∀ j', j' ≠ j → c.neighbourDepth D j' w = 0) :
    c.basePotential 0 D w = pantsLogDensity w - smoothStep (c.neighbourDepth D j w - c.terminalDepth) * pantsEndLogDensity D j w + logRatioTermAtZero c.lengthOffset (c.neighbourDepth D j w) := by
  rw [basePotential_zero, Finset.sum_eq_single j]
  · ring
  · intro j' _ hj'
    rw [h j' hj', logRatioTermAtZero_zero hA.ne']
    have e0 : smoothStep (0 - c.terminalDepth) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [e0]; simp
  · simp

theorem eventually_smoothRamp_endDepth_eq_zero_of_lt {s1 : ℝ} (hs1 : 2 ≤ s1)
    (hsm : ∀ a, 1 ≤ a → ∀ D j (w : ℂ), w ≠ 0 → w ≠ 1 → IsSmoothNear (fun w => smoothRamp a (endDepth D j w)) w)
    {D : TubeFace} {j : Fin 3} {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) (h : endDepth D j w < s1) :
    ∀ᶠ w' in 𝓝 w, smoothRamp s1 (endDepth D j w') = 0 := by
  have hc := (hsm (s1 - 1) (by linarith) D j w hw0 hw1).self_of_nhds.continuousAt
  have hlt : smoothRamp (s1 - 1) (endDepth D j w) < s1 := smoothRamp_lt_of_lt (by linarith) h
  filter_upwards [hc.eventually (Iio_mem_nhds hlt)] with w' hw'
  apply smoothRamp_eq_zero_of_le
  by_contra hge
  push_neg at hge
  have e := smoothRamp_eq_self_of_add_one_le (a := s1 - 1) (y := endDepth D j w') (by linarith)
  rw [e] at hw'; exact absurd hw' (not_lt.2 hge.le)

theorem error_terms_estimate_of_bounds {s S1 S2 ρv lr gρ a1 aI r1 rI e C Cs mm : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hS1 : |S1| ≤ Cs) (hS2 : |S2| ≤ Cs) (hCs : 0 ≤ Cs) (hρv : |ρv| ≤ C * e) (hlr : |lr| ≤ C) (hC : 0 ≤ C)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hm0 : 0 ≤ mm) (hm2 : mm ≤ 2) (ga : a1 ^ 2 + aI ^ 2 = S1 ^ 2 * mm ^ 2)
    (gr : r1 ^ 2 + rI ^ 2 = e ^ 2 * gρ) (hg0 : 0 ≤ gρ) (hg : gρ ≤ 2 * C ^ 2) :
    |s * (e ^ 2 * lr) + ρv * (S2 * mm ^ 2) + 2 * (a1 * r1 + aI * rI)| ≤ C * (1 + 10 * Cs) * e := by
  have hmm : mm ^ 2 ≤ 4 := by nlinarith
  have hS1sq : S1 ^ 2 ≤ Cs ^ 2 := by
    have := abs_le.1 hS1; nlinarith
  have cs : (a1 * r1 + aI * rI) ^ 2 ≤ (a1 ^ 2 + aI ^ 2) * (r1 ^ 2 + rI ^ 2) := by
    have : (a1 ^ 2 + aI ^ 2) * (r1 ^ 2 + rI ^ 2) - (a1 * r1 + aI * rI) ^ 2 = (a1 * rI - aI * r1) ^ 2 := by ring
    nlinarith [sq_nonneg (a1 * rI - aI * r1)]
  rw [ga, gr] at cs
  have h1 : S1 ^ 2 * mm ^ 2 ≤ Cs ^ 2 * 4 := mul_le_mul hS1sq hmm (sq_nonneg _) (sq_nonneg _)
  have h2 : e ^ 2 * gρ ≤ e ^ 2 * (2 * C ^ 2) := mul_le_mul_of_nonneg_left hg (sq_nonneg _)
  have h3 : (S1 ^ 2 * mm ^ 2) * (e ^ 2 * gρ) ≤ (Cs ^ 2 * 4) * (e ^ 2 * (2 * C ^ 2)) :=
    mul_le_mul h1 h2 (mul_nonneg (sq_nonneg _) hg0) (by positivity)
  have e8 : (Cs ^ 2 * 4) * (e ^ 2 * (2 * C ^ 2)) = 8 * (Cs * C * e) ^ 2 := by ring
  have e9 : (3 * Cs * C * e) ^ 2 = 9 * (Cs * C * e) ^ 2 := by ring
  have hX2 : (a1 * r1 + aI * rI) ^ 2 ≤ (3 * Cs * C * e) ^ 2 := by
    have := sq_nonneg (Cs * C * e); linarith
  have hX := abs_le_of_sq_le_sq' hX2 (by positivity)
  have hT1 : |s * (e ^ 2 * lr)| ≤ C * e := by
    rw [abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg (sq_nonneg e)]
    have : e ^ 2 ≤ e := by nlinarith
    calc s * (e ^ 2 * |lr|) ≤ 1 * (e * C) :=
          mul_le_mul hs1 (mul_le_mul this hlr (abs_nonneg _) he0) (by positivity) (by norm_num)
      _ = C * e := by ring
  have hT2 : |ρv * (S2 * mm ^ 2)| ≤ C * e * (Cs * 4) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg mm)]
    exact mul_le_mul hρv (mul_le_mul hS2 hmm (sq_nonneg _) hCs) (by positivity) (by positivity)
  have hT3 : |2 * (a1 * r1 + aI * rI)| ≤ 2 * (3 * Cs * C * e) := by
    rw [abs_mul, abs_two]; linarith [abs_le.2 hX]
  calc _ ≤ |s * (e ^ 2 * lr)| + |ρv * (S2 * mm ^ 2)| + |2 * (a1 * r1 + aI * rI)| := abs_add_three _ _ _
    _ ≤ C * e + C * e * (Cs * 4) + 2 * (3 * Cs * C * e) := by linarith
    _ = C * (1 + 10 * Cs) * e := by ring

theorem isSmoothNear_and_bound_smoothStep_mul_comp_exp {ρ : ℂ → ℝ} {C mm s3 : ℝ} {l : ℂ} (hmm : 0 ≤ mm) (hmm2 : mm ≤ 2) (hl : l.re ≤ 0)
    (hC : 0 ≤ C) (hρ : IsSmoothNear ρ (Complex.exp l)) (hρ0 : |ρ (Complex.exp l)| ≤ C * ‖Complex.exp l‖)
    (hρ1 : ‖fderiv ℝ ρ (Complex.exp l)‖ ≤ C) (hρ2 : |traceSecondDeriv ρ (Complex.exp l)| ≤ C) :
    IsSmoothNear (fun l' : ℂ => smoothStep (-mm * l'.re + -s3) * ρ (Complex.exp l')) l ∧
    |traceSecondDeriv (fun l' : ℂ => smoothStep (-mm * l'.re + -s3) * ρ (Complex.exp l')) l| ≤ C * (1 + 10 * smoothStepBoundConst) * Real.exp l.re := by
  have haff := isSmoothNear_and_derivs_affine_re (-mm) (-s3) l
  have hst : IsSmoothNear smoothStep (-mm * l.re + -s3) := isSmoothNear_of_contDiff contDiff_smoothStep _
  have hσ : IsSmoothNear (fun l' : ℂ => smoothStep (-mm * l'.re + -s3)) l :=
    isSmoothNear_comp (g := smoothStep) (f := fun l' : ℂ => -mm * l'.re + -s3) hst haff.1
  have hR : IsSmoothNear (fun l' : ℂ => ρ (Complex.exp l')) l :=
    isSmoothNear_comp (g := ρ) (f := Complex.exp) hρ (isSmoothNear_of_analyticAt analyticAt_cexp)
  have hcomp := traceSecondDerivRules_holds.traceSecondDeriv_comp haff.1 hst
  have hhol := traceSecondDerivRules_holds.traceSecondDeriv_comp_analyticAt (analyticAt_cexp (z := l)) hρ
  rw [Complex.deriv_exp] at hhol
  have hmul := traceSecondDerivRules_holds.traceSecondDeriv_mul hσ hR
  refine ⟨isSmoothNear_mul hσ hR, ?_⟩
  rw [hmul, hhol.1, hcomp.1, haff.2.1, haff.2.2]
  obtain ⟨hCs0, hCs⟩ := abs_derivs_smoothStep_le_smoothStepBoundConst
  have he' : ‖Complex.exp l‖ = Real.exp l.re := Complex.norm_exp l
  have he1 : ‖Complex.exp l‖ ≤ 1 := by rw [he']; exact Real.exp_le_one_iff.2 hl
  have hgrρ := traceSecondDerivRules_holds.abs_traceSecondDeriv_le ρ (Complex.exp l)
  have hf2 : ‖fderiv ℝ ρ (Complex.exp l)‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hρ1 2
  have ga : fderiv ℝ (fun l' : ℂ => smoothStep (-mm * l'.re + -s3)) l 1 ^ 2 +
      fderiv ℝ (fun l' : ℂ => smoothStep (-mm * l'.re + -s3)) l Complex.I ^ 2 =
      deriv smoothStep (-mm * l.re + -s3) ^ 2 * mm ^ 2 := by
    have := hcomp.2; rw [haff.2.2] at this; rw [← neg_sq mm, ← this]; rfl
  have gr : fderiv ℝ (fun l' : ℂ => ρ (Complex.exp l')) l 1 ^ 2 +
      fderiv ℝ (fun l' : ℂ => ρ (Complex.exp l')) l Complex.I ^ 2 =
      ‖Complex.exp l‖ ^ 2 * gradNormSq ρ (Complex.exp l) := hhol.2
  have key := error_terms_estimate_of_bounds (s := smoothStep (-mm * l.re + -s3)) (S1 := deriv smoothStep (-mm * l.re + -s3))
    (S2 := deriv (deriv smoothStep) (-mm * l.re + -s3)) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _) (hCs _).1 (hCs _).2 hCs0 hρ0 hρ2 hC (norm_nonneg _) he1 hmm hmm2
    ga gr hgrρ.2.1 (by linarith [hgrρ.2.2])
  rw [← he']
  convert key using 2
  ring

end MonopoleEquations.LogEndCoordinateBounds
