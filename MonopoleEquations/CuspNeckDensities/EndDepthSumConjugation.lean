import MonopoleEquations.CuspNeckDensities.LocalSmoothnessTraceSecondDeriv
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DensityPositivity
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

theorem triangularEndDepthSum_horizontalNeg (c : ConstantChoice) (w : ℂ) : c.triangularEndDepthSum .horizontalNeg w = smoothRamp c.initialDepth (-2 * logNorm w) + smoothRamp c.initialDepth (2 * logNorm w) := by
  simp [ConstantChoice.triangularEndDepthSum, Fin.sum_univ_three, cornerInTriangle, ConstantChoice.neighbourDepth, endDepth, isVertical]

theorem smoothRamp_eq_zero_of_le {a s : ℝ} (h : s ≤ a) : smoothRamp a s = 0 := by
  simp [smoothRamp, Real.smoothTransition.zero_of_nonpos (by linarith : s - a ≤ 0)]

theorem smoothRamp_eq_self_of_add_one_le {a s : ℝ} (h : a + 1 ≤ s) : smoothRamp a s = s := by
  simp [smoothRamp, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ s - a)]

theorem logNorm_conj (v : ℂ) : logNorm (conj v) = logNorm v := by
  simp [logNorm, Complex.norm_conj]

theorem triangularEndDepthSum_horizontalNeg_conj_eq_abs (c : ConstantChoice) (hs1 : 0 ≤ c.initialDepth) (v : ℂ) (h : c.initialDepth + 1 ≤ |2 * logNorm v|) :
    c.triangularEndDepthSum .horizontalNeg (conj v) = |2 * logNorm v| := by
  rw [triangularEndDepthSum_horizontalNeg, logNorm_conj]
  rcases le_or_gt 0 (logNorm v) with h0 | h0
  · rw [abs_of_nonneg (by linarith)] at h ⊢
    rw [smoothRamp_eq_zero_of_le (by linarith), smoothRamp_eq_self_of_add_one_le h]; ring
  · rw [abs_of_neg (by linarith)] at h ⊢
    rw [smoothRamp_eq_self_of_add_one_le (by linarith), smoothRamp_eq_zero_of_le (by linarith)]; ring

theorem isSmoothNear_and_traceSecondDeriv_cuspDensity_pos_of_signed (hL : TraceSecondDerivRules) (hP : ProfileFunctionProperties) {c : ConstantChoice} (hA : 0 < c.lengthOffset) (hs1 : 0 ≤ c.initialDepth) {l t : ℝ} {w : ℂ}
    (ha : AnalyticAt ℂ (twistCoordOfLog l) w) (hv : twistCoordOfLog l w ≠ 0) (hd : deriv (twistCoordOfLog l) w ≠ 0) (e : ℝ) (he : e = 2 ∨ e = -2)
    (hdeep : c.initialDepth + 1 < e * logNorm (twistCoordOfLog l w)) (ht : 0 ≤ t) (ht1 : t * (c.lengthOffset + e * logNorm (twistCoordOfLog l w)) < 1) :
    IsSmoothNear (cuspDensity c l t) w ∧ 0 < traceSecondDeriv (cuspDensity c l t) w := by
  have hlog := hL.traceSecondDeriv_log_norm ha hv
  have hkA : AnalyticAt ℂ (fun y => deriv (twistCoordOfLog l) y / twistCoordOfLog l y) w := ha.deriv.div ha hv
  have hk0 : deriv (twistCoordOfLog l) w / twistCoordOfLog l w ≠ 0 := div_ne_zero hd hv
  have hk := hL.traceSecondDeriv_log_norm hkA hk0
  have he2 : e ^ 2 = 4 := by rcases he with rfl | rfl <;> norm_num
  have hu : IsSmoothNear (fun y => e * Real.log ‖twistCoordOfLog l y‖) w := SmoothAt.mul (isSmoothNear_const _ _) hlog.1
  have hcont : ContinuousAt (fun y => e * Real.log ‖twistCoordOfLog l y‖) w := SmoothAt.continuousAt hu
  have hev : ∀ᶠ y in 𝓝 w, c.initialDepth + 1 < e * Real.log ‖twistCoordOfLog l y‖ :=
    hcont.eventually (lt_mem_nhds hdeep)
  have heq : (fun y => selfInteractionTerm c.lengthOffset t (e * Real.log ‖twistCoordOfLog l y‖) + 2 * Real.log ‖deriv (twistCoordOfLog l) y / twistCoordOfLog l y‖) =ᶠ[𝓝 w]
      cuspDensity c l t := by
    filter_upwards [hev] with y hy
    have habs : |2 * logNorm (twistCoordOfLog l y)| = e * Real.log ‖twistCoordOfLog l y‖ := by
      unfold logNorm
      rcases he with rfl | rfl
      · rw [abs_of_pos (by linarith)]
      · rw [abs_of_neg (by linarith)]; ring
    simp only [cuspDensity]
    rw [triangularEndDepthSum_horizontalNeg_conj_eq_abs c hs1 _ (by rw [habs]; linarith), habs]
    rfl
  have hpos : 0 < e * Real.log ‖twistCoordOfLog l w‖ := by unfold logNorm at hdeep; linarith
  have hGG := hP.inv_sq_le_deriv_deriv_ownTerm c.lengthOffset t (e * Real.log ‖twistCoordOfLog l w‖) hA ht (by linarith) ht1
  have hcomp := hL.traceSecondDeriv_comp (u := fun y => e * Real.log ‖twistCoordOfLog l y‖) (F := selfInteractionTerm c.lengthOffset t) hu hGG.1
  have hFe : IsSmoothNear (fun s : ℝ => e * s) (Real.log ‖twistCoordOfLog l w‖) := Eventually.of_forall fun _ => by fun_prop
  have hgr := (hL.traceSecondDeriv_comp (u := fun y => Real.log ‖twistCoordOfLog l y‖) (F := fun s => e * s) hlog.1 hFe).2
  have hde : deriv (fun s : ℝ => e * s) (Real.log ‖twistCoordOfLog l w‖) = e := by simp
  rw [hde] at hgr
  have hlapu : traceSecondDeriv (fun y => e * Real.log ‖twistCoordOfLog l y‖) w = 0 := by
    rw [hL.traceSecondDeriv_const_mul e hlog.1, hlog.2.1, mul_zero]
  have hs1' : IsSmoothNear (fun y => selfInteractionTerm c.lengthOffset t (e * Real.log ‖twistCoordOfLog l y‖)) w :=
    SmoothAt.comp (u := fun y => e * Real.log ‖twistCoordOfLog l y‖) hGG.1 hu
  have hs2 : IsSmoothNear (fun y => 2 * Real.log ‖deriv (twistCoordOfLog l) y / twistCoordOfLog l y‖) w := SmoothAt.mul (isSmoothNear_const _ _) hk.1
  refine ⟨SmoothAt.congr_of_eventuallyEq (SmoothAt.add hs1' hs2) heq, ?_⟩
  rw [← (hL.traceSecondDeriv_congr_of_eventuallyEq heq).1, (hL.traceSecondDeriv_add_sub hs1' hs2).1, hL.traceSecondDeriv_const_mul 2 hk.1, hk.2.1, hcomp.1, hlapu, hgr, he2, hlog.2.2]
  have h1 : 0 < ((c.lengthOffset + e * Real.log ‖twistCoordOfLog l w‖) ^ 2)⁻¹ := by positivity
  have h2 : 0 < ‖deriv (twistCoordOfLog l) w / twistCoordOfLog l w‖ ^ 2 := by positivity
  nlinarith [hGG.2]

theorem isSmoothNear_and_traceSecondDeriv_cuspDensity_pos_of_abs (hL : TraceSecondDerivRules) (hP : ProfileFunctionProperties) {c : ConstantChoice} (hA : 0 < c.lengthOffset) (hs1 : 0 ≤ c.initialDepth) {l t : ℝ} {w : ℂ}
    (ha : AnalyticAt ℂ (twistCoordOfLog l) w) (hv : twistCoordOfLog l w ≠ 0) (hd : deriv (twistCoordOfLog l) w ≠ 0)
    (hdeep : c.initialDepth + 1 < |2 * logNorm (twistCoordOfLog l w)|) (ht : 0 ≤ t) (ht1 : t * (c.lengthOffset + |2 * logNorm (twistCoordOfLog l w)|) < 1) :
    IsSmoothNear (cuspDensity c l t) w ∧ 0 < traceSecondDeriv (cuspDensity c l t) w := by
  rcases le_or_gt 0 (logNorm (twistCoordOfLog l w)) with h0 | h0
  · rw [abs_of_nonneg (by linarith)] at hdeep ht1
    exact isSmoothNear_and_traceSecondDeriv_cuspDensity_pos_of_signed hL hP hA hs1 ha hv hd 2 (Or.inl rfl) hdeep ht ht1
  · rw [abs_of_neg (by linarith)] at hdeep ht1
    exact isSmoothNear_and_traceSecondDeriv_cuspDensity_pos_of_signed hL hP hA hs1 ha hv hd (-2) (Or.inr rfl) (by linarith) ht (by linarith)

end MonopoleEquations.DensityPositivity
