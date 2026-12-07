import MonopoleEquations.APrioriEstimates.UnitBallFrameBounds
open scoped Quaternion ContDiff Topology RealInnerProductSpace
open Filter Set Metric
noncomputable section
namespace MonopoleEquations
namespace LocalMeanValueEstimate

theorem frameSumSecondDeriv_eq_divCovariantDeriv_add_inner (hLB : FrameSumSecondDerivRules) (hMP : LocalMaxAndSecondDerivInCoordinates) {e : Frame} {U : Set RealFourSpace} {u : RealFourSpace → ℝ}
    (he : e.IsSmoothOn U) (hu : ContDiffOn ℝ ∞ u U) {x : RealFourSpace} (hx : x ∈ U) :
    frameSumSecondDeriv e u x = divCovariantDeriv e (0 : Connection ℝ) u x + ⟪connectionCoeffTrace e x, covariantDeriv e (0 : Connection ℝ) u x⟫ := by
  have h1 := (hLB e U he).2.2.2 u hu x hx
  have h2 := hMP.traceSecondCovariantDeriv_eq_sum_fderiv (A := ℝ) he x hx
    ((hu.contDiffAt (he.isOpen.mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr le_top))
  rw [h1, h2]
  simp only [map_sub, map_sum, map_smul, smul_eq_mul, connectionCoeffTrace, covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Pi.zero_apply, zero_apply, add_zero]
  have hs : ∑ k, (fderiv ℝ u x) (e.basisVector k x) * ∑ i, e.connectionCoeff i i k x =
      ∑ i, ∑ k, e.connectionCoeff i i k x * (fderiv ℝ u x) (e.basisVector k x) := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]; simp only [mul_comm]
  rw [hs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem neg_const_mul_sq_le_of_absorb_gradient {mP KP M T lam r Bn G L I LE : ℝ} (hmP : 0 < mP) (hKP : 0 ≤ KP) (hM : 0 ≤ M)
    (hT : T ≤ 2 * M ^ 2 + M) (hlam : 1 ≤ lam) (_hr : 0 ≤ r) (_hBn : 0 ≤ Bn)
    (hpin : mP * Bn ^ 2 + (mP * lam ^ 2 - KP * T) * r ^ 2 ≤ L) (hG : G ≤ 2 * r * Bn)
    (hLE : LE = L + I) (hI : |I| ≤ M * G) :
    -((KP * (2 * M ^ 2 + M) + M ^ 2 / mP) * r ^ 2) ≤ LE := by
  have h1 : -(M ^ 2 * r ^ 2) / mP ≤ mP * Bn ^ 2 - 2 * M * r * Bn := by
    rw [div_le_iff₀ hmP]; nlinarith [sq_nonneg (mP * Bn - M * r)]
  have h2 : -I ≤ M * G := (neg_le_abs I).trans hI
  have h3 : M * G ≤ 2 * M * r * Bn := by nlinarith
  have h4 : 0 ≤ mP * lam ^ 2 * r ^ 2 := by positivity
  have h5 : KP * T * r ^ 2 ≤ KP * (2 * M ^ 2 + M) * r ^ 2 := by
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT hKP) (sq_nonneg r)
  have h6 : -((KP * (2 * M ^ 2 + M) + M ^ 2 / mP) * r ^ 2) =
      -(KP * (2 * M ^ 2 + M) * r ^ 2) + -(M ^ 2 * r ^ 2) / mP := by ring
  rw [h6, hLE]
  nlinarith

theorem neg_mul_norm_sq_le_frameSumSecondDeriv_norm_sq (hLB : FrameSumSecondDerivRules) (hMP : LocalMaxAndSecondDerivInCoordinates) (hsc : ScalarIdentities) (hW : SelfDualCurrentIdentities) (hV : bifundamentalDoubletFirstRep.IsQuaternionicUnitary)
    (hSB : SeedAndUnitaryGaugeReduction) {mP KP M : ℝ} (hmP : 0 < mP) (hKP : 0 ≤ KP) (hM : 0 ≤ M)
    {e : Frame} {U : Set RealFourSpace} {f lam : RealFourSpace → ℝ} {a : GaugePotential 2 2} {φ : RealFourSpace → RepresentationSpace} (hug : IsUnitaryGauge e U f a φ)
    {x : RealFourSpace} (hx : x ∈ U) (hl : 1 ≤ lam x)
    (hpin : mP * ‖seedCovariantDeriv e f φ x‖ ^ 2 + (mP * lam x ^ 2 -
      KP * (‖quarterComplexGradient e f x‖ ^ 2 + ‖e.connectionFormJKPart x‖ ^ 2 + ‖quarterTwistSelfDualCurvature e f x‖)) * ‖φ x‖ ^ 2 ≤
      divCovariantDeriv e (0 : Connection ℝ) (fun y => ‖φ y‖ ^ 2) x)
    (hb : ‖quarterComplexGradient e f x‖ ≤ M ∧ ‖e.connectionFormJKPart x‖ ≤ M ∧ ‖quarterTwistSelfDualCurvature e f x‖ ≤ M ∧ ‖connectionCoeffTrace e x‖ ≤ M) :
    -((KP * (2 * M ^ 2 + M) + M ^ 2 / mP) * ‖φ x‖ ^ 2) ≤ frameSumSecondDeriv e (fun y => ‖φ y‖ ^ 2) x := by
  obtain ⟨hth, -, -, hsA, -⟩ := hSB e U f hug.frame_isSmoothOn hug.contDiffOn_f
  have hM0 := (hW.twistedConnection_isMetricOn_and_curvature hV hug.frame_isSmoothOn hsA hth).1
  have dφ : DifferentiableAt ℝ φ x :=
    (hug.contDiffOn_spinor.contDiffAt (hug.frame_isSmoothOn.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hk := hsc.norm_covariantDeriv_normSq_le (e := e) hM0 x hx dφ
  have heq := frameSumSecondDeriv_eq_divCovariantDeriv_add_inner hLB hMP hug.frame_isSmoothOn (ContDiffOn.norm_sq (𝕜 := ℝ) hug.contDiffOn_spinor) hx
  have hI : |⟪connectionCoeffTrace e x, covariantDeriv e (0 : Connection ℝ) (fun y => ‖φ y‖ ^ 2) x⟫| ≤
      M * ‖covariantDeriv e (0 : Connection ℝ) (fun y => ‖φ y‖ ^ 2) x‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hb.2.2.2 (norm_nonneg _))
  have hT : ‖quarterComplexGradient e f x‖ ^ 2 + ‖e.connectionFormJKPart x‖ ^ 2 + ‖quarterTwistSelfDualCurvature e f x‖ ≤ 2 * M ^ 2 + M := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hb.1 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hb.2.1 2
    linarith [hb.2.2.1]
  exact neg_const_mul_sq_le_of_absorb_gradient hmP hKP hM hT hl (norm_nonneg _) (norm_nonneg _) hpin hk heq hI

end LocalMeanValueEstimate
end MonopoleEquations
