import MonopoleEquations.LinearizationLimits.OrthogonalProjectionEllipticHypotheses
import MonopoleEquations.ConnectionsAndCurvature.ProductRuleIdentities
open scoped ContDiff Topology RealInnerProductSpace NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BallIntegralPowFourBound

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem eq_sum_smul_single (w : RealFourSpace) : w = ∑ i, w i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; simp [Pi.single_apply]

theorem fderiv_apply_eq_inner_coframe (e : Frame) (f : RealFourSpace → ℝ) (x : RealFourSpace) (hx : (e x).IsInvertible) (v : RealFourSpace) :
    fderiv ℝ f x v = ⟪e.coframe x v, (covariantDeriv e (0 : Connection ℝ) f x : RealFourSpace)⟫ := by
  have hv : v = e x (e.coframe x v) := (hx.self_apply_inverse v).symm
  conv_lhs => rw [hv, eq_sum_smul_single (e.coframe x v)]
  simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv, Frame.basisVector, map_sum, PiLp.inner_apply, mul_comm]

theorem norm_fderiv_le_of_norm_coframe_le (e : Frame) (f : RealFourSpace → ℝ) (x : RealFourSpace) (hx : (e x).IsInvertible)
    {K : ℝ} (hK : ‖e.coframe x‖ ≤ K) : ‖fderiv ℝ f x‖ ≤ K * ‖covariantDeriv e (0 : Connection ℝ) f x‖ := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [fderiv_apply_eq_inner_coframe e f x hx v, Real.norm_eq_abs]
  calc |⟪e.coframe x v, (covariantDeriv e (0 : Connection ℝ) f x : RealFourSpace)⟫| ≤ ‖e.coframe x v‖ * ‖covariantDeriv e (0 : Connection ℝ) f x‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ (K * ‖v‖) * ‖covariantDeriv e (0 : Connection ℝ) f x‖ := by
        gcongr; exact (e.coframe x).le_of_opNorm_le hK v
    _ = K * ‖covariantDeriv e (0 : Connection ℝ) f x‖ * ‖v‖ := by ring

theorem norm_fderiv_normSq_le (hSC : ScalarIdentities) {e : Frame} {U : Set RealFourSpace} {Γ : Connection W}
    {u : RealFourSpace → W} {x : RealFourSpace} (hΓ : Γ.IsMetricOn U) (hx : x ∈ U) (hu : DifferentiableAt ℝ u x)
    (hinv : (e x).IsInvertible) {K : ℝ} (hK : ‖e.coframe x‖ ≤ K) :
    ‖fderiv ℝ (fun y => ‖u y‖ ^ 2) x‖ ≤ K * (2 * ‖u x‖ * ‖covariantDeriv e Γ u x‖) :=
  (norm_fderiv_le_of_norm_coframe_le e _ x hinv hK).trans
    (mul_le_mul_of_nonneg_left (hSC.norm_covariantDeriv_normSq_le hΓ x hx hu) ((norm_nonneg _).trans hK))

theorem exists_hasFDerivAt_sqrt_normSq_add_sq (hSC : ScalarIdentities) {e : Frame} {U : Set RealFourSpace} {Γ : Connection W}
    {u : RealFourSpace → W} {x : RealFourSpace} (hΓ : Γ.IsMetricOn U) (hx : x ∈ U) (hu : DifferentiableAt ℝ u x)
    (hinv : (e x).IsInvertible) {K : ℝ} (hK : ‖e.coframe x‖ ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : RealFourSpace →L[ℝ] ℝ, HasFDerivAt (fun y => √(‖u y‖ ^ 2 + δ ^ 2)) D x ∧ ‖D‖ ≤ K * ‖covariantDeriv e Γ u x‖ := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  have h1 : HasFDerivAt (fun y => ‖u y‖ ^ 2 + δ ^ 2) (fderiv ℝ (fun y => ‖u y‖ ^ 2) x) x :=
    (hu.norm_sq ℝ).hasFDerivAt.add_const _
  have hpos : 0 < ‖u x‖ ^ 2 + δ ^ 2 := by positivity
  refine ⟨_, h1.sqrt hpos.ne', ?_⟩
  set s := √(‖u x‖ ^ 2 + δ ^ 2)
  have hs : 0 < s := Real.sqrt_pos.2 hpos
  have hus : ‖u x‖ ≤ s := by
    have := Real.abs_le_sqrt (x := ‖u x‖) (y := ‖u x‖ ^ 2 + δ ^ 2) (by nlinarith)
    rwa [abs_of_nonneg (norm_nonneg _)] at this
  have hD := norm_fderiv_normSq_le hSC hΓ hx hu hinv hK
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc 1 / (2 * s) * ‖fderiv ℝ (fun y => ‖u y‖ ^ 2) x‖
      ≤ 1 / (2 * s) * (K * (2 * ‖u x‖ * ‖covariantDeriv e Γ u x‖)) := by gcongr
    _ = K * ‖covariantDeriv e Γ u x‖ * (‖u x‖ / s) := by field_simp
    _ ≤ K * ‖covariantDeriv e Γ u x‖ * 1 := by
        gcongr; exact div_le_one_of_le₀ hus hs.le
    _ = _ := mul_one _

theorem exists_integral_pow_four_le_fderiv : ∃ CS : ℝ, 0 ≤ CS ∧ ∀ F : RealFourSpace → ℝ, ContDiff ℝ 1 F → HasCompactSupport F →
    ∫ y, F y ^ 4 ≤ CS * (∫ y, ‖fderiv ℝ F y‖ ^ 2) ^ 2 := by
  set c : ℝ := ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure RealFourSpace) 2 : ℝ≥0) : ℝ)
  refine ⟨c ^ 4, by positivity, fun F hF hc => ?_⟩
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq (μ := (volume : Measure RealFourSpace)) hF hc (p := 2) (p' := 4)
    (by norm_num) (by simp) (by simp; norm_num)
  have hF4 : MemLp F ((4 : ℝ≥0) : ℝ≥0∞) volume := hF.continuous.memLp_of_hasCompactSupport hc
  have hD2 : MemLp (fderiv ℝ F) ((2 : ℝ≥0) : ℝ≥0∞) volume :=
    (hF.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ)
  rw [hF4.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp),
    hD2.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)] at h
  norm_num at h ⊢
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have hF' : ∀ a, |F a| ^ 4 = F a ^ 4 := fun a => Even.pow_abs (by decide) _
  simp only [hF'] at h
  have ha : 0 ≤ ∫ a, F a ^ 4 := integral_nonneg fun _ => by positivity
  have hb : 0 ≤ ∫ a, ‖fderiv ℝ F a‖ ^ 2 := integral_nonneg fun _ => by positivity
  have h4 := pow_le_pow_left₀ (by positivity) h 4
  rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num, Real.rpow_inv_natCast_pow ha (by norm_num),
    mul_pow] at h4
  have e2 : ∀ X : ℝ, 0 ≤ X → (X ^ (1 / 2 : ℝ)) ^ 4 = X ^ 2 := fun X hX => by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.rpow_inv_natCast_pow hX (by norm_num)]
  rw [e2 _ hb] at h4
  calc _ ≤ _ := h4
    _ = _ := by ring

theorem integrableOn_ball_of_continuousOn {f : RealFourSpace → ℝ} {z : RealFourSpace} {R r : ℝ} (hf : ContinuousOn f (ball z (3 * R))) (hr : r < 3 * R) :
    IntegrableOn f (ball z r) :=
  ((hf.mono (closedBall_subset_ball hr)).integrableOn_compact (isCompact_closedBall z r)).mono_set
    ball_subset_closedBall

theorem continuousOn_covariantDeriv {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {u : RealFourSpace → W} (he : e.IsSmoothOn U)
    (hΓ : Γ.IsMetricOn U) (hu : ContDiffOn ℝ ∞ u U) : ContinuousOn (covariantDeriv e Γ u) U := by
  have hd : ContinuousOn (fderiv ℝ u) U := hu.continuousOn_fderiv_of_isOpen he.isOpen (by simp)
  have hec : ContinuousOn e U := he.contDiffOn.continuousOn
  have hΓc : ContinuousOn Γ U := hΓ.contDiffOn.continuousOn
  have huc : ContinuousOn u U := hu.continuousOn
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  exact (hd.clm_apply (hec.clm_apply continuousOn_const)).add
    (((continuous_apply i).comp_continuousOn hΓc).clm_apply huc)

end BallIntegralPowFourBound
end MonopoleEquations
