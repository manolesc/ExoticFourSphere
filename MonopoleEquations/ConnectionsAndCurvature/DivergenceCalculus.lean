import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.ConnectionsAndCurvature.ProductRuleIdentities
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace CovariantDerivativeCalculus
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
  {x : RealFourSpace} {Γ : Connection W}

theorem cotangentTensor_sum_apply {ι : Type} (s : Finset ι) (f : ι → CotangentTensor W) (k : Fin 4) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := map_sum (piLpProj W k) f s

theorem contDiffOn_zero_connection : ContDiffOn ℝ ∞ (0 : Connection ℝ) U := contDiffOn_const

theorem covariantDerivAlong_zero (f : RealFourSpace → ℝ) (i : Fin 4) : covariantDerivAlong e (0 : Connection ℝ) i f x = e.directionalDeriv i f x := by
  simp [covariantDerivAlong]

theorem differentiableAt_toLp {ι : Type} [Fintype ι] {f : RealFourSpace → ι → W}
    (hf : ∀ j, DifferentiableAt ℝ (fun y => f y j) x) :
    DifferentiableAt ℝ (fun y => (WithLp.toLp 2 (f y) : PiLp 2 (fun _ : ι => W))) x :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => W)).symm.differentiableAt.comp x
    (differentiableAt_pi.2 hf)

theorem divergence_apply {w : RealFourSpace → CotangentTensor W} (hw : DifferentiableAt ℝ w x) :
    divergence e Γ w x = ∑ i, (covariantDerivAlong e Γ i (fun y => w y i) x - ∑ k, e.connectionCoeff i i k x • w x k) := by
  simp only [divergence, covariantDeriv_apply, covariantDerivAlong_cotangentTensor_apply hw]

theorem divergence_add {w w' : RealFourSpace → CotangentTensor W} (hw : DifferentiableAt ℝ w x)
    (hw' : DifferentiableAt ℝ w' x) :
    divergence e Γ (fun y => w y + w' y) x = divergence e Γ w x + divergence e Γ w' x := by
  simp only [divergence, covariantDeriv_apply, covariantDerivAlong_add hw hw', PiLp.add_apply, Finset.sum_add_distrib]

theorem divergence_inner {u : RealFourSpace → W} {w : RealFourSpace → CotangentTensor W} (hΓ : Γ.IsMetricOn U) (hx : x ∈ U)
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) :
    divergence e (0 : Connection ℝ) (fun y => WithLp.toLp 2 fun i => ⟪u y, w y i⟫) x =
      ⟪covariantDeriv e Γ u x, w x⟫ + ⟪u x, divergence e Γ w x⟫ := by
  have hwi : ∀ i, DifferentiableAt ℝ (fun y => w y i) x := fun i =>
    (piLpProj W i).differentiableAt.comp x hw
  have hf : DifferentiableAt ℝ (fun y => (WithLp.toLp 2 fun i => ⟪u y, w y i⟫ : CotangentTensor ℝ)) x :=
    differentiableAt_toLp fun i => hu.inner ℝ (hwi i)
  rw [divergence_apply hf, divergence_apply hw]
  simp only [covariantDerivAlong_zero, directionalDeriv_inner_of_isMetricOn hΓ hx hu (hwi _), PiLp.inner_apply,
    covariantDeriv_apply, inner_sum, inner_sub_right, real_inner_smul_right, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem divergence_smul {φ : RealFourSpace → ℝ} {w : RealFourSpace → CotangentTensor W} (hφ : DifferentiableAt ℝ φ x)
    (hw : DifferentiableAt ℝ w x) :
    divergence e Γ (fun y => φ y • w y) x = ∑ i, e.directionalDeriv i φ x • w x i + φ x • divergence e Γ w x := by
  simp only [divergence, covariantDeriv_apply, covariantDerivAlong_smul hφ hw, PiLp.add_apply, PiLp.smul_apply, Finset.smul_sum,
    Finset.sum_add_distrib]

theorem divCovariantDeriv_inner {u v : RealFourSpace → W} (he : e.IsSmoothOn U) (hΓ : Γ.IsMetricOn U)
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) (hx : x ∈ U) :
    divCovariantDeriv e (0 : Connection ℝ) (fun y => ⟪u y, v y⟫) x =
      ⟪divCovariantDeriv e Γ u x, v x⟫ + ⟪u x, divCovariantDeriv e Γ v x⟫ + 2 * ⟪covariantDeriv e Γ u x, covariantDeriv e Γ v x⟫ := by
  have hev : covariantDeriv e (0 : Connection ℝ) (fun y => ⟪u y, v y⟫) =ᶠ[𝓝 x]
      fun y => (WithLp.toLp 2 fun i => ⟪u y, covariantDeriv e Γ v y i⟫ : CotangentTensor ℝ) +
        WithLp.toLp 2 fun i => ⟪v y, covariantDeriv e Γ u y i⟫ := by
    filter_upwards [he.isOpen.mem_nhds hx] with y hy
    refine PiLp.ext fun i => ?_
    simp only [covariantDeriv_apply, covariantDerivAlong_zero, directionalDeriv_inner_of_isMetricOn hΓ hy (he.differentiableAt hu hy) (he.differentiableAt hv hy),
      PiLp.add_apply]
    rw [real_inner_comm (v y)]; ring
  have hcu := he.differentiableAt (contDiffOn_covariantDeriv he hΓ.contDiffOn hu) hx
  have hcv := he.differentiableAt (contDiffOn_covariantDeriv he hΓ.contDiffOn hv) hx
  have hux := he.differentiableAt hu hx
  have hvx := he.differentiableAt hv hx
  have h1 : DifferentiableAt ℝ (fun y => (WithLp.toLp 2 fun i => ⟪u y, covariantDeriv e Γ v y i⟫ : CotangentTensor ℝ)) x :=
    differentiableAt_toLp fun i => hux.inner ℝ ((piLpProj W i).differentiableAt.comp x hcv)
  have h2 : DifferentiableAt ℝ (fun y => (WithLp.toLp 2 fun i => ⟪v y, covariantDeriv e Γ u y i⟫ : CotangentTensor ℝ)) x :=
    differentiableAt_toLp fun i => hvx.inner ℝ ((piLpProj W i).differentiableAt.comp x hcu)
  have i1 := divergence_inner (e := e) (w := covariantDeriv e Γ v) hΓ hx hux hcv
  have i2 := divergence_inner (e := e) (w := covariantDeriv e Γ u) hΓ hx hvx hcu
  rw [divCovariantDeriv, (divergence_congr hev).eq_of_nhds, divergence_add h1 h2, i1, i2]
  simp only [divCovariantDeriv]
  rw [real_inner_comm (covariantDeriv e Γ v x), real_inner_comm (v x)]; ring

theorem divCovariantDeriv_norm_sq {u : RealFourSpace → W} (he : e.IsSmoothOn U) (hΓ : Γ.IsMetricOn U)
    (hu : ContDiffOn ℝ ∞ u U) (hx : x ∈ U) :
    divCovariantDeriv e (0 : Connection ℝ) (fun y => ‖u y‖ ^ 2) x = 2 * ⟪divCovariantDeriv e Γ u x, u x⟫ + 2 * ‖covariantDeriv e Γ u x‖ ^ 2 := by
  have hf : (fun y => ‖u y‖ ^ 2) = fun y => ⟪u y, u y⟫ :=
    funext fun y => (real_inner_self_eq_norm_sq _).symm
  rw [hf, divCovariantDeriv_inner he hΓ hu hu hx, real_inner_self_eq_norm_sq (covariantDeriv e Γ u x),
    real_inner_comm (u x)]
  ring

theorem norm_covariantDeriv_normSq_le {u : RealFourSpace → W} (hΓ : Γ.IsMetricOn U) (hx : x ∈ U) (hu : DifferentiableAt ℝ u x) :
    ‖covariantDeriv e (0 : Connection ℝ) (fun y => ‖u y‖ ^ 2) x‖ ≤ 2 * ‖u x‖ * ‖covariantDeriv e Γ u x‖ := by
  have hf : (fun y => ‖u y‖ ^ 2) = fun y => ⟪u y, u y⟫ :=
    funext fun y => (real_inner_self_eq_norm_sq _).symm
  have hc : ∀ i, covariantDeriv e (0 : Connection ℝ) (fun y => ‖u y‖ ^ 2) x i = 2 * ⟪u x, covariantDerivAlong e Γ i u x⟫ := by
    intro i
    rw [hf, covariantDeriv_apply, covariantDerivAlong_zero, directionalDeriv_inner_of_isMetricOn hΓ hx hu hu, real_inner_comm (u x)]; ring
  have hnn : 0 ≤ 2 * ‖u x‖ * ‖covariantDeriv e Γ u x‖ := by positivity
  have h2 : ‖covariantDeriv e (0 : Connection ℝ) (fun y => ‖u y‖ ^ 2) x‖ ^ 2 ≤ (2 * ‖u x‖ * ‖covariantDeriv e Γ u x‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, sq_norm_covariantDeriv_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hc i, Real.norm_eq_abs, sq_abs]
    have h3 := abs_real_inner_le_norm (u x) (covariantDerivAlong e Γ i u x)
    have h4 : ⟪u x, covariantDerivAlong e Γ i u x⟫ ^ 2 ≤ (‖u x‖ * ‖covariantDerivAlong e Γ i u x‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    nlinarith [h4]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hnn two_ne_zero).1 h2

theorem divCovariantDeriv_comp {f : RealFourSpace → ℝ} {F : ℝ → ℝ} (he : e.IsSmoothOn U) (hf : ContDiffOn ℝ ∞ f U)
    (hx : x ∈ U) (hF : ContDiffAt ℝ 2 F (f x)) :
    divCovariantDeriv e (0 : Connection ℝ) (fun y => F (f y)) x = deriv F (f x) * divCovariantDeriv e (0 : Connection ℝ) f x +
      deriv (deriv F) (f x) * ‖covariantDeriv e (0 : Connection ℝ) f x‖ ^ 2 := by
  have hfx := he.differentiableAt hf hx
  have hFev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F (f y) := by
    have h1 := hF.eventually (by simp)
    exact hfx.continuousAt.eventually (h1.mono fun t ht => ht.differentiableAt (by norm_num))
  have hev : covariantDeriv e (0 : Connection ℝ) (fun y => F (f y)) =ᶠ[𝓝 x]
      fun y => deriv F (f y) • covariantDeriv e (0 : Connection ℝ) f y := by
    filter_upwards [hFev, he.isOpen.mem_nhds hx] with y hy hyU
    refine PiLp.ext fun i => ?_
    simp only [covariantDeriv_apply, covariantDerivAlong_zero, PiLp.smul_apply, smul_eq_mul]
    rw [Frame.directionalDeriv_comp hy (he.differentiableAt hf hyU), hy.hasDerivAt.hasFDerivAt.fderiv]
    simp [mul_comm]
  have hD : ContDiffAt ℝ 1 (deriv F) (f x) := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ F) (f x) := hF.fderiv_right (by norm_num)
    have h2 : deriv F = fun t => fderiv ℝ F t 1 := funext fun t => rfl
    rw [h2]; exact h1.clm_apply contDiffAt_const
  have hDd : DifferentiableAt ℝ (deriv F) (f x) := hD.differentiableAt one_ne_zero
  have hφ : DifferentiableAt ℝ (fun y => deriv F (f y)) x := hDd.comp x hfx
  have hcf : DifferentiableAt ℝ (covariantDeriv e (0 : Connection ℝ) f) x :=
    he.differentiableAt (contDiffOn_covariantDeriv he contDiffOn_zero_connection hf) hx
  have hd : ∀ i, e.directionalDeriv i (fun y => deriv F (f y)) x = deriv (deriv F) (f x) * e.directionalDeriv i f x := by
    intro i
    rw [Frame.directionalDeriv_comp hDd hfx, hDd.hasDerivAt.hasFDerivAt.fderiv]
    simp [mul_comm]
  rw [divCovariantDeriv, (divergence_congr hev).eq_of_nhds, divergence_smul hφ hcf]
  simp only [hd, covariantDeriv_apply, covariantDerivAlong_zero, sq_norm_covariantDeriv_eq_sum, smul_eq_mul, Real.norm_eq_abs, sq_abs,
    Finset.mul_sum]
  rw [add_comm]
  simp only [divCovariantDeriv]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end CovariantDerivativeCalculus
end MonopoleEquations
