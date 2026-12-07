import MonopoleEquations.RadialAndCylinderGauges.InterpolatedWarpedMetricSmoothness
open scoped ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace InterpolatedWarpedMetric
open PlanarFieldEquations

theorem top_add_one_le_top : ((∞ : WithTop ℕ∞)) + 1 ≤ ∞ := by simp
theorem top_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 := by simp
theorem natCast_le_top (j : ℕ) : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem derivAlongReal_congr_of_eventuallyEq {f g : ℂ → A} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : derivAlongReal f z = derivAlongReal g z := by
  simp only [derivAlongReal, h.fderiv_eq]

theorem derivAlongImag_congr_of_eventuallyEq {f g : ℂ → A} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : derivAlongImag f z = derivAlongImag g z := by
  simp only [derivAlongImag, h.fderiv_eq]

theorem derivAlongReal_eventuallyEq {f g : ℂ → A} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : derivAlongReal f =ᶠ[𝓝 z] derivAlongReal g := by
  filter_upwards [h.eventuallyEq_nhds] with w hw using derivAlongReal_congr_of_eventuallyEq hw

theorem derivAlongImag_eventuallyEq {f g : ℂ → A} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : derivAlongImag f =ᶠ[𝓝 z] derivAlongImag g := by
  filter_upwards [h.eventuallyEq_nhds] with w hw using derivAlongImag_congr_of_eventuallyEq hw

theorem iteratedFDerivNorm_congr_of_eventuallyEq {f g : ℂ → A} {z : ℂ} (h : f =ᶠ[𝓝 z] g) (j : ℕ) : iteratedFDerivNorm j f z = iteratedFDerivNorm j g z := by
  simp only [iteratedFDerivNorm, (h.iteratedFDeriv (𝕜 := ℝ) j).self_of_nhds]

theorem iteratedFDerivNorm_const_zero (j : ℕ) (z : ℂ) : iteratedFDerivNorm j (fun _ : ℂ => (0 : A)) z = 0 := by
  simp [iteratedFDerivNorm]

theorem contDiff_derivAlongReal_slice {F : ℝ × ℂ → A} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun p : ℝ × ℂ => derivAlongReal (fun w => F (p.1, w)) p.2) := by
  have h1 : ContDiff ℝ ∞ (Function.uncurry fun (p : ℝ × ℂ) (w : ℂ) => F (p.1, w)) :=
    hF.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact (h1.fderiv contDiff_snd top_add_one_le_top).clm_apply contDiff_const

theorem contDiff_derivAlongImag_slice {F : ℝ × ℂ → A} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun p : ℝ × ℂ => derivAlongImag (fun w => F (p.1, w)) p.2) := by
  have h1 : ContDiff ℝ ∞ (Function.uncurry fun (p : ℝ × ℂ) (w : ℂ) => F (p.1, w)) :=
    hF.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact (h1.fderiv contDiff_snd top_add_one_le_top).clm_apply contDiff_const

theorem contDiff_slice {F : ℝ × ℂ → A} (hF : ContDiff ℝ ∞ F) (τ : ℝ) : ContDiff ℝ ∞ (fun w => F (τ, w)) :=
  hF.comp (contDiff_const.prodMk contDiff_id)
end

theorem exists_bound_iteratedFDerivNorm_slice_of_isCompact (j : ℕ) : ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (F : ℝ × ℂ → A),
    ContDiff ℝ ∞ F → ∀ K : Set (ℝ × ℂ), IsCompact K → ∃ C, ∀ p ∈ K, iteratedFDerivNorm j (fun w => F (p.1, w)) p.2 ≤ C := by
  induction j with
  | zero =>
    intro A _ _ F hF K hK
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuous.continuousOn
    exact ⟨C, fun p hp => by simpa [iteratedFDerivNorm, norm_iteratedFDeriv_zero] using hC p hp⟩
  | succ j ih =>
    intro A _ _ F hF K hK
    have h1 : ContDiff ℝ ∞ (Function.uncurry fun (p : ℝ × ℂ) (w : ℂ) => F (p.1, w)) :=
      hF.comp (contDiff_fst.fst.prodMk contDiff_snd)
    have hG : ContDiff ℝ ∞ (fun p : ℝ × ℂ => fderiv ℝ (fun w => F (p.1, w)) p.2) :=
      h1.fderiv contDiff_snd top_add_one_le_top
    obtain ⟨C, hC⟩ := ih _ hG K hK
    refine ⟨C, fun p hp => ?_⟩
    have h := hC p hp
    simp only [iteratedFDerivNorm] at h ⊢
    rw [← norm_iteratedFDeriv_fderiv]
    exact h

theorem derivAlongReal_comp_re_apply {g : ℝ → ℝ} (hg : Differentiable ℝ g) (w : ℂ) :
    derivAlongReal (fun z : ℂ => g z.re) w = deriv g w.re := by
  have h := HasDerivAt.comp_hasFDerivAt w
    (show HasDerivAt g (deriv g w.re) (Complex.reCLM w) by simpa using (hg w.re).hasDerivAt)
    Complex.reCLM.hasFDerivAt
  have e : (fun z : ℂ => g z.re) = g ∘ Complex.reCLM := by funext z; simp
  rw [derivAlongReal, e, h.fderiv]
  simp

theorem derivAlongImag_comp_re_apply {g : ℝ → ℝ} (hg : Differentiable ℝ g) (w : ℂ) : derivAlongImag (fun z : ℂ => g z.re) w = 0 := by
  have h := HasDerivAt.comp_hasFDerivAt w
    (show HasDerivAt g (deriv g w.re) (Complex.reCLM w) by simpa using (hg w.re).hasDerivAt)
    Complex.reCLM.hasFDerivAt
  have e : (fun z : ℂ => g z.re) = g ∘ Complex.reCLM := by funext z; simp
  rw [derivAlongImag, e, h.fderiv]
  simp

theorem derivAlongReal_comp_im_apply {g : ℝ → ℝ} (hg : Differentiable ℝ g) (w : ℂ) : derivAlongReal (fun z : ℂ => g z.im) w = 0 := by
  have h := HasDerivAt.comp_hasFDerivAt w
    (show HasDerivAt g (deriv g w.im) (Complex.imCLM w) by simpa using (hg w.im).hasDerivAt)
    Complex.imCLM.hasFDerivAt
  have e : (fun z : ℂ => g z.im) = g ∘ Complex.imCLM := by funext z; simp
  rw [derivAlongReal, e, h.fderiv]
  simp

theorem derivAlongImag_comp_im_apply {g : ℝ → ℝ} (hg : Differentiable ℝ g) (w : ℂ) :
    derivAlongImag (fun z : ℂ => g z.im) w = deriv g w.im := by
  have h := HasDerivAt.comp_hasFDerivAt w
    (show HasDerivAt g (deriv g w.im) (Complex.imCLM w) by simpa using (hg w.im).hasDerivAt)
    Complex.imCLM.hasFDerivAt
  have e : (fun z : ℂ => g z.im) = g ∘ Complex.imCLM := by funext z; simp
  rw [derivAlongImag, e, h.fderiv]
  simp

theorem derivAlongReal_const (c : ℝ) : derivAlongReal (fun _ : ℂ => c) = fun _ => 0 := by funext w; simp [derivAlongReal]
theorem derivAlongImag_const (c : ℝ) : derivAlongImag (fun _ : ℂ => c) = fun _ => 0 := by funext w; simp [derivAlongImag]

theorem tanh_eq_sinh_div_cosh : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh

theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have e : 1 - Real.tanh x ^ 2 =
      (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  rw [e, tanh_eq_sinh_div_cosh]
  exact h

theorem contDiff_tanh : ContDiff ℝ ∞ Real.tanh := by
  rw [tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x => (Real.cosh_pos x).ne'

theorem exists_polynomial_iteratedDeriv_tanh (n : ℕ) : ∃ p : Polynomial ℝ, iteratedDeriv n Real.tanh = fun x => p.eval (Real.tanh x) := by
  induction n with
  | zero => exact ⟨Polynomial.X, by funext x; simp⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p.derivative * (1 - Polynomial.X ^ 2), ?_⟩
    rw [iteratedDeriv_succ, hp]
    funext x
    have h := (p.hasDerivAt (Real.tanh x)).comp x (hasDerivAt_tanh x)
    rw [show (fun x => p.eval (Real.tanh x)) = (fun y => p.eval y) ∘ Real.tanh from rfl, h.deriv]
    simp

theorem exists_bound_iteratedDeriv_tanh (n : ℕ) : ∃ C, ∀ x, ‖iteratedDeriv n Real.tanh x‖ ≤ C := by
  obtain ⟨p, hp⟩ := exists_polynomial_iteratedDeriv_tanh n
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (p.continuous (R := ℝ)).continuousOn
  refine ⟨C, fun x => ?_⟩
  rw [hp]
  exact hC _ ⟨(Real.neg_one_lt_tanh x).le, (Real.tanh_lt_one x).le⟩

theorem exists_bound_iteratedFDerivNorm_tanh_re (j : ℕ) : ∃ C, ∀ z : ℂ, iteratedFDerivNorm j (fun w : ℂ => Real.tanh w.re) z ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_iteratedDeriv_tanh j
  refine ⟨C, fun z => ?_⟩
  have e : (fun w : ℂ => Real.tanh w.re) = Real.tanh ∘ Complex.reCLM := by funext w; simp
  simp only [iteratedFDerivNorm]
  rw [e, Complex.reCLM.iteratedFDeriv_comp_right contDiff_tanh z (natCast_le_top j)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Complex.reCLM_norm, Finset.prod_const_one, mul_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hC _

theorem exists_bound_iteratedFDerivNorm_tanh_im (j : ℕ) : ∃ C, ∀ z : ℂ, iteratedFDerivNorm j (fun w : ℂ => Real.tanh w.im) z ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_iteratedDeriv_tanh j
  refine ⟨C, fun z => ?_⟩
  have e : (fun w : ℂ => Real.tanh w.im) = Real.tanh ∘ Complex.imCLM := by funext w; simp
  simp only [iteratedFDerivNorm]
  rw [e, Complex.imCLM.iteratedFDeriv_comp_right contDiff_tanh z (natCast_le_top j)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Complex.imCLM_norm, Finset.prod_const_one, mul_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hC _

theorem differentiable_log_cosh : Differentiable ℝ (fun x : ℝ => Real.log (Real.cosh x)) :=
  Real.differentiable_cosh.log fun x => (Real.cosh_pos x).ne'

theorem deriv_log_cosh (x : ℝ) : deriv (fun x : ℝ => Real.log (Real.cosh x)) x = Real.tanh x := by
  rw [((Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne').deriv, Real.tanh_eq_sinh_div_cosh]

theorem logFirstFiberWarp_eventuallyEq_log_cosh_re (τ : ℝ) {z : ℂ} (hz : 1 < ‖z‖) : logFirstFiberWarp (warpedMetric τ) =ᶠ[𝓝 z] fun w => Real.log (Real.cosh w.re) := by
  filter_upwards [eventually_lt_norm hz] with w hw
  simp only [logFirstFiberWarp, firstFiberWarp_eq_cosh_of_one_le_norm τ hw.le]

theorem logSecondFiberWarp_eventuallyEq_log_cosh_im (τ : ℝ) {z : ℂ} (hz : 1 < ‖z‖) : logSecondFiberWarp (warpedMetric τ) =ᶠ[𝓝 z] fun w => Real.log (Real.cosh w.im) := by
  filter_upwards [eventually_lt_norm hz] with w hw
  simp only [logSecondFiberWarp, secondFiberWarp_eq_cosh_of_one_le_norm τ hw.le]

theorem derivAlongReal_logFirstFiberWarp_eventuallyEq_tanh_re (τ : ℝ) {z : ℂ} (hz : 1 < ‖z‖) : derivAlongReal (logFirstFiberWarp (warpedMetric τ)) =ᶠ[𝓝 z] fun w => Real.tanh w.re := by
  filter_upwards [derivAlongReal_eventuallyEq (logFirstFiberWarp_eventuallyEq_log_cosh_re τ hz)] with w hw
  rw [hw, derivAlongReal_comp_re_apply (g := fun x => Real.log (Real.cosh x)) differentiable_log_cosh, deriv_log_cosh]

theorem derivAlongImag_logFirstFiberWarp_eventuallyEq_zero (τ : ℝ) {z : ℂ} (hz : 1 < ‖z‖) : derivAlongImag (logFirstFiberWarp (warpedMetric τ)) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
  filter_upwards [derivAlongImag_eventuallyEq (logFirstFiberWarp_eventuallyEq_log_cosh_re τ hz)] with w hw
  rw [hw, derivAlongImag_comp_re_apply (g := fun x => Real.log (Real.cosh x)) differentiable_log_cosh]

theorem derivAlongReal_logSecondFiberWarp_eventuallyEq_zero (τ : ℝ) {z : ℂ} (hz : 1 < ‖z‖) : derivAlongReal (logSecondFiberWarp (warpedMetric τ)) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
  filter_upwards [derivAlongReal_eventuallyEq (logSecondFiberWarp_eventuallyEq_log_cosh_im τ hz)] with w hw
  rw [hw, derivAlongReal_comp_im_apply (g := fun x => Real.log (Real.cosh x)) differentiable_log_cosh]

theorem derivAlongImag_logSecondFiberWarp_eventuallyEq_tanh_im (τ : ℝ) {z : ℂ} (hz : 1 < ‖z‖) : derivAlongImag (logSecondFiberWarp (warpedMetric τ)) =ᶠ[𝓝 z] fun w => Real.tanh w.im := by
  filter_upwards [derivAlongImag_eventuallyEq (logSecondFiberWarp_eventuallyEq_log_cosh_im τ hz)] with w hw
  rw [hw, derivAlongImag_comp_im_apply (g := fun x => Real.log (Real.cosh x)) differentiable_log_cosh, deriv_log_cosh]

theorem logConformalFactor_eventuallyEq_zero_of_one_lt_norm (τ : ℝ) {z : ℂ} (hz : 1 < ‖z‖) : (warpedMetric τ).logConformalFactor =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
  filter_upwards [eventually_lt_norm hz] with w hw using logConformalFactor_eq_zero_of_one_le_norm τ hw.le

theorem derivAlongReal_logFirstFiberWarp_eq_interpolated {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    derivAlongReal (logFirstFiberWarp (warpedMetric τ)) = fun w => (fun p : ℝ × ℂ => derivAlongReal (fun w => logInterpolatedCoshRe (p.1, w)) p.2) (τ, w) := by
  rw [logFirstFiberWarp_eq hτ]
theorem derivAlongImag_logFirstFiberWarp_eq_interpolated {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    derivAlongImag (logFirstFiberWarp (warpedMetric τ)) = fun w => (fun p : ℝ × ℂ => derivAlongImag (fun w => logInterpolatedCoshRe (p.1, w)) p.2) (τ, w) := by
  rw [logFirstFiberWarp_eq hτ]
theorem derivAlongReal_logSecondFiberWarp_eq_interpolated {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    derivAlongReal (logSecondFiberWarp (warpedMetric τ)) = fun w => (fun p : ℝ × ℂ => derivAlongReal (fun w => logInterpolatedCoshIm (p.1, w)) p.2) (τ, w) := by
  rw [logSecondFiberWarp_eq hτ]
theorem derivAlongImag_logSecondFiberWarp_eq_interpolated {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    derivAlongImag (logSecondFiberWarp (warpedMetric τ)) = fun w => (fun p : ℝ × ℂ => derivAlongImag (fun w => logInterpolatedCoshIm (p.1, w)) p.2) (τ, w) := by
  rw [logSecondFiberWarp_eq hτ]

theorem isCompact_Icc_prod_closedBall : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) 2) :=
  isCompact_Icc.prod (isCompact_closedBall _ _)

theorem exists_uniform_bound_iteratedFDerivNorm (j : ℕ) : ∃ C, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ,
    iteratedFDerivNorm j (derivAlongReal (logFirstFiberWarp (warpedMetric τ))) z ≤ C ∧ iteratedFDerivNorm j (derivAlongImag (logFirstFiberWarp (warpedMetric τ))) z ≤ C ∧
    iteratedFDerivNorm j (derivAlongReal (logSecondFiberWarp (warpedMetric τ))) z ≤ C ∧ iteratedFDerivNorm j (derivAlongImag (logSecondFiberWarp (warpedMetric τ))) z ≤ C ∧
    (1 / 8 ≤ ‖z‖ → iteratedFDerivNorm j (warpedMetric τ).logConformalFactor z ≤ C) := by
  obtain ⟨c1, h1⟩ := exists_bound_iteratedFDerivNorm_slice_of_isCompact j _ (contDiff_derivAlongReal_slice contDiff_logInterpolatedCoshRe) _ isCompact_Icc_prod_closedBall
  obtain ⟨c2, h2⟩ := exists_bound_iteratedFDerivNorm_slice_of_isCompact j _ (contDiff_derivAlongImag_slice contDiff_logInterpolatedCoshRe) _ isCompact_Icc_prod_closedBall
  obtain ⟨c3, h3⟩ := exists_bound_iteratedFDerivNorm_slice_of_isCompact j _ (contDiff_derivAlongReal_slice contDiff_logInterpolatedCoshIm) _ isCompact_Icc_prod_closedBall
  obtain ⟨c4, h4⟩ := exists_bound_iteratedFDerivNorm_slice_of_isCompact j _ (contDiff_derivAlongImag_slice contDiff_logInterpolatedCoshIm) _ isCompact_Icc_prod_closedBall
  obtain ⟨c5, h5⟩ := exists_bound_iteratedFDerivNorm_slice_of_isCompact j _ contDiff_coneExponentLogWeight _ isCompact_Icc_prod_closedBall
  obtain ⟨t1, g1⟩ := exists_bound_iteratedFDerivNorm_tanh_re j
  obtain ⟨t2, g2⟩ := exists_bound_iteratedFDerivNorm_tanh_im j
  have a1 := le_abs_self c1; have a2 := le_abs_self c2; have a3 := le_abs_self c3
  have a4 := le_abs_self c4; have a5 := le_abs_self c5; have a6 := le_abs_self t1
  have a7 := le_abs_self t2
  have b1 := abs_nonneg c1; have b2 := abs_nonneg c2; have b3 := abs_nonneg c3
  have b4 := abs_nonneg c4; have b5 := abs_nonneg c5; have b6 := abs_nonneg t1
  have b7 := abs_nonneg t2
  refine ⟨|c1| + |c2| + |c3| + |c4| + |c5| + |t1| + |t2|, fun τ hτ z => ?_⟩
  by_cases hz : ‖z‖ ≤ 2
  · have hp : ((τ, z) : ℝ × ℂ) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) 2 :=
      ⟨hτ, by simpa using hz⟩
    have e1 := h1 _ hp; have e2 := h2 _ hp; have e3 := h3 _ hp; have e4 := h4 _ hp; have e5 := h5 _ hp
    rw [derivAlongReal_logFirstFiberWarp_eq_interpolated hτ, derivAlongImag_logFirstFiberWarp_eq_interpolated hτ, derivAlongReal_logSecondFiberWarp_eq_interpolated hτ, derivAlongImag_logSecondFiberWarp_eq_interpolated hτ]
    refine ⟨by linarith, by linarith, by linarith, by linarith, fun h8 => ?_⟩
    rw [iteratedFDerivNorm_congr_of_eventuallyEq (logConformalFactor_eventuallyEq τ (by linarith)) j]
    linarith
  · push Not at hz
    have hz1 : 1 < ‖z‖ := by linarith
    rw [iteratedFDerivNorm_congr_of_eventuallyEq (derivAlongReal_logFirstFiberWarp_eventuallyEq_tanh_re τ hz1), iteratedFDerivNorm_congr_of_eventuallyEq (derivAlongImag_logFirstFiberWarp_eventuallyEq_zero τ hz1), iteratedFDerivNorm_congr_of_eventuallyEq (derivAlongReal_logSecondFiberWarp_eventuallyEq_zero τ hz1),
      iteratedFDerivNorm_congr_of_eventuallyEq (derivAlongImag_logSecondFiberWarp_eventuallyEq_tanh_im τ hz1), iteratedFDerivNorm_congr_of_eventuallyEq (logConformalFactor_eventuallyEq_zero_of_one_lt_norm τ hz1), iteratedFDerivNorm_const_zero]
    have := g1 z; have := g2 z
    refine ⟨by linarith, by linarith, by linarith, by linarith, fun _ => by linarith⟩

theorem fderiv_zero_of_even {f : ℂ → ℝ} (hf : DifferentiableAt ℝ f 0) (he : ∀ z, f (-z) = f z) :
    fderiv ℝ f 0 = 0 := by
  have hfe : (fun z => f (-z)) = f := funext he
  have h2 : HasFDerivAt (fun z => f (-z)) ((fderiv ℝ f 0).comp (-ContinuousLinearMap.id ℝ ℂ)) 0 :=
    HasFDerivAt.comp (0 : ℂ) (show HasFDerivAt f (fderiv ℝ f 0) (-(0 : ℂ)) by simpa using hf.hasFDerivAt)
      ((hasFDerivAt_id (0 : ℂ)).neg)
  rw [hfe] at h2
  have hu := h2.unique hf.hasFDerivAt
  ext v
  have := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) hu
  show fderiv ℝ f 0 v = 0
  simp at this
  linarith

theorem differentiable_logFirstFiberWarp {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : Differentiable ℝ (logFirstFiberWarp (warpedMetric τ)) := by
  rw [logFirstFiberWarp_eq hτ]; exact (contDiff_slice contDiff_logInterpolatedCoshRe τ).differentiable top_ne_zero
theorem differentiable_logSecondFiberWarp {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : Differentiable ℝ (logSecondFiberWarp (warpedMetric τ)) := by
  rw [logSecondFiberWarp_eq hτ]; exact (contDiff_slice contDiff_logInterpolatedCoshIm τ).differentiable top_ne_zero

theorem logFirstFiberWarp_neg (τ : ℝ) (z : ℂ) : logFirstFiberWarp (warpedMetric τ) (-z) = logFirstFiberWarp (warpedMetric τ) z := by simp only [logFirstFiberWarp, warpedMetric_firstFiberWarp_neg]
theorem logSecondFiberWarp_neg (τ : ℝ) (z : ℂ) : logSecondFiberWarp (warpedMetric τ) (-z) = logSecondFiberWarp (warpedMetric τ) z := by simp only [logSecondFiberWarp, warpedMetric_secondFiberWarp_neg]

theorem derivAlongReal_logFirstFiberWarp_zero {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : derivAlongReal (logFirstFiberWarp (warpedMetric τ)) 0 = 0 := by
  simp [derivAlongReal, fderiv_zero_of_even (differentiable_logFirstFiberWarp hτ 0) (logFirstFiberWarp_neg τ)]
theorem derivAlongImag_logFirstFiberWarp_zero {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : derivAlongImag (logFirstFiberWarp (warpedMetric τ)) 0 = 0 := by
  simp [derivAlongImag, fderiv_zero_of_even (differentiable_logFirstFiberWarp hτ 0) (logFirstFiberWarp_neg τ)]
theorem derivAlongReal_logSecondFiberWarp_zero {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : derivAlongReal (logSecondFiberWarp (warpedMetric τ)) 0 = 0 := by
  simp [derivAlongReal, fderiv_zero_of_even (differentiable_logSecondFiberWarp hτ 0) (logSecondFiberWarp_neg τ)]
theorem derivAlongImag_logSecondFiberWarp_zero {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : derivAlongImag (logSecondFiberWarp (warpedMetric τ)) 0 = 0 := by
  simp [derivAlongImag, fderiv_zero_of_even (differentiable_logSecondFiberWarp hτ 0) (logSecondFiberWarp_neg τ)]

theorem differentiable_derivAlongReal_logFirstFiberWarp {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : Differentiable ℝ (derivAlongReal (logFirstFiberWarp (warpedMetric τ))) := by
  rw [derivAlongReal_logFirstFiberWarp_eq_interpolated hτ]; exact (contDiff_slice (contDiff_derivAlongReal_slice contDiff_logInterpolatedCoshRe) τ).differentiable top_ne_zero
theorem differentiable_derivAlongImag_logFirstFiberWarp {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : Differentiable ℝ (derivAlongImag (logFirstFiberWarp (warpedMetric τ))) := by
  rw [derivAlongImag_logFirstFiberWarp_eq_interpolated hτ]; exact (contDiff_slice (contDiff_derivAlongImag_slice contDiff_logInterpolatedCoshRe) τ).differentiable top_ne_zero
theorem differentiable_derivAlongReal_logSecondFiberWarp {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : Differentiable ℝ (derivAlongReal (logSecondFiberWarp (warpedMetric τ))) := by
  rw [derivAlongReal_logSecondFiberWarp_eq_interpolated hτ]; exact (contDiff_slice (contDiff_derivAlongReal_slice contDiff_logInterpolatedCoshIm) τ).differentiable top_ne_zero
theorem differentiable_derivAlongImag_logSecondFiberWarp {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : Differentiable ℝ (derivAlongImag (logSecondFiberWarp (warpedMetric τ))) := by
  rw [derivAlongImag_logSecondFiberWarp_eq_interpolated hτ]; exact (contDiff_slice (contDiff_derivAlongImag_slice contDiff_logInterpolatedCoshIm) τ).differentiable top_ne_zero

theorem abs_le_mul_norm_of_iteratedFDerivNorm_le {f : ℂ → ℝ} (hf : Differentiable ℝ f) (h0 : f 0 = 0) {C : ℝ} (hC : ∀ z, iteratedFDerivNorm 1 f z ≤ C)
    (z : ℂ) : |f z| ≤ C * ‖z‖ := by
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hf x)
    (fun x _ => by simpa [iteratedFDerivNorm, norm_iteratedFDeriv_one] using hC x) (Set.mem_univ 0) (Set.mem_univ z)
  simpa [h0] using h

theorem exists_uniform_bound_iteratedFDerivNorm_and_le_mul_norm (j : ℕ) : ∃ C, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ,
    iteratedFDerivNorm j (derivAlongReal (logFirstFiberWarp (warpedMetric τ))) z ≤ C ∧ iteratedFDerivNorm j (derivAlongImag (logFirstFiberWarp (warpedMetric τ))) z ≤ C ∧
    iteratedFDerivNorm j (derivAlongReal (logSecondFiberWarp (warpedMetric τ))) z ≤ C ∧ iteratedFDerivNorm j (derivAlongImag (logSecondFiberWarp (warpedMetric τ))) z ≤ C ∧
    (1 / 8 ≤ ‖z‖ → iteratedFDerivNorm j (warpedMetric τ).logConformalFactor z ≤ C) ∧
    (‖z‖ ≤ 1 → |derivAlongReal (logFirstFiberWarp (warpedMetric τ)) z| + |derivAlongImag (logFirstFiberWarp (warpedMetric τ)) z| + |derivAlongReal (logSecondFiberWarp (warpedMetric τ)) z| + |derivAlongImag (logSecondFiberWarp (warpedMetric τ)) z| ≤
      C * ‖z‖) := by
  obtain ⟨C, hC⟩ := exists_uniform_bound_iteratedFDerivNorm j
  obtain ⟨C1, hC1⟩ := exists_uniform_bound_iteratedFDerivNorm 1
  refine ⟨|C| + 4 * |C1|, fun τ hτ z => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hC τ hτ z
  have l1 := abs_le_mul_norm_of_iteratedFDerivNorm_le (differentiable_derivAlongReal_logFirstFiberWarp hτ) (derivAlongReal_logFirstFiberWarp_zero hτ) (fun w => (hC1 τ hτ w).1) z
  have l2 := abs_le_mul_norm_of_iteratedFDerivNorm_le (differentiable_derivAlongImag_logFirstFiberWarp hτ) (derivAlongImag_logFirstFiberWarp_zero hτ) (fun w => (hC1 τ hτ w).2.1) z
  have l3 := abs_le_mul_norm_of_iteratedFDerivNorm_le (differentiable_derivAlongReal_logSecondFiberWarp hτ) (derivAlongReal_logSecondFiberWarp_zero hτ) (fun w => (hC1 τ hτ w).2.2.1) z
  have l4 := abs_le_mul_norm_of_iteratedFDerivNorm_le (differentiable_derivAlongImag_logSecondFiberWarp hτ) (derivAlongImag_logSecondFiberWarp_zero hτ) (fun w => (hC1 τ hτ w).2.2.2.1) z
  have hn := norm_nonneg z
  have a1 := le_abs_self C
  have a2 := abs_nonneg C1
  have m1 := mul_le_mul_of_nonneg_right (le_abs_self C1) hn
  have m2 := mul_nonneg (abs_nonneg C) hn
  refine ⟨by linarith, by linarith, by linarith, by linarith, fun h => by linarith [h5 h], fun _ => ?_⟩
  linarith

end InterpolatedWarpedMetric
end MonopoleEquations
