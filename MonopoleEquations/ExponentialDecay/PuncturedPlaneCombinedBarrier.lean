import MonopoleEquations.ExponentialDecay.PuncturedPlaneBarrierDerivatives
open scoped ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
namespace PuncturedPlaneBarrier
open PlanarFieldEquations

def combinedBarrier (c d l : ℝ) (z : ℂ) : ℝ := c * expBarrier l z + d * logBarrier z

theorem hasFDerivAt_combinedBarrier (c d l : ℝ) {z : ℂ} (hz : z ≠ 0) : HasFDerivAt (combinedBarrier c d l)
    ((c * (l * expBarrier l z) + d * logBarrierDerivRe z) • Complex.reCLM + (d * logBarrierDerivIm z) • Complex.imCLM) z := by
  have h : HasFDerivAt (combinedBarrier c d l) _ z := ((hasFDerivAt_expBarrier l z).const_mul c).add ((hasFDerivAt_logBarrier hz).const_mul d)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  ring

theorem derivAlongReal_combinedBarrier (c d l : ℝ) {z : ℂ} (hz : z ≠ 0) :
    derivAlongReal (combinedBarrier c d l) z = c * (l * expBarrier l z) + d * logBarrierDerivRe z := by
  simp only [derivAlongReal, (hasFDerivAt_combinedBarrier c d l hz).fderiv, add_apply, smul_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, smul_eq_mul]
  simp

theorem derivAlongImag_combinedBarrier (c d l : ℝ) {z : ℂ} (hz : z ≠ 0) : derivAlongImag (combinedBarrier c d l) z = d * logBarrierDerivIm z := by
  simp only [derivAlongImag, (hasFDerivAt_combinedBarrier c d l hz).fderiv, add_apply, smul_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, smul_eq_mul]
  simp

theorem eventually_ne_zero {z : ℂ} (hz : z ≠ 0) : ∀ᶠ x in 𝓝 z, x ≠ 0 := isOpen_ne.mem_nhds hz

theorem hasFDerivAt_derivAlongReal_combinedBarrier (c d l : ℝ) {z : ℂ} (hz : z ≠ 0) : HasFDerivAt (derivAlongReal (combinedBarrier c d l))
    (c • l • (l * expBarrier l z) • Complex.reCLM + d • ((2 / normSq z - 4 * z.re ^ 2 / normSq z ^ 2) • Complex.reCLM +
      (-(4 * z.re * z.im) / normSq z ^ 2) • Complex.imCLM)) z := by
  have h := (((hasFDerivAt_expBarrier l z).const_mul l).const_mul c).add ((hasFDerivAt_logBarrierDerivRe hz).const_mul d)
  refine HasFDerivAt.congr_of_eventuallyEq h ?_
  filter_upwards [eventually_ne_zero hz] with x hx
  exact derivAlongReal_combinedBarrier c d l hx

theorem hasFDerivAt_derivAlongImag_combinedBarrier (c d l : ℝ) {z : ℂ} (hz : z ≠ 0) : HasFDerivAt (derivAlongImag (combinedBarrier c d l))
    (d • ((-(4 * z.re * z.im) / normSq z ^ 2) • Complex.reCLM +
      (2 / normSq z - 4 * z.im ^ 2 / normSq z ^ 2) • Complex.imCLM)) z := by
  have h := (hasFDerivAt_logBarrierDerivIm hz).const_mul d
  refine HasFDerivAt.congr_of_eventuallyEq h ?_
  filter_upwards [eventually_ne_zero hz] with x hx
  exact derivAlongImag_combinedBarrier c d l hx

theorem derivAlongReal_derivAlongReal_combinedBarrier (c d l : ℝ) {z : ℂ} (hz : z ≠ 0) : derivAlongReal (derivAlongReal (combinedBarrier c d l)) z =
    c * (l * (l * expBarrier l z)) + d * (2 / normSq z - 4 * z.re ^ 2 / normSq z ^ 2) := by
  rw [derivAlongReal, (hasFDerivAt_derivAlongReal_combinedBarrier c d l hz).fderiv]
  simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  simp

theorem derivAlongImag_derivAlongImag_combinedBarrier (c d l : ℝ) {z : ℂ} (hz : z ≠ 0) : derivAlongImag (derivAlongImag (combinedBarrier c d l)) z =
    d * (2 / normSq z - 4 * z.im ^ 2 / normSq z ^ 2) := by
  rw [derivAlongImag, (hasFDerivAt_derivAlongImag_combinedBarrier c d l hz).fderiv]
  simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  simp

theorem fderiv_fderiv_apply_add (G H : ℂ → ℝ) (z v : ℂ) (hG : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ G x)
    (hH : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ H x)
    (hG2 : DifferentiableAt ℝ (fun x => fderiv ℝ G x v) z)
    (hH2 : DifferentiableAt ℝ (fun x => fderiv ℝ H x v) z) :
    DifferentiableAt ℝ (fun x => fderiv ℝ (fun y => G y + H y) x v) z ∧
    fderiv ℝ (fun x => fderiv ℝ (fun y => G y + H y) x v) z v =
      fderiv ℝ (fun x => fderiv ℝ G x v) z v + fderiv ℝ (fun x => fderiv ℝ H x v) z v := by
  have h := hG2.hasFDerivAt.add hH2.hasFDerivAt
  have h' : HasFDerivAt (fun x => fderiv ℝ (fun y => G y + H y) x v)
      (fderiv ℝ (fun x => fderiv ℝ G x v) z + fderiv ℝ (fun x => fderiv ℝ H x v) z) z := by
    refine HasFDerivAt.congr_of_eventuallyEq h ?_
    filter_upwards [hG, hH] with x h1 h2
    have : fderiv ℝ (fun y => G y + H y) x = fderiv ℝ G x + fderiv ℝ H x :=
      (h1.hasFDerivAt.add h2.hasFDerivAt).fderiv
    show fderiv ℝ (fun y => G y + H y) x v = _
    rw [this]; rfl
  exact ⟨h'.differentiableAt, by rw [h'.fderiv]; rfl⟩

theorem divWeightedGrad_eq (N f : ℂ → ℝ) (z : ℂ) (hN : DifferentiableAt ℝ N z)
    (h1 : DifferentiableAt ℝ (derivAlongReal f) z) (h2 : DifferentiableAt ℝ (derivAlongImag f) z) :
    divWeightedGrad N f z = N z * (derivAlongReal (derivAlongReal f) z + derivAlongImag (derivAlongImag f) z) + derivAlongReal N z * derivAlongReal f z + derivAlongImag N z * derivAlongImag f z := by
  have e1 : derivAlongReal (fun x => N x * derivAlongReal f x) z = N z * derivAlongReal (derivAlongReal f) z + derivAlongReal f z * derivAlongReal N z := by
    have : fderiv ℝ (fun x => N x * derivAlongReal f x) z = N z • fderiv ℝ (derivAlongReal f) z + derivAlongReal f z • fderiv ℝ N z :=
      (hN.hasFDerivAt.mul h1.hasFDerivAt).fderiv
    show fderiv ℝ (fun x => N x * derivAlongReal f x) z 1 = _
    rw [this]; rfl
  have e2 : derivAlongImag (fun x => N x * derivAlongImag f x) z = N z * derivAlongImag (derivAlongImag f) z + derivAlongImag f z * derivAlongImag N z := by
    have : fderiv ℝ (fun x => N x * derivAlongImag f x) z = N z • fderiv ℝ (derivAlongImag f) z + derivAlongImag f z • fderiv ℝ N z :=
      (hN.hasFDerivAt.mul h2.hasFDerivAt).fderiv
    show fderiv ℝ (fun x => N x * derivAlongImag f x) z Complex.I = _
    rw [this]; rfl
  rw [divWeightedGrad, e1, e2]; ring

theorem divWeightedGrad_add_le_zero_of_isLocalMax (N f : ℂ → ℝ) (c d l : ℝ) (z : ℂ) (hz : z ≠ 0) (hN : DifferentiableAt ℝ N z)
    (hf : ContDiffAt ℝ 2 f z) (hm : IsLocalMax (fun x => f x + combinedBarrier c d l x) z) (hNp : 0 < N z) :
    divWeightedGrad N f z + c * (l * expBarrier l z) * (N z * l + derivAlongReal N z) + d * (derivAlongReal N z * logBarrierDerivRe z + derivAlongImag N z * logBarrierDerivIm z) ≤ 0 := by
  have hfe : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ f x := by
    filter_upwards [hf.eventually (by simp)] with x hx
    exact hx.differentiableAt (by norm_num)
  have hfd : ∀ v, DifferentiableAt ℝ (fun x => fderiv ℝ f x v) z := fun v =>
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hhe : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ (combinedBarrier c d l) x := by
    filter_upwards [eventually_ne_zero hz] with x hx
    exact (hasFDerivAt_combinedBarrier c d l hx).differentiableAt
  have hd1 : DifferentiableAt ℝ (fun x => fderiv ℝ (combinedBarrier c d l) x 1) z :=
    (hasFDerivAt_derivAlongReal_combinedBarrier c d l hz).differentiableAt
  have hd2 : DifferentiableAt ℝ (fun x => fderiv ℝ (combinedBarrier c d l) x Complex.I) z :=
    (hasFDerivAt_derivAlongImag_combinedBarrier c d l hz).differentiableAt
  obtain ⟨a1, a2⟩ := fderiv_fderiv_apply_add f (combinedBarrier c d l) z 1 hfe hhe (hfd 1) hd1
  obtain ⟨b1, b2⟩ := fderiv_fderiv_apply_add f (combinedBarrier c d l) z Complex.I hfe hhe (hfd _) hd2
  have hFe : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ (fun y => f y + combinedBarrier c d l y) x := by
    filter_upwards [hfe, hhe] with x h1 h2
    exact h1.add h2
  have s1 := fderiv_fderiv_apply_nonpos_of_isLocalMax _ z 1 hFe a1 hm
  have s2 := fderiv_fderiv_apply_nonpos_of_isLocalMax _ z Complex.I hFe b1 hm
  rw [a2] at s1
  rw [b2] at s2
  have g0 := hm.fderiv_eq_zero
  have hzf := hfe.self_of_nhds
  have hzh := hhe.self_of_nhds
  have g1 : fderiv ℝ (fun y => f y + combinedBarrier c d l y) z = fderiv ℝ f z + fderiv ℝ (combinedBarrier c d l) z :=
    (hzf.hasFDerivAt.add hzh.hasFDerivAt).fderiv
  have t1 : derivAlongReal f z + derivAlongReal (combinedBarrier c d l) z = 0 := by
    have := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) (g1.symm.trans g0)
    simpa [derivAlongReal] using this
  have t2 : derivAlongImag f z + derivAlongImag (combinedBarrier c d l) z = 0 := by
    have := congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) (g1.symm.trans g0)
    simpa [derivAlongImag] using this
  have s1' : derivAlongReal (derivAlongReal f) z + derivAlongReal (derivAlongReal (combinedBarrier c d l)) z ≤ 0 := s1
  have s2' : derivAlongImag (derivAlongImag f) z + derivAlongImag (derivAlongImag (combinedBarrier c d l)) z ≤ 0 := s2
  rw [derivAlongReal_derivAlongReal_combinedBarrier c d l hz] at s1'
  rw [derivAlongImag_derivAlongImag_combinedBarrier c d l hz] at s2'
  rw [derivAlongReal_combinedBarrier c d l hz] at t1
  rw [derivAlongImag_combinedBarrier c d l hz] at t2
  rw [divWeightedGrad_eq N f z hN (hfd 1) (hfd _)]
  have hq := (normSq_pos hz).ne'
  have hsum : (2 / normSq z - 4 * z.re ^ 2 / normSq z ^ 2) + (2 / normSq z - 4 * z.im ^ 2 / normSq z ^ 2) = 0 := by
    have : z.re ^ 2 + z.im ^ 2 = normSq z := rfl
    field_simp
    nlinarith [this]
  have hs : derivAlongReal (derivAlongReal f) z + derivAlongImag (derivAlongImag f) z + c * (l * (l * expBarrier l z)) ≤ 0 := by
    have : d * (2 / normSq z - 4 * z.re ^ 2 / normSq z ^ 2) + d * (2 / normSq z - 4 * z.im ^ 2 / normSq z ^ 2) = 0 := by
      rw [← mul_add, hsum, mul_zero]
    linarith
  have hfin : N z * (derivAlongReal (derivAlongReal f) z + derivAlongImag (derivAlongImag f) z) + derivAlongReal N z * derivAlongReal f z + derivAlongImag N z * derivAlongImag f z +
      c * (l * expBarrier l z) * (N z * l + derivAlongReal N z) + d * (derivAlongReal N z * logBarrierDerivRe z + derivAlongImag N z * logBarrierDerivIm z) =
      N z * (derivAlongReal (derivAlongReal f) z + derivAlongImag (derivAlongImag f) z + c * (l * (l * expBarrier l z))) +
      derivAlongReal N z * (derivAlongReal f z + (c * (l * expBarrier l z) + d * logBarrierDerivRe z)) + derivAlongImag N z * (derivAlongImag f z + d * logBarrierDerivIm z) := by ring
  rw [hfin, t1, t2]
  have := mul_nonpos_of_nonneg_of_nonpos hNp.le hs
  linarith
end PuncturedPlaneBarrier
end MonopoleEquations
