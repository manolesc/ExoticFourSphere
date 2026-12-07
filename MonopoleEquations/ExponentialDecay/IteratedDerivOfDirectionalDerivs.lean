import MonopoleEquations.ExponentialDecay.IteratedDerivNormOfProducts
open scoped ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
namespace UniformIteratedDerivBounds
open PlanarFieldEquations

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiffOn_fderiv_apply {f : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (v : ℂ) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z v) U :=
  (hf.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem contDiffOn_derivAlongReal {f : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (derivAlongReal f) U := contDiffOn_fderiv_apply hU hf 1

theorem contDiffOn_derivAlongImag {f : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (derivAlongImag f) U := contDiffOn_fderiv_apply hU hf Complex.I

theorem iteratedFDerivNorm_fderiv_apply_le {f : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x : ℂ} (hx : x ∈ U)
    (v : ℂ) (n : ℕ) : iteratedFDerivNorm n (fun z => fderiv ℝ f z v) x ≤ ‖v‖ * iteratedFDerivNorm (n + 1) f x := by
  have hfx := hf.contDiffAt (hU.mem_nhds hx)
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hfx.fderiv_right (m := ∞) (by simp)
  rw [iteratedFDerivNorm, iteratedFDerivNorm, ← norm_iteratedFDeriv_fderiv]
  exact norm_iteratedFDeriv_clm_apply_const h2 (natCast_le_top n)

theorem iteratedFDerivNorm_derivAlongImag_le {f : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x : ℂ} (hx : x ∈ U)
    (n : ℕ) : iteratedFDerivNorm n (derivAlongImag f) x ≤ iteratedFDerivNorm (n + 1) f x := by
  have h := iteratedFDerivNorm_fderiv_apply_le hU hf hx Complex.I n
  rw [Complex.norm_I, one_mul] at h
  exact h

theorem fderiv_eq_smulRight_re_add_smulRight_im (f : ℂ → E) : fderiv ℝ f = fun z =>
    ContinuousLinearMap.smulRightL ℝ ℂ E Complex.reCLM (derivAlongReal f z) +
      ContinuousLinearMap.smulRightL ℝ ℂ E Complex.imCLM (derivAlongImag f z) := by
  ext1 z
  ext1 v
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, Complex.imCLM_apply, derivAlongReal, derivAlongImag]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]

theorem norm_smulRightL_le_one (c : StrongDual ℝ ℂ) (hc : ‖c‖ ≤ 1) : ‖ContinuousLinearMap.smulRightL ℝ ℂ E c‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply, norm_smul]
    have h1 : ‖c x‖ ≤ ‖c‖ * ‖x‖ := c.le_opNorm x
    have h2 : ‖c‖ * ‖x‖ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg _) hc
    nlinarith [norm_nonneg v, norm_nonneg x, norm_nonneg (c x)]

theorem iteratedFDerivNorm_succ_le_add {f : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x : ℂ} (hx : x ∈ U)
    (n : ℕ) : iteratedFDerivNorm (n + 1) f x ≤ iteratedFDerivNorm n (derivAlongReal f) x + iteratedFDerivNorm n (derivAlongImag f) x := by
  rw [iteratedFDerivNorm, ← norm_iteratedFDeriv_fderiv, fderiv_eq_smulRight_re_add_smulRight_im]
  have h1 := (ContinuousLinearMap.smulRightL ℝ ℂ E Complex.reCLM).contDiff.comp_contDiffOn (contDiffOn_derivAlongReal hU hf)
  have h2 := (ContinuousLinearMap.smulRightL ℝ ℂ E Complex.imCLM).contDiff.comp_contDiffOn (contDiffOn_derivAlongImag hU hf)
  refine (iteratedFDerivNorm_add_le hU h1 h2 hx n).trans (add_le_add ?_ ?_)
  · refine (iteratedFDerivNorm_comp_clm_le _ hU (contDiffOn_derivAlongReal hU hf) hx n).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_smulRightL_le_one _ (by simp))
  · refine (iteratedFDerivNorm_comp_clm_le _ hU (contDiffOn_derivAlongImag hU hf) hx n).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_smulRightL_le_one _ (by simp))

theorem derivAlongReal_derivAlongImag_comm {f : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x : ℂ}
    (hx : x ∈ U) : derivAlongReal (derivAlongImag f) x = derivAlongImag (derivAlongReal f) x := by
  have hfx := hf.contDiffAt (hU.mem_nhds hx)
  have hs := hfx.isSymmSndFDerivAt (by simpa using natCast_le_top 2)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hfx.fderiv_right (m := ∞) (by simp)).differentiableAt (by simpa using nle 1)
  have e1 : derivAlongReal (derivAlongImag f) x = fderiv ℝ (fderiv ℝ f) x 1 Complex.I := by
    simp only [derivAlongReal]
    rw [show derivAlongImag f = fun y => fderiv ℝ f y Complex.I from rfl, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have e2 : derivAlongImag (derivAlongReal f) x = fderiv ℝ (fderiv ℝ f) x Complex.I 1 := by
    simp only [derivAlongImag]
    rw [show derivAlongReal f = fun y => fderiv ℝ f y 1 from rfl, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [e1, e2]
  exact hs 1 Complex.I

end UniformIteratedDerivBounds
end MonopoleEquations
