import MonopoleEquations.RadialAndCylinderGauges.RealImagDirectionalDerivatives
open scoped ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace CoshWeightIntegralBound
open PlanarFieldEquations

lemma coshWeight_eq (z : ℂ) : coshWeight z = Real.cosh z.re * Real.cosh z.im := rfl

lemma coshWeight_pos (z : ℂ) : 0 < coshWeight z := by rw [coshWeight_eq]; exact mul_pos (Real.cosh_pos _) (Real.cosh_pos _)

lemma continuous_coshWeight : Continuous coshWeight := by
  have : coshWeight = fun z : ℂ => Real.cosh z.re * Real.cosh z.im := rfl
  rw [this]; fun_prop

lemma sinh_sq_le_cosh_sq (x : ℝ) : Real.sinh x ^ 2 ≤ Real.cosh x ^ 2 := by rw [Real.cosh_sq]; linarith

lemma fderiv_eq_zero_of_not_mem_tsupport {f : ℂ → ℝ} {z : ℂ} (hz : z ∉ tsupport f) : fderiv ℝ f z = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hz (tsupport_fderiv_subset ℝ h))

lemma derivAlongReal_comp_normSqReIm_mul_mul_self {φ : ℝ → ℝ} {f : ℂ → ℝ} (hφ : Differentiable ℝ φ) (hf : Differentiable ℝ f) (z : ℂ) :
    derivAlongReal (fun y => φ (normSqReIm y) * (f y * f y)) z =
      φ (normSqReIm z) * (2 * f z * derivAlongReal f z) + f z * f z * (deriv φ (normSqReIm z) * (2 * z.re)) := by
  have h1 : DifferentiableAt ℝ (fun y => φ (normSqReIm y)) z := (hφ _).comp z differentiableAt_normSqReIm
  have h2 : DifferentiableAt ℝ (fun y => f y * f y) z := (hf z).mul (hf z)
  rw [derivAlongReal_mul h1 h2, derivAlongReal_mul (hf z) (hf z), derivAlongReal_comp φ (hφ _) differentiableAt_normSqReIm, derivAlongReal_normSqReIm]; ring

lemma derivAlongImag_comp_normSqReIm_mul_mul_self {φ : ℝ → ℝ} {f : ℂ → ℝ} (hφ : Differentiable ℝ φ) (hf : Differentiable ℝ f) (z : ℂ) :
    derivAlongImag (fun y => φ (normSqReIm y) * (f y * f y)) z =
      φ (normSqReIm z) * (2 * f z * derivAlongImag f z) + f z * f z * (deriv φ (normSqReIm z) * (2 * z.im)) := by
  have h1 : DifferentiableAt ℝ (fun y => φ (normSqReIm y)) z := (hφ _).comp z differentiableAt_normSqReIm
  have h2 : DifferentiableAt ℝ (fun y => f y * f y) z := (hf z).mul (hf z)
  rw [derivAlongImag_mul h1 h2, derivAlongImag_mul (hf z) (hf z), derivAlongImag_comp φ (hφ _) differentiableAt_normSqReIm, derivAlongImag_normSqReIm]; ring

lemma differentiableAt_sinh_re (z : ℂ) : DifferentiableAt ℝ (fun y : ℂ => Real.sinh y.re) z := by fun_prop
lemma differentiableAt_sinh_im (z : ℂ) : DifferentiableAt ℝ (fun y : ℂ => Real.sinh y.im) z := by fun_prop
lemma differentiableAt_cosh_re (z : ℂ) : DifferentiableAt ℝ (fun y : ℂ => Real.cosh y.re) z := by fun_prop
lemma differentiableAt_cosh_im (z : ℂ) : DifferentiableAt ℝ (fun y : ℂ => Real.cosh y.im) z := by fun_prop

lemma derivAlongReal_sinh_re_mul_cosh_im (z : ℂ) : derivAlongReal (fun y : ℂ => Real.sinh y.re * Real.cosh y.im) z = coshWeight z := by
  rw [derivAlongReal_mul (differentiableAt_sinh_re z) (differentiableAt_cosh_im z), derivAlongReal_comp (F := fun y : ℂ => y.im) Real.cosh (by fun_prop) differentiableAt_im,
    derivAlongReal_comp (F := fun y : ℂ => y.re) Real.sinh (by fun_prop) differentiableAt_re, derivAlongReal_re, derivAlongReal_im, coshWeight_eq,
    Real.deriv_sinh]; ring

lemma derivAlongImag_cosh_re_mul_sinh_im (z : ℂ) : derivAlongImag (fun y : ℂ => Real.cosh y.re * Real.sinh y.im) z = coshWeight z := by
  rw [derivAlongImag_mul (differentiableAt_cosh_re z) (differentiableAt_sinh_im z), derivAlongImag_comp (F := fun y : ℂ => y.im) Real.sinh (by fun_prop) differentiableAt_im,
    derivAlongImag_comp (F := fun y : ℂ => y.re) Real.cosh (by fun_prop) differentiableAt_re, derivAlongImag_re, derivAlongImag_im, coshWeight_eq,
    Real.deriv_sinh]; ring

lemma mul_sinh_nonneg (x : ℝ) : 0 ≤ x * Real.sinh x := by
  rcases le_total 0 x with h | h
  · exact mul_nonneg h (Real.sinh_nonneg_iff.2 h)
  · have h' : Real.sinh x ≤ 0 := by
      have := Real.sinh_nonneg_iff.2 (neg_nonneg.2 h); rw [Real.sinh_neg] at this; linarith
    nlinarith

lemma pointwise_weighted_ineq_of_sq_le_sq (η d fz a b B₁ B₂ W re im : ℝ) (hη : 0 ≤ η) (hd : 0 ≤ d) (hW : 0 < W)
    (h₁ : B₁ ^ 2 ≤ W ^ 2) (h₂ : B₂ ^ 2 ≤ W ^ 2) (hr : 0 ≤ re * B₁) (hi : 0 ≤ im * B₂) :
    η * (fz ^ 2 * W) - 2 * (η * ((a ^ 2 + b ^ 2) * W)) ≤
      (η * (fz * fz) * W + B₁ * (η * (2 * fz * a) + fz * fz * (d * (2 * re)))) +
      (η * (fz * fz) * W + B₂ * (η * (2 * fz * b) + fz * fz * (d * (2 * im)))) := by
  have c := weighted_quadratic_nonneg_of_sq_le_sq fz a b B₁ B₂ W hW h₁ h₂
  nlinarith [mul_nonneg hη c, mul_nonneg (mul_nonneg (sq_nonneg fz) hd) (add_nonneg hr hi)]

theorem integral_cutoff_sq_mul_coshWeight_le (hL : DbarIntegralIdentities) (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hm : Monotone φ) (h0 : ∀ x, 0 ≤ φ x)
    (f : ℂ → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    ∫ z, φ (normSqReIm z) * (f z ^ 2 * coshWeight z) ≤ 2 * ∫ z, φ (normSqReIm z) * ((derivAlongReal f z ^ 2 + derivAlongImag f z ^ 2) * coshWeight z) := by
  have cre : ContDiff ℝ 1 (fun y : ℂ => y.re) := Complex.reCLM.contDiff
  have cim : ContDiff ℝ 1 (fun y : ℂ => y.im) := Complex.imCLM.contDiff
  have hsq : ContDiff ℝ 1 normSqReIm := (cre.mul cre).add (cim.mul cim)
  have hη : ContDiff ℝ 1 (fun z => φ (normSqReIm z)) := hφ.comp hsq
  have dφ : Differentiable ℝ φ := hφ.differentiable (by simp)
  have df : Differentiable ℝ f := hf.differentiable (by simp)
  have hP : ContDiff ℝ 1 (fun y => φ (normSqReIm y) * (f y * f y)) := hη.mul (hf.mul hf)
  have dP : Differentiable ℝ (fun y => φ (normSqReIm y) * (f y * f y)) := hP.differentiable (by simp)
  have hB₁ : ContDiff ℝ 1 (fun y : ℂ => Real.sinh y.re * Real.cosh y.im) :=
    (Real.contDiff_sinh.comp cre).mul (Real.contDiff_cosh.comp cim)
  have hB₂ : ContDiff ℝ 1 (fun y : ℂ => Real.cosh y.re * Real.sinh y.im) :=
    (Real.contDiff_cosh.comp cre).mul (Real.contDiff_sinh.comp cim)
  have hX : ContDiff ℝ 1 (fun y => φ (normSqReIm y) * (f y * f y) * (Real.sinh y.re * Real.cosh y.im)) :=
    hP.mul hB₁
  have hY : ContDiff ℝ 1 (fun y => φ (normSqReIm y) * (f y * f y) * (Real.cosh y.re * Real.sinh y.im)) :=
    hP.mul hB₂
  have hXc : HasCompactSupport
      (fun y => φ (normSqReIm y) * (f y * f y) * (Real.sinh y.re * Real.cosh y.im)) :=
    hfc.mono (fun y hy => by
      simp only [Function.mem_support] at hy ⊢; intro h; apply hy; simp [h])
  have hYc : HasCompactSupport
      (fun y => φ (normSqReIm y) * (f y * f y) * (Real.cosh y.re * Real.sinh y.im)) :=
    hfc.mono (fun y hy => by
      simp only [Function.mem_support] at hy ⊢; intro h; apply hy; simp [h])
  have hint := hL.1 _ _ hX hY hXc hYc
  have hdt : Continuous (derivAlongReal f) := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdh : Continuous (derivAlongImag f) := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hpt : ∀ z, φ (normSqReIm z) * (f z ^ 2 * coshWeight z) - 2 * (φ (normSqReIm z) * ((derivAlongReal f z ^ 2 + derivAlongImag f z ^ 2) * coshWeight z)) ≤
      derivAlongReal (fun y => φ (normSqReIm y) * (f y * f y) * (Real.sinh y.re * Real.cosh y.im)) z +
      derivAlongImag (fun y => φ (normSqReIm y) * (f y * f y) * (Real.cosh y.re * Real.sinh y.im)) z := by
    intro z
    have e₁ : DifferentiableAt ℝ (fun y : ℂ => Real.sinh y.re * Real.cosh y.im) z := (differentiableAt_sinh_re z).mul (differentiableAt_cosh_im z)
    have e₂ : DifferentiableAt ℝ (fun y : ℂ => Real.cosh y.re * Real.sinh y.im) z := (differentiableAt_cosh_re z).mul (differentiableAt_sinh_im z)
    rw [derivAlongReal_mul (dP z) e₁, derivAlongImag_mul (dP z) e₂, derivAlongReal_comp_normSqReIm_mul_mul_self dφ df,
      derivAlongImag_comp_normSqReIm_mul_mul_self dφ df, derivAlongReal_sinh_re_mul_cosh_im, derivAlongImag_cosh_re_mul_sinh_im]
    apply pointwise_weighted_ineq_of_sq_le_sq _ _ _ _ _ _ _ _ z.re z.im (h0 _) hm.deriv_nonneg (coshWeight_pos z)
    · rw [coshWeight_eq, mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_right (sinh_sq_le_cosh_sq _) (sq_nonneg _)
    · rw [coshWeight_eq, mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_left (sinh_sq_le_cosh_sq _) (sq_nonneg _)
    · rw [← mul_assoc]; exact mul_nonneg (mul_sinh_nonneg _) (Real.cosh_pos _).le
    · rw [mul_left_comm]; exact mul_nonneg (Real.cosh_pos _).le (mul_sinh_nonneg _)
  have i1 : Integrable (fun z => φ (normSqReIm z) * (f z ^ 2 * coshWeight z)) :=
    (hη.continuous.mul ((hf.continuous.pow 2).mul continuous_coshWeight)).integrable_of_hasCompactSupport
      (hfc.mono (fun y hy => by
        simp only [Function.mem_support] at hy ⊢; intro h; apply hy; simp [h]))
  have i2 : Integrable (fun z => φ (normSqReIm z) * ((derivAlongReal f z ^ 2 + derivAlongImag f z ^ 2) * coshWeight z)) :=
    (hη.continuous.mul (((hdt.pow 2).add (hdh.pow 2)).mul continuous_coshWeight)).integrable_of_hasCompactSupport
      (HasCompactSupport.mono' hfc (fun y hy => by
        by_contra h; apply hy; simp [derivAlongReal, derivAlongImag, fderiv_eq_zero_of_not_mem_tsupport h]))
  have i3a : Integrable (derivAlongReal (fun y => φ (normSqReIm y) * (f y * f y) * (Real.sinh y.re * Real.cosh y.im))) :=
    ((hX.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hXc.fderiv_apply ℝ 1)
  have i3b : Integrable (derivAlongImag (fun y => φ (normSqReIm y) * (f y * f y) * (Real.cosh y.re * Real.sinh y.im))) :=
    ((hY.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hYc.fderiv_apply ℝ Complex.I)
  have hmono : ∫ z, (φ (normSqReIm z) * (f z ^ 2 * coshWeight z) -
        2 * (φ (normSqReIm z) * ((derivAlongReal f z ^ 2 + derivAlongImag f z ^ 2) * coshWeight z))) ≤
      ∫ z, (derivAlongReal (fun y => φ (normSqReIm y) * (f y * f y) * (Real.sinh y.re * Real.cosh y.im)) z +
        derivAlongImag (fun y => φ (normSqReIm y) * (f y * f y) * (Real.cosh y.re * Real.sinh y.im)) z) :=
    integral_mono (i1.sub (i2.const_mul 2)) (i3a.add i3b) hpt
  rw [integral_sub i1 (i2.const_mul 2), integral_const_mul, hint] at hmono
  linarith

end CoshWeightIntegralBound
end MonopoleEquations
