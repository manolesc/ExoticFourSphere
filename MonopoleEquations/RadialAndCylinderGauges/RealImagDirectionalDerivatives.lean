import MonopoleEquations.RadialAndCylinderGauges.DbarEstimatesAndGauges
open scoped ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace CoshWeightIntegralBound
open PlanarFieldEquations

def normSqReIm (z : ℂ) : ℝ := z.re * z.re + z.im * z.im

variable {F G : ℂ → ℝ} {z : ℂ}

lemma derivAlongReal_mul (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    derivAlongReal (fun y => F y * G y) z = F z * derivAlongReal G z + G z * derivAlongReal F z := by
  simp only [derivAlongReal]; rw [fderiv_fun_mul hF hG]; simp

lemma derivAlongImag_mul (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    derivAlongImag (fun y => F y * G y) z = F z * derivAlongImag G z + G z * derivAlongImag F z := by
  simp only [derivAlongImag]; rw [fderiv_fun_mul hF hG]; simp

lemma derivAlongReal_add (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    derivAlongReal (fun y => F y + G y) z = derivAlongReal F z + derivAlongReal G z := by
  simp only [derivAlongReal]; rw [fderiv_fun_add hF hG]; simp

lemma derivAlongImag_add (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    derivAlongImag (fun y => F y + G y) z = derivAlongImag F z + derivAlongImag G z := by
  simp only [derivAlongImag]; rw [fderiv_fun_add hF hG]; simp

lemma fderiv_apply_eq_deriv_mul (φ : ℝ → ℝ) (x a : ℝ) : fderiv ℝ φ x a = deriv φ x * a := by
  rw [← fderiv_apply_one_eq_deriv, mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

lemma derivAlongReal_comp (φ : ℝ → ℝ) (hφ : DifferentiableAt ℝ φ (F z)) (hF : DifferentiableAt ℝ F z) :
    derivAlongReal (fun y => φ (F y)) z = deriv φ (F z) * derivAlongReal F z := by
  simp only [derivAlongReal]
  rw [show (fun y => φ (F y)) = φ ∘ F from rfl, fderiv_comp z hφ hF, ContinuousLinearMap.comp_apply,
    fderiv_apply_eq_deriv_mul]

lemma derivAlongImag_comp (φ : ℝ → ℝ) (hφ : DifferentiableAt ℝ φ (F z)) (hF : DifferentiableAt ℝ F z) :
    derivAlongImag (fun y => φ (F y)) z = deriv φ (F z) * derivAlongImag F z := by
  simp only [derivAlongImag]
  rw [show (fun y => φ (F y)) = φ ∘ F from rfl, fderiv_comp z hφ hF, ContinuousLinearMap.comp_apply,
    fderiv_apply_eq_deriv_mul]

lemma derivAlongReal_re : derivAlongReal (fun y : ℂ => y.re) z = 1 := by
  simp only [derivAlongReal]
  rw [show (fun y : ℂ => y.re) = ⇑Complex.reCLM from rfl, ContinuousLinearMap.fderiv]; simp

lemma derivAlongImag_re : derivAlongImag (fun y : ℂ => y.re) z = 0 := by
  simp only [derivAlongImag]
  rw [show (fun y : ℂ => y.re) = ⇑Complex.reCLM from rfl, ContinuousLinearMap.fderiv]; simp

lemma derivAlongReal_im : derivAlongReal (fun y : ℂ => y.im) z = 0 := by
  simp only [derivAlongReal]
  rw [show (fun y : ℂ => y.im) = ⇑Complex.imCLM from rfl, ContinuousLinearMap.fderiv]; simp

lemma derivAlongImag_im : derivAlongImag (fun y : ℂ => y.im) z = 1 := by
  simp only [derivAlongImag]
  rw [show (fun y : ℂ => y.im) = ⇑Complex.imCLM from rfl, ContinuousLinearMap.fderiv]; simp

lemma differentiableAt_re : DifferentiableAt ℝ (fun y : ℂ => y.re) z := Complex.reCLM.differentiableAt
lemma differentiableAt_im : DifferentiableAt ℝ (fun y : ℂ => y.im) z := Complex.imCLM.differentiableAt

lemma differentiableAt_normSqReIm : DifferentiableAt ℝ normSqReIm z := by unfold normSqReIm; fun_prop

lemma derivAlongReal_normSqReIm : derivAlongReal normSqReIm z = 2 * z.re := by
  have e : normSqReIm = fun y : ℂ => (fun y : ℂ => y.re * y.re) y + (fun y : ℂ => y.im * y.im) y := rfl
  rw [e, derivAlongReal_add (by fun_prop) (by fun_prop), derivAlongReal_mul differentiableAt_re differentiableAt_re, derivAlongReal_mul differentiableAt_im differentiableAt_im, derivAlongReal_re, derivAlongReal_im]; ring

lemma derivAlongImag_normSqReIm : derivAlongImag normSqReIm z = 2 * z.im := by
  have e : normSqReIm = fun y : ℂ => (fun y : ℂ => y.re * y.re) y + (fun y : ℂ => y.im * y.im) y := rfl
  rw [e, derivAlongImag_add (by fun_prop) (by fun_prop), derivAlongImag_mul differentiableAt_re differentiableAt_re, derivAlongImag_mul differentiableAt_im differentiableAt_im, derivAlongImag_re, derivAlongImag_im]; ring

lemma weighted_quadratic_nonneg_of_sq_le_sq (f a b B₁ B₂ W : ℝ) (hW : 0 < W) (h₁ : B₁ ^ 2 ≤ W ^ 2) (h₂ : B₂ ^ 2 ≤ W ^ 2) :
    0 ≤ f ^ 2 * W + 2 * f * (a * B₁ + b * B₂) + 2 * (a ^ 2 + b ^ 2) * W := by
  have k : 0 ≤ W * (f ^ 2 * W + 2 * f * (a * B₁ + b * B₂) + 2 * (a ^ 2 + b ^ 2) * W) := by
    nlinarith [sq_nonneg (W * f + a * B₁ + b * B₂), sq_nonneg (a * B₁ - b * B₂),
      mul_le_mul_of_nonneg_left h₁ (sq_nonneg a), mul_le_mul_of_nonneg_left h₂ (sq_nonneg b)]
  exact (mul_nonneg_iff_of_pos_left hW).1 k

end CoshWeightIntegralBound
end MonopoleEquations
