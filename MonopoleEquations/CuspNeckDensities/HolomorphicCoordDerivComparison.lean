import MonopoleEquations.CuspNeckDensities.LogSincAndLineNeckRescale
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DivDifferenceFDeriv


theorem fderiv_divDifference_re_add_im_mul_I_apply (N : ℝ → ℝ) (X ε : ℝ) (ξ : ℂ) (hN : DifferentiableAt ℝ N (X - ε * ξ.re)) (v : ℂ) :
    fderiv ℝ (fun y : ℂ => (((N X - N (X - ε * y.re)) / ε : ℝ) : ℂ) + y.im * I) ξ v =
      ((ε⁻¹ * (deriv N (X - ε * ξ.re) * (ε * v.re)) : ℝ) : ℂ) + v.im * I := by
  have h0 : HasFDerivAt (fun y : ℂ => y.re) (reCLM : ℂ →L[ℝ] ℝ) ξ := reCLM.hasFDerivAt
  have h1 := (h0.const_mul ε).const_sub X
  have h2 := hN.hasDerivAt.comp_hasFDerivAt ξ h1
  have h3 := (h2.const_sub (N X)).const_mul ε⁻¹
  have h4 := (ofRealCLM.hasFDerivAt (x := ε⁻¹ * (N X - N (X - ε * ξ.re)))).comp ξ h3
  have h5 := ((ofRealCLM.hasFDerivAt (x := ξ.im)).comp ξ (imCLM.hasFDerivAt (x := ξ))).mul_const I
  have h6 := h4.add h5
  have h7 := h6.congr_of_eventuallyEq (f₁ := fun y : ℂ => (((N X - N (X - ε * y.re)) / ε : ℝ) : ℂ) + y.im * I)
    (Eventually.of_forall fun y => by simp [div_eq_inv_mul])
  rw [h7.fderiv]
  simp [mul_comm]

end MonopoleEquations.DivDifferenceFDeriv

namespace MonopoleEquations.LongNeckCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

theorem exists_norm_le_mul_norm_fderiv_holomorphicCoordAtModulus [Fact NeckRescalingFamilyProperties] [Fact NeckRescaleProperties] (hS : P.StandardHypotheses) : ∃ C : ℝ, 1 ≤ C ∧ ∀ l ζ X ε l', IsNeckCentre P l ζ X ε →
    l / 3 ≤ l' → l' ≤ 3 * l → ∀ ξ ∈ ball (0 : ℂ) 1, ∀ v : ℂ, ‖v‖ ≤ C * ‖fderiv ℝ (holomorphicCoordAtModulus P l l' X ε) ξ v‖ := by
  obtain ⟨c, c0, hc⟩ := exists_pos_le_deriv_lineNeckRescale hS.isAdmissible.isNeckCoordinate
  refine ⟨max 1 c⁻¹, le_max_left _ _, ?_⟩
  intro l ζ X ε l' hC h1 h2 ξ hξ v
  obtain ⟨e0, -, -, -⟩ := hC.radius_bounds hS
  have a := le_thickRadius hS
  have ha : P.thickRadius = P.constants.terminalDepth + 10 := rfl
  have hr := hC.depth_sub_radius_mul_bounds hS (abs_re_le_one_and_abs_im_lt_one_of_mem_ball hξ).1
  have x0 : 0 < X - ε * ξ.re := by linarith
  have x1 : X - ε * ξ.re < 2 * l := by linarith
  have hd := (hc (2 * l) (2 * l') (X - ε * ξ.re) (by linarith) (by linarith) (by linarith) x0 x1).1
  have hdiff : DifferentiableAt ℝ (lineNeckRescale P.profile P.profileInv (2 * l) (2 * l')) (X - ε * ξ.re) :=
    differentiableAt_of_deriv_ne_zero (by linarith)
  have hf := MonopoleEquations.DivDifferenceFDeriv.fderiv_divDifference_re_add_im_mul_I_apply (lineNeckRescale P.profile P.profileInv (2 * l) (2 * l')) X ε ξ hdiff v
  set d := deriv (lineNeckRescale P.profile P.profileInv (2 * l) (2 * l')) (X - ε * ξ.re)
  rw [show ε⁻¹ * (d * (ε * v.re)) = d * v.re by field_simp] at hf
  change fderiv ℝ (holomorphicCoordAtModulus P l l' X ε) ξ v = _ at hf
  rw [hf]
  set C := max 1 c⁻¹
  have C1 : 1 ≤ C := le_max_left _ _
  have C2 : c⁻¹ ≤ C := le_max_right _ _
  have ci : c⁻¹ * c = 1 := inv_mul_cancel₀ c0.ne'
  have Cd : 1 ≤ C * d := by
    have : c⁻¹ * c ≤ C * d := mul_le_mul C2 hd c0.le (by linarith)
    linarith
  have hC0 : 0 ≤ C := by linarith
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im]
  have q1 : v.re * v.re ≤ (C * d) ^ 2 * (v.re * v.re) := by
    have : 1 ≤ (C * d) ^ 2 := by nlinarith
    nlinarith [mul_self_nonneg v.re]
  have q2 : v.im * v.im ≤ C ^ 2 * (v.im * v.im) := by
    have : 1 ≤ C ^ 2 := by nlinarith
    nlinarith [mul_self_nonneg v.im]
  nlinarith

end MonopoleEquations.LongNeckCharts
