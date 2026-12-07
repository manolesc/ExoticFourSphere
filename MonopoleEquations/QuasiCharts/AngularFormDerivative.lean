import MonopoleEquations.QuasiCharts.AngularOneForm
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace AngularFormPrimitive
open TubeModelGeometry

lemma hasFDerivAt_arg_evenCoordsToComplex_div (z₀ : ℂ) (x : RealFourSpace) (h : evenCoordsToComplex x / z₀ ∈ Complex.slitPlane) :
    HasFDerivAt (fun y => Complex.arg (evenCoordsToComplex y / z₀)) (angularForm x) x := by
  have hz₀ : z₀ ≠ 0 := by rintro rfl; simp at h
  have hx : evenCoordsToComplex x ≠ 0 := by intro h0; rw [h0, zero_div] at h; simp at h
  have hf : HasFDerivAt (fun y => evenCoordsToComplex y / z₀) (z₀⁻¹ • evenCoordsToComplexCLM) x := by
    have := (z₀⁻¹ • evenCoordsToComplexCLM).hasFDerivAt (x := x)
    convert this using 1
    funext y; simp [div_eq_inv_mul]
  have hl := (Complex.hasDerivAt_log h).comp_hasFDerivAt x hf
  have ha := Complex.imCLM.hasFDerivAt.comp x hl
  have e : (fun y => Complex.arg (evenCoordsToComplex y / z₀)) = Complex.imCLM ∘ Complex.log ∘ fun y => evenCoordsToComplex y / z₀ := by
    funext y; simp [Complex.log_im]
  rw [e]
  refine ha.congr_fderiv ?_
  · ext v
    have key : (evenCoordsToComplex x / z₀)⁻¹ * (z₀⁻¹ * evenCoordsToComplex v) = evenCoordsToComplex v * (evenCoordsToComplex x)⁻¹ := by field_simp
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply, evenCoordsToComplexCLM_apply, Complex.imCLM_apply, smul_eq_mul, smul_eq_mul, key,
      angularForm_apply, Complex.mul_im, Complex.inv_re, Complex.inv_im, ← Complex.sq_norm]
    simp only [evenCoordsToComplex_re, evenCoordsToComplex_im]
    ring

lemma isSmoothNear_and_fderiv_arg_sub_eq_argOneForm (z₀ : ℂ) (x : RealFourSpace) (h : evenCoordsToComplex x / z₀ ∈ Complex.slitPlane) :
    IsSmoothNear (fun y => Complex.arg (evenCoordsToComplex y / z₀) - cutoffArgSubStep (evenCoordsToComplex y)) x ∧
    fderiv ℝ (fun y => Complex.arg (evenCoordsToComplex y / z₀) - cutoffArgSubStep (evenCoordsToComplex y)) x = argOneForm x := by
  have hc : Continuous fun y : RealFourSpace => evenCoordsToComplex y / z₀ := evenCoordsToComplexCLM.continuous.div_const z₀
  constructor
  · show ∀ᶠ y in 𝓝 x, _
    filter_upwards [hc.continuousAt.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds h)]
      with y hy
    exact ((contDiffAt_arg_of_mem_slitPlane hy).comp y ((evenCoordsToComplexCLM.contDiff.div_const z₀).contDiffAt)).sub
      cutoffPotentialOnPlane_contDiff.contDiffAt
  · exact ((hasFDerivAt_arg_evenCoordsToComplex_div z₀ x h).sub (cutoffPotentialOnPlane_differentiable x).hasFDerivAt).fderiv

lemma isOpen_three_lt_norm_evenCoordsToComplex : IsOpen {y : RealFourSpace | 3 < ‖evenCoordsToComplex y‖} :=
  isOpen_lt continuous_const (evenCoordsToComplexCLM.continuous.norm)

lemma argOneForm_eq_fderiv_argStep_of_three_lt_norm (x : RealFourSpace) (hx : 3 < ‖evenCoordsToComplex x‖) :
    (0 < x 2 → argOneForm x = fderiv ℝ (fun y : RealFourSpace => argStep (y 0)) x) ∧
    (x 2 < 0 → argOneForm x = -fderiv ℝ (fun y : RealFourSpace => argStep (y 0)) x) ∧ (1 < |x 0| → argOneForm x = 0) := by
  have o2 : IsOpen {y : RealFourSpace | 0 < y 2} := isOpen_lt continuous_const (coordProj 2).continuous
  have o2' : IsOpen {y : RealFourSpace | y 2 < 0} := isOpen_lt (coordProj 2).continuous continuous_const
  have o0 : IsOpen {y : RealFourSpace | 1 < y 0} := isOpen_lt continuous_const (coordProj 0).continuous
  have o0' : IsOpen {y : RealFourSpace | y 0 < -1} := isOpen_lt (coordProj 0).continuous continuous_const
  refine ⟨fun h2 => ?_, fun h2 => ?_, fun h0 => ?_⟩
  · have hs : evenCoordsToComplex x / 1 ∈ Complex.slitPlane := by
      rw [div_one]; exact Complex.mem_slitPlane_iff.2 (Or.inr (by simp; exact h2.ne'))
    rw [← (isSmoothNear_and_fderiv_arg_sub_eq_argOneForm 1 x hs).2]
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [isOpen_three_lt_norm_evenCoordsToComplex.mem_nhds hx, o2.mem_nhds h2] with y hy1 hy2
    have hy2' : 0 < (evenCoordsToComplex y).im := hy2
    show Complex.arg (evenCoordsToComplex y / 1) - cutoffArgSubStep (evenCoordsToComplex y) = argStep (y 0)
    rw [div_one, cutoffArgSubStep_eq_argSubStep_of_three_le_norm hy1.le, argSubStep_of_im_pos hy2', evenCoordsToComplex_re]; ring
  · have hs : evenCoordsToComplex x / 1 ∈ Complex.slitPlane := by
      rw [div_one]; exact Complex.mem_slitPlane_iff.2 (Or.inr (by simp; exact h2.ne))
    rw [← (isSmoothNear_and_fderiv_arg_sub_eq_argOneForm 1 x hs).2, ← fderiv_neg]
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [isOpen_three_lt_norm_evenCoordsToComplex.mem_nhds hx, o2'.mem_nhds h2] with y hy1 hy2
    have hy2' : (evenCoordsToComplex y).im < 0 := hy2
    show Complex.arg (evenCoordsToComplex y / 1) - cutoffArgSubStep (evenCoordsToComplex y) = -argStep (y 0)
    rw [div_one, cutoffArgSubStep_eq_argSubStep_of_three_le_norm hy1.le, argSubStep_of_im_neg hy2', evenCoordsToComplex_re]; ring
  · rcases lt_abs.1 h0 with h0 | h0
    · have hs : evenCoordsToComplex x / 1 ∈ Complex.slitPlane := by
        rw [div_one]; exact Complex.mem_slitPlane_iff.2 (Or.inl (by simp; linarith))
      rw [← (isSmoothNear_and_fderiv_arg_sub_eq_argOneForm 1 x hs).2, ← fderiv_const_apply (𝕜 := ℝ) (x := x) (0 : ℝ)]
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [isOpen_three_lt_norm_evenCoordsToComplex.mem_nhds hx, o0.mem_nhds h0] with y hy1 hy2
      have hy2' : 1 ≤ (evenCoordsToComplex y).re := le_of_lt hy2
      show Complex.arg (evenCoordsToComplex y / 1) - cutoffArgSubStep (evenCoordsToComplex y) = 0
      rw [div_one, cutoffArgSubStep_eq_argSubStep_of_three_le_norm hy1.le, argSubStep_eq_arg_of_one_le_re hy2', sub_self]
    · have h0' : x 0 < -1 := by linarith
      have hs : evenCoordsToComplex x / (-1) ∈ Complex.slitPlane := by
        rw [div_neg, div_one]; exact Complex.mem_slitPlane_iff.2 (Or.inl (by simp; linarith))
      rw [← (isSmoothNear_and_fderiv_arg_sub_eq_argOneForm (-1) x hs).2, ← fderiv_const_apply (𝕜 := ℝ) (x := x) (0 : ℝ)]
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [isOpen_three_lt_norm_evenCoordsToComplex.mem_nhds hx, o0'.mem_nhds h0'] with y hy1 hy2
      have hy2' : (evenCoordsToComplex y).re ≤ -1 := le_of_lt hy2
      show Complex.arg (evenCoordsToComplex y / (-1)) - cutoffArgSubStep (evenCoordsToComplex y) = 0
      rw [div_neg, div_one, cutoffArgSubStep_eq_argSubStep_of_three_le_norm hy1.le, argSubStep_eq_arg_neg_of_re_le_neg_one hy2', sub_self]

end AngularFormPrimitive
end MonopoleEquations
