import MonopoleEquations.QuasiCharts.TubeModelDefs
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace AngularFormPrimitive
open TubeModelGeometry

lemma smoothStep_one_sub (t : ℝ) : smoothStep (1 - t) = 1 - smoothStep t := by
  have h := Real.smoothTransition.pos_denom t
  have h' : 0 < expNegInvGlue (1 - t) + expNegInvGlue t := by linarith
  show Real.smoothTransition (1 - t) = 1 - Real.smoothTransition t
  unfold Real.smoothTransition
  rw [sub_sub_cancel]
  field_simp
  ring

lemma argStep_contDiff : ContDiff ℝ ∞ argStep := by
  unfold argStep
  exact contDiff_const.mul ((Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_const.sub contDiff_id).div_const _))

lemma argStep_eq_zero_of_one_le {n : ℝ} (h : 1 ≤ n) : argStep n = 0 := by
  show π * Real.smoothTransition ((1 - n) / 2) = 0
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

lemma argStep_eq_pi_of_le_neg_one {n : ℝ} (h : n ≤ -1) : argStep n = π := by
  show π * Real.smoothTransition ((1 - n) / 2) = π
  rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

lemma argStep_neg (n : ℝ) : argStep (-n) = π - argStep n := by
  unfold argStep
  have : (1 - -n) / 2 = 1 - (1 - n) / 2 := by ring
  rw [this, smoothStep_one_sub]; ring

lemma argSubStep_of_im_pos {z : ℂ} (h : 0 < z.im) : argSubStep z = Complex.arg z - argStep z.re := by
  simp [argSubStep, h.le]

lemma argSubStep_of_im_neg {z : ℂ} (h : z.im < 0) : argSubStep z = Complex.arg z + argStep z.re := by
  simp [argSubStep, not_le.2 h]

lemma argSubStep_eq_arg_of_one_le_re {z : ℂ} (h : 1 ≤ z.re) : argSubStep z = Complex.arg z := by
  unfold argSubStep; rw [argStep_eq_zero_of_one_le h]; split_ifs <;> simp

lemma argSubStep_eq_arg_neg_of_re_le_neg_one {z : ℂ} (h : z.re ≤ -1) : argSubStep z = Complex.arg (-z) := by
  rcases lt_trichotomy z.im 0 with hi | hi | hi
  · rw [argSubStep_of_im_neg hi, argStep_eq_pi_of_le_neg_one h, Complex.arg_neg_eq_arg_add_pi_of_im_neg hi]
  · have h1 : Complex.arg z = π := Complex.arg_eq_pi_iff.2 ⟨by linarith, hi⟩
    have h2 : Complex.arg (-z) = 0 := Complex.arg_eq_zero_iff.2 ⟨by simp; linarith, by simp [hi]⟩
    unfold argSubStep; rw [argStep_eq_pi_of_le_neg_one h, h1, h2]; simp [hi]
  · rw [argSubStep_of_im_pos hi, argStep_eq_pi_of_le_neg_one h, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hi]

lemma contDiffAt_arg_of_mem_slitPlane {z : ℂ} (h : z ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ Complex.arg z := by
  have h1 : ContDiffAt ℝ ∞ Complex.log z := (Complex.contDiffAt_log h).restrict_scalars ℝ
  have h2 : Complex.arg = fun w => Complex.imCLM (Complex.log w) := by
    funext w; simp [Complex.log_im]
  rw [h2]; exact Complex.imCLM.contDiff.contDiffAt.comp z h1

lemma contDiff_re : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff

lemma contDiffAt_argSubStep_of_one_lt_norm {z : ℂ} (hz : 1 < ‖z‖) : ContDiffAt ℝ ∞ argSubStep z := by
  rcases lt_trichotomy z.im 0 with hi | hi | hi
  · have hs : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr hi.ne)
    have hc : ContDiffAt ℝ ∞ (fun w => Complex.arg w + argStep w.re) z :=
      (contDiffAt_arg_of_mem_slitPlane hs).add ((argStep_contDiff.comp contDiff_re).contDiffAt)
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hi] with w hw
    exact argSubStep_of_im_neg hw
  · have hre : 1 < |z.re| := by
      have := Complex.norm_le_abs_re_add_abs_im z
      rw [hi, abs_zero, add_zero] at this; linarith
    rcases lt_abs.1 hre with hr | hr
    · have hs : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl (by linarith))
      refine (contDiffAt_arg_of_mem_slitPlane hs).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hr] with w hw
      exact argSubStep_eq_arg_of_one_le_re hw.le
    · have hs : -z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl (by simp; linarith))
      have hc : ContDiffAt ℝ ∞ (fun w : ℂ => Complex.arg (-w)) z :=
        (contDiffAt_arg_of_mem_slitPlane hs).comp z contDiff_neg.contDiffAt
      refine hc.congr_of_eventuallyEq ?_
      have hr' : z.re < -1 := by linarith
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hr'] with w hw
      exact argSubStep_eq_arg_neg_of_re_le_neg_one hw.le
  · have hs : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr hi.ne')
    have hc : ContDiffAt ℝ ∞ (fun w => Complex.arg w - argStep w.re) z :=
      (contDiffAt_arg_of_mem_slitPlane hs).sub ((argStep_contDiff.comp contDiff_re).contDiffAt)
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hi] with w hw
    exact argSubStep_of_im_pos hw

lemma smoothStep_norm_sq_eq_zero_of_norm_le_two {z : ℂ} (h : ‖z‖ ≤ 2) : smoothStep ((‖z‖ ^ 2 - 4) / 5) = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have : ‖z‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg z]
  linarith

lemma smoothStep_norm_sq_eq_one_of_three_le_norm {z : ℂ} (h : 3 ≤ ‖z‖) : smoothStep ((‖z‖ ^ 2 - 4) / 5) = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have : 9 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [le_div_iff₀ (by norm_num)]; linarith

lemma cutoffArgSubStep_eq_zero_of_norm_le_two {z : ℂ} (h : ‖z‖ ≤ 2) : cutoffArgSubStep z = 0 := by
  unfold cutoffArgSubStep; rw [smoothStep_norm_sq_eq_zero_of_norm_le_two h, zero_mul]

lemma cutoffArgSubStep_eq_argSubStep_of_three_le_norm {z : ℂ} (h : 3 ≤ ‖z‖) : cutoffArgSubStep z = argSubStep z := by
  unfold cutoffArgSubStep; rw [smoothStep_norm_sq_eq_one_of_three_le_norm h, one_mul]

lemma cutoffArgSubStep_contDiff : ContDiff ℝ ∞ cutoffArgSubStep := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : 1 < ‖z‖
  · exact ((Real.smoothTransition.contDiff (n := ⊤)).comp
      (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)).contDiffAt.mul (contDiffAt_argSubStep_of_one_lt_norm hz)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have : ‖z‖ < 2 := by linarith
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds this] with w hw
    exact cutoffArgSubStep_eq_zero_of_norm_le_two hw.le

lemma argSubStep_neg_of_one_lt_norm {z : ℂ} (hz : 1 < ‖z‖) : argSubStep (-z) = argSubStep z := by
  rcases lt_trichotomy z.im 0 with hi | hi | hi
  · have : 0 < (-z).im := by simp; linarith
    rw [argSubStep_of_im_pos this, argSubStep_of_im_neg hi, Complex.arg_neg_eq_arg_add_pi_of_im_neg hi, Complex.neg_re, argStep_neg]
    ring
  · have hre : 1 < |z.re| := by
      have := Complex.norm_le_abs_re_add_abs_im z
      rw [hi, abs_zero, add_zero] at this; linarith
    rcases lt_abs.1 hre with hr | hr
    · rw [argSubStep_eq_arg_of_one_le_re hr.le, argSubStep_eq_arg_neg_of_re_le_neg_one (by simp; linarith), neg_neg]
    · rw [argSubStep_eq_arg_neg_of_re_le_neg_one (z := z) (by linarith), argSubStep_eq_arg_of_one_le_re (z := -z) (by simp; linarith)]
  · have : (-z).im < 0 := by simp; linarith
    rw [argSubStep_of_im_neg this, argSubStep_of_im_pos hi, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hi, Complex.neg_re, argStep_neg]
    ring

lemma cutoffArgSubStep_neg (z : ℂ) : cutoffArgSubStep (-z) = cutoffArgSubStep z := by
  by_cases hz : ‖z‖ ≤ 2
  · rw [cutoffArgSubStep_eq_zero_of_norm_le_two hz, cutoffArgSubStep_eq_zero_of_norm_le_two (by rwa [norm_neg])]
  · unfold cutoffArgSubStep; rw [norm_neg, argSubStep_neg_of_one_lt_norm (by linarith [not_le.1 hz])]

end AngularFormPrimitive
end MonopoleEquations
