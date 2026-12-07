import MonopoleEquations.ThinTubeGluing.QuaternionSpanOneJ
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace SlitPlaneSeedPullback
open PlanarFieldEquations DeckPeriodicTubeSolutions

def rotatedSlitPlane (β : ℝ) : Set ℂ := {u | u * Complex.exp (-β * Complex.I) ∈ Complex.slitPlane}

def argBranch (β : ℝ) (u : ℂ) : ℝ := β + Complex.arg (u * Complex.exp (-β * Complex.I))
def rotatedThreeHalvesPow (β : ℝ) (u : ℂ) : ℂ := Complex.exp (3 / 2 * β * Complex.I) * threeHalvesPow (u * Complex.exp (-β * Complex.I))
def rotatedHalfArg (β : ℝ) (u : ℂ) : ℝ := (β + Complex.arg (u * Complex.exp (-β * Complex.I))) / 2

theorem rotatedHalfArg_eq_argBranch_div_two (β : ℝ) (u : ℂ) : rotatedHalfArg β u = argBranch β u / 2 := rfl

theorem norm_mul_exp_neg_mul_I (β : ℝ) (u : ℂ) : ‖u * Complex.exp (-β * Complex.I)‖ = ‖u‖ := by
  rw [norm_mul, show (-(β : ℂ)) * Complex.I = ((-β : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

theorem ne_zero_of_mem_rotatedSlitPlane (β : ℝ) {u : ℂ} (hu : u ∈ rotatedSlitPlane β) : u ≠ 0 := by
  intro h; rw [rotatedSlitPlane, Set.mem_setOf_eq, h, zero_mul] at hu; exact Complex.slitPlane_ne_zero hu rfl

theorem mem_rotatedSlitPlane_arg {u : ℂ} (hu : u ≠ 0) : u ∈ rotatedSlitPlane (Complex.arg u) := by
  show u * Complex.exp (-(Complex.arg u : ℂ) * Complex.I) ∈ Complex.slitPlane
  have h : u * Complex.exp (-(Complex.arg u : ℂ) * Complex.I) = ((‖u‖ : ℝ) : ℂ) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I u]
    rw [mul_assoc, ← Complex.exp_add]; simp
  rw [h]; exact Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 hu)

theorem norm_mul_exp_arg_mul_I (u : ℂ) : ((‖u‖ : ℝ) : ℂ) * Complex.exp ((Complex.arg u : ℂ) * Complex.I) = u :=
  Complex.norm_mul_exp_arg_mul_I u

theorem exists_eq_arg_add_two_pi_mul_of_norm_mul_exp {u : ℂ} (hu : u ≠ 0) {θ : ℝ} (h : ((‖u‖ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = u) :
    ∃ m : ℤ, θ = Complex.arg u + 2 * Real.pi * m := by
  have hn : ((‖u‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hu).ne'
  have he : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((Complex.arg u : ℂ) * Complex.I) := by
    have := h.trans (norm_mul_exp_arg_mul_I u).symm
    exact mul_left_cancel₀ hn this
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simpa [mul_comm] using this

theorem norm_mul_exp_argBranch_mul_I (β : ℝ) (u : ℂ) : ((‖u‖ : ℝ) : ℂ) * Complex.exp ((argBranch β u : ℂ) * Complex.I) = u := by
  have h := norm_mul_exp_arg_mul_I (u * Complex.exp (-β * Complex.I))
  rw [norm_mul_exp_neg_mul_I] at h
  have : u = u * Complex.exp (-β * Complex.I) * Complex.exp (β * Complex.I) := by
    rw [mul_assoc, ← Complex.exp_add]; simp
  conv_rhs => rw [this, ← h]
  rw [argBranch, mul_assoc, ← Complex.exp_add]; push_cast; ring_nf

theorem threeHalvesPow_eq_polar_form {w : ℂ} (hw : w ≠ 0) :
    threeHalvesPow w = ((‖w‖ ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (((3 / 2 : ℝ) * Complex.arg w : ℝ) * Complex.I) := by
  unfold threeHalvesPow
  rw [Complex.cpow_def_of_ne_zero hw]
  have hl : Complex.log w = ((Real.log ‖w‖ : ℝ) : ℂ) + (Complex.arg w : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
  rw [hl, Real.rpow_def_of_pos (norm_pos_iff.2 hw), Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem rotatedThreeHalvesPow_eq_norm_rpow_mul_exp (β : ℝ) {u : ℂ} (hu : u ∈ rotatedSlitPlane β) :
    rotatedThreeHalvesPow β u = ((‖u‖ ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (((3 / 2 : ℝ) * argBranch β u : ℝ) * Complex.I) := by
  have hw : u * Complex.exp (-β * Complex.I) ≠ 0 := Complex.slitPlane_ne_zero hu
  rw [rotatedThreeHalvesPow, threeHalvesPow_eq_polar_form hw, norm_mul_exp_neg_mul_I, argBranch]
  rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring

theorem threeHalvesPow_eq_norm_rpow_mul_exp_arg {u : ℂ} (hu : u ≠ 0) :
    threeHalvesPow u = ((‖u‖ ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (((3 / 2 : ℝ) * Complex.arg u : ℝ) * Complex.I) :=
  threeHalvesPow_eq_polar_form hu

theorem hasFDerivAt_argBranch (β : ℝ) {u : ℂ} (hu : u ∈ rotatedSlitPlane β) :
    HasFDerivAt (argBranch β) (Complex.imCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      (Complex.exp (-β * Complex.I) / (u * Complex.exp (-β * Complex.I)))).restrictScalars ℝ)) u := by
  have hfun : argBranch β = fun u => β + (Complex.log (u * Complex.exp (-β * Complex.I))).im := by
    funext u; simp [argBranch, Complex.log_im]
  have hd : HasDerivAt (fun u => Complex.log (u * Complex.exp (-β * Complex.I)))
      (Complex.exp (-β * Complex.I) / (u * Complex.exp (-β * Complex.I))) u :=
    (hasDerivAt_mul_const (Complex.exp (-β * Complex.I))).clog hu
  rw [hfun]
  exact ((Complex.imCLM.hasFDerivAt).comp u (hd.hasFDerivAt.restrictScalars ℝ)).const_add β

theorem fderiv_argBranch_apply (β : ℝ) {u : ℂ} (hu : u ∈ rotatedSlitPlane β) (v : ℂ) : fderiv ℝ (argBranch β) u v = (v * u⁻¹).im := by
  rw [(hasFDerivAt_argBranch β hu).fderiv]
  have hc : Complex.exp (-β * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have key : Complex.exp (-β * Complex.I) / (u * Complex.exp (-β * Complex.I)) = u⁻¹ := by
    rw [div_mul_eq_div_div_swap, div_self hc, one_div]
  rw [key]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, smul_eq_mul, Complex.imCLM_apply]

theorem derivAlongReal_argBranch (β : ℝ) {u : ℂ} (hu : u ∈ rotatedSlitPlane β) : derivAlongReal (argBranch β) u = -u.im / ‖u‖ ^ 2 := by
  rw [derivAlongReal, fderiv_argBranch_apply β hu, one_mul, Complex.inv_im, Complex.normSq_eq_norm_sq]

theorem derivAlongImag_argBranch (β : ℝ) {u : ℂ} (hu : u ∈ rotatedSlitPlane β) : derivAlongImag (argBranch β) u = u.re / ‖u‖ ^ 2 := by
  rw [derivAlongImag, fderiv_argBranch_apply β hu, Complex.I_mul_im, Complex.inv_re, Complex.normSq_eq_norm_sq]

end SlitPlaneSeedPullback
end MonopoleEquations
