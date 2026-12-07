import Mathlib
import MonopoleEquations.RadialAndCylinderGauges.RemovableSingularities
open scoped ContDiff
noncomputable section
namespace MonopoleEquations
namespace UnitQuaternionLoopExtension

lemma re_deriv_mul_star_eq_zero (c : ℝ → ℂ) (hc : ContDiff ℝ ∞ c) (hn : ∀ θ, ‖c θ‖ = 1) (θ : ℝ) :
    (deriv c θ * star (c θ)).re = 0 := by
  have hd : HasDerivAt c (deriv c θ) θ := ((hc.differentiable (by simp)) θ).hasDerivAt
  have h1 : HasDerivAt (fun t => c t * star (c t)) (deriv c θ * star (c θ) + c θ * star (deriv c θ)) θ :=
    hd.mul hd.star
  have hconst : (fun t => c t * star (c t)) = fun _ => (1 : ℂ) := by
    funext t
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
  rw [hconst] at h1
  have h2 := h1.unique (hasDerivAt_const θ (1 : ℂ))
  have := congrArg Complex.re h2
  simp [Complex.mul_re] at this ⊢
  linarith

lemma deriv_eq_im_mul_I_mul (c : ℝ → ℂ) (hc : ContDiff ℝ ∞ c) (hn : ∀ θ, ‖c θ‖ = 1) (θ : ℝ) :
    deriv c θ = ((deriv c θ * star (c θ)).im : ℂ) * Complex.I * c θ := by
  have h1 : star (c θ) * c θ = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
  have h2 : deriv c θ * star (c θ) = ((deriv c θ * star (c θ)).im : ℂ) * Complex.I := by
    apply Complex.ext
    · simpa using re_deriv_mul_star_eq_zero c hc hn θ
    · simp
  calc deriv c θ = deriv c θ * star (c θ) * c θ := by rw [mul_assoc, h1, mul_one]
    _ = _ := by rw [← h2]

lemma exists_contDiff_periodic_exp_mul_exp_eq (c : ℝ → ℂ) (hc : ContDiff ℝ ∞ c) (hn : ∀ θ, ‖c θ‖ = 1)
    (hp : ∀ θ, c (θ + Real.pi) = c θ) : ∃ (a : ℤ) (ψ : ℝ → ℝ), ContDiff ℝ ∞ ψ ∧
      (∀ θ, ψ (θ + Real.pi) = ψ θ) ∧
      ∀ θ : ℝ, Complex.exp (ψ θ * Complex.I) * Complex.exp (θ * ((2 * (a : ℝ) : ℝ) : ℂ) * Complex.I) = c θ := by
  set f : ℝ → ℝ := fun θ => (deriv c θ * star (c θ)).im with hf
  have hdc : ContDiff ℝ ∞ (deriv c) := (contDiff_infty_iff_deriv.1 hc).2
  have hfs : ContDiff ℝ ∞ f := by
    have := Complex.imCLM.contDiff.comp (hdc.mul (Complex.conjCLE.contDiff.comp hc))
    convert this using 1
    funext x; simp [hf]
  have hfc : Continuous f := hfs.continuous
  set φ : ℝ → ℝ := fun θ => Complex.arg (c 0) + ∫ x in (0 : ℝ)..θ, f x with hφ
  have hφd : ∀ θ, HasDerivAt φ (f θ) θ := fun θ =>
    ((hfc.integral_hasStrictDerivAt 0 θ).hasDerivAt).const_add _
  have hdp : ∀ θ, deriv c (θ + Real.pi) = deriv c θ := by
    intro θ
    have : (fun t => c (t + Real.pi)) = c := funext hp
    rw [← deriv_comp_add_const, this]
  have hfp : ∀ θ, f (θ + Real.pi) = f θ := by intro θ; simp [hf, hdp, hp]
  have hg : ∀ θ, c θ * Complex.exp (-(φ θ : ℂ) * Complex.I) = 1 := by
    have hgd : ∀ θ, HasDerivAt (fun t => c t * Complex.exp (-(φ t : ℂ) * Complex.I)) 0 θ := by
      intro θ
      have hd : HasDerivAt c (deriv c θ) θ := ((hc.differentiable (by simp)) θ).hasDerivAt
      have he := (((hφd θ).ofReal_comp).neg.mul_const Complex.I).cexp
      simp only [Pi.neg_apply] at he
      refine (hd.mul he).congr_deriv ?_
      rw [deriv_eq_im_mul_I_mul c hc hn θ]; simp only [hf]; ring
    have hconst := is_const_of_deriv_eq_zero (fun t => (hgd t).differentiableAt) (fun t => (hgd t).deriv)
    intro θ
    rw [hconst θ 0]
    simp only [hφ, intervalIntegral.integral_same, add_zero]
    have h0 := Complex.norm_mul_exp_arg_mul_I (c 0)
    rw [hn 0, Complex.ofReal_one, one_mul] at h0
    nth_rewrite 1 [← h0]
    rw [← Complex.exp_add]; simp
  have hce : ∀ θ, c θ = Complex.exp ((φ θ : ℂ) * Complex.I) := by
    intro θ
    calc c θ = c θ * Complex.exp (-(φ θ : ℂ) * Complex.I) * Complex.exp ((φ θ : ℂ) * Complex.I) := by
          rw [mul_assoc, ← Complex.exp_add]; simp
      _ = _ := by rw [hg θ, one_mul]
  set K : ℝ := ∫ x in (0 : ℝ)..Real.pi, f x with hK
  have hφp : ∀ θ, φ (θ + Real.pi) = φ θ + K := by
    intro θ
    have h1 := intervalIntegral.integral_interval_sub_left (hfc.intervalIntegrable (μ := MeasureTheory.volume) 0 (θ + Real.pi))
      (hfc.intervalIntegrable (μ := MeasureTheory.volume) 0 θ)
    have h2 := Function.Periodic.intervalIntegral_add_eq (f := f) hfp θ 0
    rw [zero_add] at h2
    simp only [hφ]; linarith
  have hK1 : Complex.exp (K * Complex.I) = 1 := by
    have e1 : Complex.exp ((φ 0 : ℂ) * Complex.I) * Complex.exp (K * Complex.I) =
        Complex.exp ((φ 0 : ℂ) * Complex.I) * 1 := by
      have : Complex.exp ((φ 0 : ℂ) * Complex.I) * Complex.exp (K * Complex.I) = c Real.pi := by
        rw [hce Real.pi, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← hφp 0, zero_add]
      rw [this, mul_one, ← hce 0, ← hp 0, zero_add]
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) e1
  obtain ⟨n, hn'⟩ := Complex.exp_eq_one_iff.1 hK1
  have hKn : K = n * (2 * Real.pi) := by
    have := congrArg Complex.im hn'
    simpa using this
  have hφs : ContDiff ℝ ∞ φ := by
    refine contDiff_infty_iff_deriv.2 ⟨fun θ => (hφd θ).differentiableAt, ?_⟩
    rw [show deriv φ = f from funext fun θ => (hφd θ).deriv]
    exact hfs
  refine ⟨n, fun θ => φ θ - θ * (2 * n), hφs.sub (contDiff_id.mul contDiff_const), ?_, ?_⟩
  · intro θ
    dsimp only
    rw [hφp, hKn]; ring
  · intro θ
    rw [hce θ, ← Complex.exp_add]
    congr 1
    push_cast; ring

end UnitQuaternionLoopExtension
end MonopoleEquations
