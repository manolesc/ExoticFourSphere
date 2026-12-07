import MonopoleEquations.RadialAndCylinderGauges.BranchedFrameReflection
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace BranchedFramePolynomialLift
open PlanarFieldEquations

def polarRotatedField (e : ℂ → BoundedPolynomialMap) (r θ : ℝ) : BoundedPolynomialMap :=
  (e ((r : ℂ) * Complex.exp (((3 / 2 * θ : ℝ) : ℂ) * Complex.I))).conjugate (rotationLift (θ / 2) 1)

theorem exp_three_halves_mul_add_two_pi (θ : ℝ) : Complex.exp (((3 / 2 * (θ + 2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
    -Complex.exp (((3 / 2 * θ : ℝ) : ℂ) * Complex.I) := by
  have : (((3 / 2 * (θ + 2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      ((3 / 2 * θ : ℝ) : ℂ) * Complex.I + (Real.pi * Complex.I + 2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I]; ring

theorem exp_three_halves_mul_add_four_pi_div_three (θ : ℝ) : Complex.exp (((3 / 2 * (θ + 4 * Real.pi / 3) : ℝ) : ℂ) * Complex.I) =
    Complex.exp (((3 / 2 * θ : ℝ) : ℂ) * Complex.I) := by
  have : (((3 / 2 * (θ + 4 * Real.pi / 3) : ℝ) : ℂ) * Complex.I) =
      ((3 / 2 * θ : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem log_eq_log_norm_add_arg_mul_I (u : ℂ) : Complex.log u = (Real.log ‖u‖ : ℂ) + (Complex.arg u : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]

theorem threeHalvesPow_eq_polar {u : ℂ} (hu : u ≠ 0) :
    threeHalvesPow u = ((‖u‖ ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (((3 / 2 * Complex.arg u : ℝ) : ℂ) * Complex.I) := by
  rw [threeHalvesPow, Complex.cpow_def_of_ne_zero hu, log_eq_log_norm_add_arg_mul_I, Real.rpow_def_of_pos (norm_pos_iff.mpr hu),
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem exists_arg_eq_add_arg_add_int_mul_two_pi {u w : ℂ} {β : ℝ} (hu : u ≠ 0) (hw : w = u * Complex.exp (-(β : ℂ) * Complex.I)) :
    ∃ n : ℤ, Complex.arg u = β + Complex.arg w + n * (2 * Real.pi) := by
  have hn : ‖w‖ = ‖u‖ := by
    rw [hw, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h1 := Complex.norm_mul_exp_arg_mul_I u
  have h2 := Complex.norm_mul_exp_arg_mul_I w
  have hu' : ((‖u‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hu).ne'
  have h3 : Complex.exp (Complex.arg u * Complex.I) = Complex.exp (((β + Complex.arg w : ℝ) : ℂ) * Complex.I) := by
    apply mul_left_cancel₀ hu'
    calc ((‖u‖ : ℝ) : ℂ) * Complex.exp (Complex.arg u * Complex.I) = u := h1
      _ = w * Complex.exp ((β : ℂ) * Complex.I) := by
        rw [hw, mul_assoc, ← Complex.exp_add]; ring_nf; simp
      _ = ((‖u‖ : ℝ) : ℂ) * Complex.exp (((β + Complex.arg w : ℝ) : ℂ) * Complex.I) := by
        conv_lhs => rw [← h2, hn]
        push_cast; rw [add_mul, Complex.exp_add]; ring
  obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.mp h3
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn'
  simp at this
  linarith

section
variable [hA : Fact FrameChangeActionProperties] {R₁ R₂ : ℝ} {e : ℂ → BoundedPolynomialMap}

theorem polarRotatedField_periodic (he : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) (r : ℝ) : Function.Periodic (polarRotatedField e r) (2 * Real.pi) := by
  intro θ
  simp only [polarRotatedField]
  rw [exp_three_halves_mul_add_two_pi, mul_neg, apply_eq_conjugate_apply_neg he (-_), neg_neg, conjugate_rotationLift_conjugate_rotationLift]
  congr 2; ring

theorem polarRotatedField_add_int_mul_two_pi (he : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) (r θ : ℝ) (n : ℤ) :
    polarRotatedField e r (θ + n * (2 * Real.pi)) = polarRotatedField e r θ :=
  (polarRotatedField_periodic he r).int_mul n θ

theorem conjugate_polarRotatedField_rotationLift (r θ : ℝ) : (polarRotatedField e r θ).conjugate (rotationLift (2 * Real.pi / 3) 1) = polarRotatedField e r (θ + 4 * Real.pi / 3) := by
  simp only [polarRotatedField]; rw [exp_three_halves_mul_add_four_pi_div_three, conjugate_rotationLift_conjugate_rotationLift]; congr 2; ring

theorem polynomialToBranchedFrame_eq_polarRotatedField {u : ℂ} (hu : u ≠ 0) : polynomialToBranchedFrame e u = polarRotatedField e (‖u‖ ^ (3 / 2 : ℝ)) (Complex.arg u) := by
  simp only [polynomialToBranchedFrame, polarRotatedField]; rw [threeHalvesPow_eq_polar hu]

theorem polynomialToBranchedFrame_eq_conjugate_of_mem_slitPlane (he : AdmissiblePerturbation R₁ R₂ (-Real.pi) e) (β : ℝ) {u : ℂ}
    (hu : u * Complex.exp (-β * Complex.I) ∈ Complex.slitPlane) :
    polynomialToBranchedFrame e u = (e (Complex.exp (3 / 2 * β * Complex.I) * threeHalvesPow (u * Complex.exp (-β * Complex.I)))).conjugate
      (rotationLift ((β + Complex.arg (u * Complex.exp (-β * Complex.I))) / 2) 1) := by
  set w := u * Complex.exp (-β * Complex.I) with hw
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hu
  have hu0 : u ≠ 0 := by rintro rfl; exact hw0 (by simp [w])
  have hnorm : ‖w‖ = ‖u‖ := by
    rw [hw, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
  obtain ⟨n, hn⟩ := exists_arg_eq_add_arg_add_int_mul_two_pi (β := β) hu0 hw
  rw [polynomialToBranchedFrame_eq_polarRotatedField hu0, hn, polarRotatedField_add_int_mul_two_pi he, threeHalvesPow_eq_polar hw0]
  simp only [polarRotatedField]
  have hX : ((‖u‖ ^ (3 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp (((3 / 2 * (β + Complex.arg w) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (3 / 2 * β * Complex.I) * (((‖w‖ ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (((3 / 2 * Complex.arg w : ℝ) : ℂ) * Complex.I)) := by
    rw [hnorm, mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hX]
end
end BranchedFramePolynomialLift
end MonopoleEquations
