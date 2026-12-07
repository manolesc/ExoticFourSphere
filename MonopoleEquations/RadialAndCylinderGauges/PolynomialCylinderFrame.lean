import MonopoleEquations.RadialAndCylinderGauges.EquationRotationCovariance
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace EquationSymmetryCovariance
open PlanarFieldEquations

theorem polynomialToCylinderFrame_add_pi_mul_I (hA : FrameChangeActionProperties) (e : ℂ → BoundedPolynomialMap) (he : ∀ z, e z = (e (-z)).conjugate (rotationLift (-Real.pi) 1)) (w : ℂ) :
    polynomialToCylinderFrame e (w + Real.pi * Complex.I) = polynomialToCylinderFrame e w := by
  unfold polynomialToCylinderFrame
  have h1 : Complex.exp (w + Real.pi * Complex.I) = -Complex.exp w := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have h2 : (w + Real.pi * Complex.I).im = w.im + Real.pi := by simp
  rw [h1, h2, he (-Complex.exp w), neg_neg, conjugate_conjugate_rotationLift hA]
  congr 2
  ring

theorem polynomialToCylinderFrame_add_int_mul_pi_mul_I (hA : FrameChangeActionProperties) (e : ℂ → BoundedPolynomialMap) (he : ∀ z, e z = (e (-z)).conjugate (rotationLift (-Real.pi) 1))
    (n : ℤ) : ∀ w : ℂ, polynomialToCylinderFrame e (w + (n : ℂ) * (Real.pi * Complex.I)) = polynomialToCylinderFrame e w := by
  induction n using Int.induction_on with
  | zero => intro w; simp
  | succ i ih =>
    intro w
    have : w + (((i : ℤ) + 1 : ℤ) : ℂ) * (Real.pi * Complex.I) =
        (w + ((i : ℤ) : ℂ) * (Real.pi * Complex.I)) + Real.pi * Complex.I := by push_cast; ring
    rw [this, polynomialToCylinderFrame_add_pi_mul_I hA e he, ih]
  | pred i ih =>
    intro w
    have : w + ((-(i : ℤ) - 1 : ℤ) : ℂ) * (Real.pi * Complex.I) + Real.pi * Complex.I =
        w + ((-(i : ℤ) : ℤ) : ℂ) * (Real.pi * Complex.I) := by push_cast; ring
    rw [← polynomialToCylinderFrame_add_pi_mul_I hA e he, this, ih]

theorem polynomialToCylinderFrame_eq_conjugate (hA : FrameChangeActionProperties) (e : ℂ → BoundedPolynomialMap) (he : ∀ z, e z = (e (-z)).conjugate (rotationLift (-Real.pi) 1)) (w : ℂ) :
    polynomialToCylinderFrame e w = (polynomialToBranchedFrame e (expTwoThirds w)).conjugate (rotationLift (2 / 3 * w.im) 1) := by
  have hx : Complex.exp (Complex.log (expTwoThirds w)) = Complex.exp (2 / 3 * w) :=
    Complex.exp_log (Complex.exp_ne_zero _)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hx
  have harg : Complex.arg (expTwoThirds w) = 2 / 3 * w.im + 2 * Real.pi * n := by
    rw [← Complex.log_im, hn]
    simp
    ring
  have hz : threeHalvesPow (expTwoThirds w) = Complex.exp (w + (n : ℂ) * (Real.pi * Complex.I)) := by
    unfold threeHalvesPow
    rw [Complex.cpow_def_of_ne_zero (show expTwoThirds w ≠ 0 from Complex.exp_ne_zero _), hn]
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
    ring
  unfold polynomialToBranchedFrame
  rw [conjugate_conjugate_rotationLift hA, hz, harg, ← polynomialToCylinderFrame_add_int_mul_pi_mul_I hA e he n w]
  unfold polynomialToCylinderFrame
  congr 2
  simp
  ring

theorem conformalCoordChange_puncturedPlane (h : ConformalCoordChange Set.univ (cylinderMetric 0) Set.univ branchedCoverMetric expTwoThirds (fun w => 2 / 3 * w.im)) :
    ConformalCoordChange Set.univ (cylinderMetric 0) puncturedPlane branchedCoverMetric expTwoThirds (fun w => 2 / 3 * w.im) :=
  { h with
    isSmoothPositiveOn_target := ⟨isOpen_compl_singleton, h.isSmoothPositiveOn_target.contDiffOn_logConformalFactor.mono (Set.subset_univ _), h.isSmoothPositiveOn_target.contDiffOn_firstFiberWarp.mono (Set.subset_univ _),
      h.isSmoothPositiveOn_target.contDiffOn_secondFiberWarp.mono (Set.subset_univ _), fun z _ => h.isSmoothPositiveOn_target.fiberWarps_pos z (Set.mem_univ _)⟩
    mapsTo := fun w _ => by
      simp only [puncturedPlane, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact Complex.exp_ne_zero _ }

theorem norm_deriv_expTwoThirds (w : ℂ) : ‖deriv expTwoThirds w‖ = 2 / 3 * ‖expTwoThirds w‖ := by
  have hd : HasDerivAt expTwoThirds (Complex.exp (2 / 3 * w) * (2 / 3 * 1)) w :=
    ((hasDerivAt_id' w).const_mul (2 / 3 : ℂ)).cexp
  rw [hd.deriv, mul_one, norm_mul, mul_comm]
  have h23 : ‖(2 / 3 : ℂ)‖ = 2 / 3 := by
    rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
  rw [h23]
  rfl

end EquationSymmetryCovariance
end MonopoleEquations
