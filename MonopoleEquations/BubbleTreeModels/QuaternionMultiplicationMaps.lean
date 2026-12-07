import MonopoleEquations.BubbleTreeModels.BubbleTreeIsomorphism
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeCover
variable {r s : ℕ}

def quaternionOfCoords (y : RealFourSpace) : ℍ := quaternionMk (y 0) (y 1) (y 2) (y 3)

theorem leftRightMulCLM_apply (p q : ℍ) (y : RealFourSpace) (m : Fin 4) :
    leftRightMulCLM p q y m = quaternionCoords (p * quaternionOfCoords y * star q) m := by
  simp [leftRightMulCLM, leftRightMulMatrix, Fin.sum_univ_four]
  fin_cases m <;> simp [quaternionCoords, quaternionBasis, quaternionOfCoords, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;> ring

theorem leftRightMulCLM_one_one : leftRightMulCLM 1 1 = ContinuousLinearMap.id ℝ RealFourSpace := by
  ext1 y; ext1 m
  rw [leftRightMulCLM_apply, star_one, mul_one, one_mul]
  fin_cases m <;> simp [quaternionCoords, quaternionOfCoords]

theorem leftRightMulCLM_one_one_apply (y : RealFourSpace) : leftRightMulCLM 1 1 y = y := by rw [leftRightMulCLM_one_one]; rfl

theorem quaternionOfCoords_leftRightMulCLM (p q : ℍ) (y : RealFourSpace) : quaternionOfCoords (leftRightMulCLM p q y) = p * quaternionOfCoords y * star q := by
  have h := leftRightMulCLM_apply p q y
  ext
  · simpa [quaternionOfCoords, quaternionCoords] using h 0
  · simpa [quaternionOfCoords, quaternionCoords] using h 1
  · simpa [quaternionOfCoords, quaternionCoords] using h 2
  · simpa [quaternionOfCoords, quaternionCoords] using h 3

theorem eq_of_quaternionOfCoords_eq {y y' : RealFourSpace} (h : quaternionOfCoords y = quaternionOfCoords y') : y = y' := by
  ext m
  have h0 := congrArg QuaternionAlgebra.re h; have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h; have h3 := congrArg QuaternionAlgebra.imK h
  simp only [quaternionOfCoords, quaternionMk_re, quaternionMk_imI, quaternionMk_imJ, quaternionMk_imK] at h0 h1 h2 h3
  fin_cases m
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem leftRightMulCLM_one_comp_apply (a b : ℍ) (y : RealFourSpace) : leftRightMulCLM a 1 (leftRightMulCLM b 1 y) = leftRightMulCLM (a * b) 1 y := by
  apply eq_of_quaternionOfCoords_eq
  simp only [quaternionOfCoords_leftRightMulCLM, star_one, mul_one, mul_assoc]

theorem normSq_quaternionOfCoords (y : RealFourSpace) : Quaternion.normSq (quaternionOfCoords y) = ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [Quaternion.normSq_def']
  simp [quaternionOfCoords, Fin.sum_univ_four]

theorem norm_leftRightMulCLM_one_of_norm_eq_one (p : ℍ) (hp : ‖p‖ = 1) (y : RealFourSpace) : ‖leftRightMulCLM p 1 y‖ = ‖y‖ := by
  have h1 : Quaternion.normSq p = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, hp, one_mul]
  have h2 : ‖leftRightMulCLM p 1 y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← normSq_quaternionOfCoords, ← normSq_quaternionOfCoords, quaternionOfCoords_leftRightMulCLM, star_one, mul_one, map_mul, h1, one_mul]
  have := abs_eq_abs.mpr (Or.inl rfl : ‖leftRightMulCLM p 1 y‖ = ‖leftRightMulCLM p 1 y‖ ∨ _)
  nlinarith [norm_nonneg (leftRightMulCLM p 1 y), norm_nonneg y, sq_nonneg (‖leftRightMulCLM p 1 y‖ - ‖y‖),
    sq_nonneg (‖leftRightMulCLM p 1 y‖ + ‖y‖)]

def leftMulLinearIsometry (h : ℍ) (hh : ‖h‖ = 1) : RealFourSpace →ₗᵢ[ℝ] RealFourSpace := ⟨(leftRightMulCLM h 1).toLinearMap, norm_leftRightMulCLM_one_of_norm_eq_one h hh⟩
def leftMulLinearIsometryEquiv (h : ℍ) (hh : ‖h‖ = 1) : RealFourSpace ≃ₗᵢ[ℝ] RealFourSpace := (leftMulLinearIsometry h hh).toLinearIsometryEquiv rfl

theorem leftMulLinearIsometryEquiv_apply (h : ℍ) (hh : ‖h‖ = 1) (y : RealFourSpace) : leftMulLinearIsometryEquiv h hh y = leftRightMulCLM h 1 y := rfl

theorem integral_comp_leftRightMulCLM_one {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (h : ℍ) (hh : ‖h‖ = 1)
    (f : RealFourSpace → W) : ∫ y, f (leftRightMulCLM h 1 y) = ∫ y, f y := by
  have := (leftMulLinearIsometryEquiv h hh).measurePreserving.integral_comp (leftMulLinearIsometryEquiv h hh).toHomeomorph.measurableEmbedding f
  simpa [leftMulLinearIsometryEquiv_apply] using this

theorem leftRightMulCLM_one_ne_zero (h : ℍ) (hh : h ≠ 0) (y : RealFourSpace) (hy : y ≠ 0) : leftRightMulCLM h 1 y ≠ 0 := by
  intro h0
  have := congrArg quaternionOfCoords h0
  rw [quaternionOfCoords_leftRightMulCLM, star_one, mul_one] at this
  have hq : quaternionOfCoords (0 : RealFourSpace) = 0 := by ext <;> simp [quaternionOfCoords]
  rw [hq, mul_eq_zero] at this
  rcases this with h1 | h1
  · exact hh h1
  · exact hy (eq_of_quaternionOfCoords_eq (h1.trans hq.symm))

theorem exp_quaternion_ne_zero (x : ℍ) : NormedSpace.exp x ≠ 0 := by
  intro h
  have := Quaternion.norm_exp x
  rw [h, norm_zero] at this
  have h2 : NormedSpace.exp x.re ≠ 0 := by rw [← Real.exp_eq_exp_ℝ]; exact (Real.exp_pos _).ne'
  exact h2 (norm_eq_zero.mp this.symm)

theorem isRotationRegularAt_of_rotated_deriv_ne_zero (v w : TwoChartConnection r s) (hr : ℍ) (ρ : ℚ) (a : Fin 3) (α : GaugeAlgebraBasisIndex r s)
    (hρ : (EuclideanSpace.single 0 (ρ : ℝ) : RealFourSpace) ≠ 0) (hf : ∀ y, y ≠ 0 → v.framedAntiSelfDualFieldStrength y = w.framedAntiSelfDualFieldStrength (leftRightMulCLM hr 1 y))
    (b : Fin 3) (hb : deriv (fun σ : ℝ => w.framedAntiSelfDualFieldStrength (leftRightMulCLM (hr * NormedSpace.exp (σ • imaginaryUnits b)) 1
      (EuclideanSpace.single 0 (ρ : ℝ))) a α) 0 ≠ 0) : v.IsRotationRegularAt ρ a α := by
  refine ⟨b, ?_⟩
  have : (fun σ : ℝ => v.framedAntiSelfDualFieldStrength (leftRightMulCLM (NormedSpace.exp (σ • imaginaryUnits b)) 1 (EuclideanSpace.single 0 (ρ : ℝ))) a α) =
      (fun σ : ℝ => w.framedAntiSelfDualFieldStrength (leftRightMulCLM (hr * NormedSpace.exp (σ • imaginaryUnits b)) 1 (EuclideanSpace.single 0 (ρ : ℝ))) a α) := by
    funext σ
    rw [hf _ (leftRightMulCLM_one_ne_zero _ (exp_quaternion_ne_zero _) _ hρ), leftRightMulCLM_one_comp_apply]
  rw [this]; exact hb

end BubbleTreeCover
end MonopoleEquations
