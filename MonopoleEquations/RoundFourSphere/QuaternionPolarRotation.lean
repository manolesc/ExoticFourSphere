import MonopoleEquations.RoundFourSphere.ParallelTransportStatements
open scoped ContDiff Topology Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations.QuaternionPolarRotation
open MonopoleEquations

theorem toQuaternion_leftRightMulCLM_one_eq_mul (p : ℍ) (v : RealFourSpace) : toQuaternion (leftRightMulCLM p 1 v) = p * toQuaternion v := by
  ext <;> simp [toQuaternion, leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem ofQuaternion_toQuaternion (y : RealFourSpace) : ofQuaternion (toQuaternion y) = y := by
  ext i; fin_cases i <;> simp [toQuaternion, ofQuaternion, quaternionCoords]

theorem eq_of_toQuaternion_eq {y z : RealFourSpace} (h : toQuaternion y = toQuaternion z) : y = z := by rw [← ofQuaternion_toQuaternion y, h, ofQuaternion_toQuaternion]

theorem toQuaternion_add (y z : RealFourSpace) : toQuaternion (y + z) = toQuaternion y + toQuaternion z := by ext <;> simp [toQuaternion]
theorem toQuaternion_smul (c : ℝ) (y : RealFourSpace) : toQuaternion (c • y) = c • toQuaternion y := by ext <;> simp [toQuaternion]

theorem norm_toQuaternion (y : RealFourSpace) : ‖toQuaternion y‖ = ‖y‖ := by
  have h1 : ‖toQuaternion y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four]
    simp [toQuaternion, Real.norm_eq_abs, sq_abs]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

theorem toQuaternion_single_zero (t : ℝ) : toQuaternion (EuclideanSpace.single 0 t) = (t : ℍ) := by
  ext <;> simp [toQuaternion]

theorem norm_leftRightMulCLM_one_apply (p : ℍ) (v : RealFourSpace) : ‖leftRightMulCLM p 1 v‖ = ‖p‖ * ‖v‖ := by
  rw [← norm_toQuaternion, toQuaternion_leftRightMulCLM_one_eq_mul, norm_mul, norm_toQuaternion]

theorem mul_star_eq_one_of_norm_eq_one {u : ℍ} (hu : ‖u‖ = 1) : u * star u = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu]; simp

theorem norm_normalize_eq_one_and_leftRightMulCLM_single_norm {y : RealFourSpace} (hy : y ≠ 0) :
    ‖‖y‖⁻¹ • toQuaternion y‖ = 1 ∧ leftRightMulCLM (‖y‖⁻¹ • toQuaternion y) 1 (EuclideanSpace.single 0 ‖y‖) = y := by
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  refine ⟨by rw [norm_smul, norm_inv, norm_norm, norm_toQuaternion, inv_mul_cancel₀ hn], eq_of_toQuaternion_eq ?_⟩
  rw [toQuaternion_leftRightMulCLM_one_eq_mul, toQuaternion_single_zero, Quaternion.mul_coe_eq_smul, smul_smul, mul_inv_cancel₀ hn, one_smul]

theorem leftRightMulCLM_single_zero_eq_smul (h : ℍ) (t : ℝ) :
    leftRightMulCLM h 1 (EuclideanSpace.single 0 t) = t • leftRightMulCLM h 1 (EuclideanSpace.single 0 1) := by
  apply eq_of_toQuaternion_eq
  rw [toQuaternion_smul, toQuaternion_leftRightMulCLM_one_eq_mul, toQuaternion_leftRightMulCLM_one_eq_mul, toQuaternion_single_zero, toQuaternion_single_zero, Quaternion.mul_coe_eq_smul,
    Quaternion.mul_coe_eq_smul, smul_smul, mul_one]

theorem imaginaryUnits_re (b : Fin 3) : (imaginaryUnits b).re = 0 := by fin_cases b <;> simp [imaginaryUnits]

theorem norm_imaginaryUnits (b : Fin 3) : ‖imaginaryUnits b‖ = 1 := by
  have h1 : ‖imaginaryUnits b‖ ^ 2 = 1 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    fin_cases b <;> simp [imaginaryUnits]
  nlinarith [norm_nonneg (imaginaryUnits b), sq_nonneg (‖imaginaryUnits b‖ - 1)]

theorem exp_smul_imaginaryUnits (b : Fin 3) (σ : ℝ) :
    NormedSpace.exp (σ • imaginaryUnits b) = ((Real.cos σ : ℝ) : ℍ) + Real.sin σ • imaginaryUnits b := by
  rw [Quaternion.exp_of_re_eq_zero _ (by simp [imaginaryUnits_re]), norm_smul, norm_imaginaryUnits, mul_one,
    Real.norm_eq_abs, Real.cos_abs, smul_smul]
  congr 2
  rcases le_total 0 σ with hσ | hσ
  · rcases hσ.eq_or_lt with h0 | h0
    · subst h0; simp
    · rw [abs_of_nonneg hσ]; field_simp
  · rcases hσ.eq_or_lt with h0 | h0
    · subst h0; simp
    · rw [abs_of_nonpos hσ, Real.sin_neg]; field_simp; exact mul_div_cancel_right₀ _ h0.ne

theorem norm_exp_smul_imaginaryUnits (b : Fin 3) (σ : ℝ) : ‖NormedSpace.exp (σ • imaginaryUnits b)‖ = 1 := by
  rw [Quaternion.norm_exp]; simp [imaginaryUnits_re]

theorem exp_add_smul_imaginaryUnits (b : Fin 3) (σ τ : ℝ) :
    NormedSpace.exp ((σ + τ) • imaginaryUnits b) = NormedSpace.exp (σ • imaginaryUnits b) * NormedSpace.exp (τ • imaginaryUnits b) := by
  let : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  rw [add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl (imaginaryUnits b)).smul_left σ).smul_right τ)

theorem leftRightMulCLM_mul_exp_smul_imaginaryUnits (h : ℍ) (b : Fin 3) (z : RealFourSpace) (σ : ℝ) :
    leftRightMulCLM (h * NormedSpace.exp (σ • imaginaryUnits b)) 1 z =
      Real.cos σ • leftRightMulCLM h 1 z + Real.sin σ • leftRightMulCLM (h * imaginaryUnits b) 1 z := by
  apply eq_of_toQuaternion_eq
  rw [toQuaternion_add, toQuaternion_smul, toQuaternion_smul, toQuaternion_leftRightMulCLM_one_eq_mul, toQuaternion_leftRightMulCLM_one_eq_mul, toQuaternion_leftRightMulCLM_one_eq_mul, exp_smul_imaginaryUnits, mul_add, add_mul,
    Quaternion.mul_coe_eq_smul, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]

end MonopoleEquations.QuaternionPolarRotation
