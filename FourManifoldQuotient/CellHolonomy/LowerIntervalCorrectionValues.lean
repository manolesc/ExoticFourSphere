import FourManifoldQuotient.CellHolonomy.AngleLiftHolonomy

open Set unitInterval

namespace FourManifoldQuotient
namespace PolarSegmentPaths

theorem floorDivTwoPi_add_int_mul (x : ℝ) (m : ℤ) : floorDivTwoPi (x + m * (2 * Real.pi)) = floorDivTwoPi x + m := by
  unfold floorDivTwoPi
  rw [add_div, mul_div_assoc, div_self (by positivity), mul_one, Int.floor_add_intCast]

theorem polarPoint_add_int_mul_two_pi (r φ ψ φ' ψ' : ℝ) (m n : ℤ) (h1 : φ' = φ + m * (2 * Real.pi))
    (h2 : ψ' = ψ + n * (2 * Real.pi)) : polarPoint r φ' ψ' = polarPoint r φ ψ := by
  subst h1 h2
  unfold polarPoint
  refine Prod.ext ?_ ?_
  · show (r : ℂ) * Complex.exp (↑(φ + m * (2 * Real.pi)) * Complex.I) =
      (r : ℂ) * Complex.exp (φ * Complex.I)
    congr 1
    rw [show (↑(φ + m * (2 * Real.pi)) : ℂ) * Complex.I =
      φ * Complex.I + m * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · show Circle.exp (ψ + n * (2 * Real.pi)) = Circle.exp ψ
    rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

theorem negInvConj_ofReal_mul_exp (r φ : ℝ) (hr : r ≠ 0) :
    negInvConj ((r : ℂ) * Complex.exp (φ * Complex.I)) = ((-1 / r : ℝ) : ℂ) * Complex.exp (φ * Complex.I) := by
  unfold negInvConj
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, show (φ : ℂ) * -Complex.I = -(φ * Complex.I) by ring, Complex.exp_neg]
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have : Complex.exp (φ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  push_cast
  field_simp

theorem re_two_mul_ofReal_mul_exp_sub_one (r φ : ℝ) : (2 * ((r : ℂ) * Complex.exp (φ * Complex.I)) - 1).re =
    2 * (r * Real.cos φ) - 1 := by
  simp

theorem im_two_mul_polar_sub_one (r φ : ℝ) : (2 * ((r : ℂ) * Complex.exp (φ * Complex.I)) - 1).im =
    2 * (r * Real.sin φ) := by
  simp

theorem re_two_mul_negInvConj_polar_add_one (r φ : ℝ) (hr : r ≠ 0) : (2 * negInvConj ((r : ℂ) * Complex.exp (φ * Complex.I)) + 1).re =
    2 * (-1 / r * Real.cos φ) + 1 := by
  rw [negInvConj_ofReal_mul_exp r φ hr]; simp

theorem im_two_mul_negInvConj_polar_add_one (r φ : ℝ) (hr : r ≠ 0) : (2 * negInvConj ((r : ℂ) * Complex.exp (φ * Complex.I)) + 1).im =
    2 * (-1 / r * Real.sin φ) := by
  rw [negInvConj_ofReal_mul_exp r φ hr]; simp

variable {G : Type} [Group G] (α β : G)

theorem lowerIntervalCorrection_eq_one_of_im_neg (w : ℂ) (h : w.im < 0) : lowerIntervalCorrection α β w = 1 := by simp [lowerIntervalCorrection, h]
theorem lowerIntervalCorrection_eq_inv_of_re_lt_neg_one (w : ℂ) (h : w.im = 0) (h' : w.re < -1) : lowerIntervalCorrection α β w = α⁻¹ := by
  simp [lowerIntervalCorrection, h, h']
theorem lowerIntervalCorrection_eq_one_of_re_mem_Ico (w : ℂ) (h : w.im = 0) (h' : -1 ≤ w.re) (h'' : w.re < 1) : lowerIntervalCorrection α β w = 1 := by
  simp [lowerIntervalCorrection, h, h'', not_lt.2 h']
theorem lowerIntervalCorrection_eq_of_one_le_re (w : ℂ) (h : w.im = 0) (h' : 1 ≤ w.re) : lowerIntervalCorrection α β w = β := by
  simp [lowerIntervalCorrection, h, not_lt.2 h', not_lt.2 (show -1 ≤ w.re by linarith)]

theorem polarPoint_third_mem_midRegionProdCircle (φ ψ : ℝ) : polarPoint (1 / 3) φ ψ ∈ midRegionProdCircle := ofReal_mul_exp_mem_midAnnularRegion _ _ (by norm_num) (by norm_num) (Or.inl (Or.inl rfl))
theorem polarPoint_three_mem_midRegionProdCircle (φ ψ : ℝ) : polarPoint 3 φ ψ ∈ midRegionProdCircle := ofReal_mul_exp_mem_midAnnularRegion _ _ (by norm_num) (by norm_num) (Or.inl (Or.inr rfl))

noncomputable def innerPointAnglePi : ↥midRegionProdCircle := ⟨polarPoint (1 / 3) Real.pi 0, polarPoint_third_mem_midRegionProdCircle _ _⟩
noncomputable def innerPointFiberAnglePi : ↥midRegionProdCircle := ⟨polarPoint (1 / 3) 0 Real.pi, polarPoint_third_mem_midRegionProdCircle _ _⟩
noncomputable def innerPointAngleHalfPi : ↥midRegionProdCircle := ⟨polarPoint (1 / 3) (Real.pi / 2) 0, polarPoint_third_mem_midRegionProdCircle _ _⟩
noncomputable def outerPointAngleHalfPi : ↥midRegionProdCircle := ⟨polarPoint 3 (Real.pi / 2) 0, polarPoint_three_mem_midRegionProdCircle _ _⟩
noncomputable def pointRadiusThree : ↥midRegionProdCircle := ⟨polarPoint 3 0 0, polarPoint_three_mem_midRegionProdCircle _ _⟩
noncomputable def pointRadiusThreeNegHalfPi : ↥midRegionProdCircle := ⟨polarPoint 3 (-(Real.pi / 2)) 0, polarPoint_three_mem_midRegionProdCircle _ _⟩
noncomputable def pointRadiusThirdNegHalfPi : ↥midRegionProdCircle := ⟨polarPoint (1 / 3) (-(Real.pi / 2)) 0, polarPoint_third_mem_midRegionProdCircle _ _⟩

theorem lowerIntervalCorrection_sub_one_innerPointAnglePi : lowerIntervalCorrection α β (2 * innerPointAnglePi.1.1 - 1) = α⁻¹ := by
  apply lowerIntervalCorrection_eq_inv_of_re_lt_neg_one
  · show (2 * (((1 / 3 : ℝ) : ℂ) * Complex.exp ((Real.pi : ℝ) * Complex.I)) - 1).im = 0
    rw [im_two_mul_polar_sub_one]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two] <;> norm_num
  · show (2 * (((1 / 3 : ℝ) : ℂ) * Complex.exp ((Real.pi : ℝ) * Complex.I)) - 1).re < -1
    rw [re_two_mul_ofReal_mul_exp_sub_one]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two] <;> norm_num

theorem lowerIntervalCorrection_sub_one_innerPointFiberAnglePi : lowerIntervalCorrection α β (2 * innerPointFiberAnglePi.1.1 - 1) = 1 := by
  apply lowerIntervalCorrection_eq_one_of_re_mem_Ico
  · show (2 * (((1 / 3 : ℝ) : ℂ) * Complex.exp ((0 : ℝ) * Complex.I)) - 1).im = 0
    rw [im_two_mul_polar_sub_one]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two] <;> norm_num
  · show -1 ≤ (2 * (((1 / 3 : ℝ) : ℂ) * Complex.exp ((0 : ℝ) * Complex.I)) - 1).re
    rw [re_two_mul_ofReal_mul_exp_sub_one]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two] <;> norm_num
  · show (2 * (((1 / 3 : ℝ) : ℂ) * Complex.exp ((0 : ℝ) * Complex.I)) - 1).re < 1
    rw [re_two_mul_ofReal_mul_exp_sub_one]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two] <;> norm_num

theorem lowerIntervalCorrection_sub_one_pointRadiusThree : lowerIntervalCorrection α β (2 * pointRadiusThree.1.1 - 1) = β := by
  apply lowerIntervalCorrection_eq_of_one_le_re
  · show (2 * (((3 : ℝ) : ℂ) * Complex.exp ((0 : ℝ) * Complex.I)) - 1).im = 0
    rw [im_two_mul_polar_sub_one]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two] <;> norm_num
  · show 1 ≤ (2 * (((3 : ℝ) : ℂ) * Complex.exp ((0 : ℝ) * Complex.I)) - 1).re
    rw [re_two_mul_ofReal_mul_exp_sub_one]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two] <;> norm_num

theorem lowerIntervalCorrection_sub_one_pointRadiusThreeNegHalfPi : lowerIntervalCorrection α β (2 * pointRadiusThreeNegHalfPi.1.1 - 1) = 1 := by
  apply lowerIntervalCorrection_eq_one_of_im_neg
  show (2 * (((3 : ℝ) : ℂ) * Complex.exp (((-(Real.pi / 2)) : ℝ) * Complex.I)) - 1).im < 0
  rw [im_two_mul_polar_sub_one]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two] <;> norm_num

theorem lowerIntervalCorrection_sub_one_pointRadiusThirdNegHalfPi : lowerIntervalCorrection α β (2 * pointRadiusThirdNegHalfPi.1.1 - 1) = 1 := by
  apply lowerIntervalCorrection_eq_one_of_im_neg
  show (2 * (((1 / 3 : ℝ) : ℂ) * Complex.exp (((-(Real.pi / 2)) : ℝ) * Complex.I)) - 1).im < 0
  rw [im_two_mul_polar_sub_one]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two] <;> norm_num

theorem lowerIntervalCorrection_negInvConj_innerPointAnglePi : lowerIntervalCorrection α β (2 * negInvConj innerPointAnglePi.1.1 + 1) = β := by
  apply lowerIntervalCorrection_eq_of_one_le_re
  · show (2 * negInvConj (((1 / 3 : ℝ) : ℂ) * Complex.exp ((Real.pi : ℝ) * Complex.I)) + 1).im = 0
    rw [im_two_mul_negInvConj_polar_add_one _ _ (by norm_num)]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two] <;> norm_num
  · show 1 ≤ (2 * negInvConj (((1 / 3 : ℝ) : ℂ) * Complex.exp ((Real.pi : ℝ) * Complex.I)) + 1).re
    rw [re_two_mul_negInvConj_polar_add_one _ _ (by norm_num)]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two] <;> norm_num

theorem lowerIntervalCorrection_negInvConj_innerPointFiberAnglePi : lowerIntervalCorrection α β (2 * negInvConj innerPointFiberAnglePi.1.1 + 1) = α⁻¹ := by
  apply lowerIntervalCorrection_eq_inv_of_re_lt_neg_one
  · show (2 * negInvConj (((1 / 3 : ℝ) : ℂ) * Complex.exp ((0 : ℝ) * Complex.I)) + 1).im = 0
    rw [im_two_mul_negInvConj_polar_add_one _ _ (by norm_num)]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two] <;> norm_num
  · show (2 * negInvConj (((1 / 3 : ℝ) : ℂ) * Complex.exp ((0 : ℝ) * Complex.I)) + 1).re < -1
    rw [re_two_mul_negInvConj_polar_add_one _ _ (by norm_num)]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two] <;> norm_num

theorem lowerIntervalCorrection_negInvConj_innerPointAngleHalfPi : lowerIntervalCorrection α β (2 * negInvConj innerPointAngleHalfPi.1.1 + 1) = 1 := by
  apply lowerIntervalCorrection_eq_one_of_im_neg
  show (2 * negInvConj (((1 / 3 : ℝ) : ℂ) * Complex.exp (((Real.pi / 2) : ℝ) * Complex.I)) + 1).im < 0
  rw [im_two_mul_negInvConj_polar_add_one _ _ (by norm_num)]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two] <;> norm_num

theorem lowerIntervalCorrection_negInvConj_outerPointAngleHalfPi : lowerIntervalCorrection α β (2 * negInvConj outerPointAngleHalfPi.1.1 + 1) = 1 := by
  apply lowerIntervalCorrection_eq_one_of_im_neg
  show (2 * negInvConj (((3 : ℝ) : ℂ) * Complex.exp (((Real.pi / 2) : ℝ) * Complex.I)) + 1).im < 0
  rw [im_two_mul_negInvConj_polar_add_one _ _ (by norm_num)]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two] <;> norm_num

theorem lowerIntervalCorrection_negInvConj_pointRadiusThree : lowerIntervalCorrection α β (2 * negInvConj pointRadiusThree.1.1 + 1) = 1 := by
  apply lowerIntervalCorrection_eq_one_of_re_mem_Ico
  · show (2 * negInvConj (((3 : ℝ) : ℂ) * Complex.exp ((0 : ℝ) * Complex.I)) + 1).im = 0
    rw [im_two_mul_negInvConj_polar_add_one _ _ (by norm_num)]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two] <;> norm_num
  · show -1 ≤ (2 * negInvConj (((3 : ℝ) : ℂ) * Complex.exp ((0 : ℝ) * Complex.I)) + 1).re
    rw [re_two_mul_negInvConj_polar_add_one _ _ (by norm_num)]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two] <;> norm_num
  · show (2 * negInvConj (((3 : ℝ) : ℂ) * Complex.exp ((0 : ℝ) * Complex.I)) + 1).re < 1
    rw [re_two_mul_negInvConj_polar_add_one _ _ (by norm_num)]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two] <;> norm_num

end PolarSegmentPaths
end FourManifoldQuotient
