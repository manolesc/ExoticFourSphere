import MonopoleEquations.RadialAndCylinderGauges.DbarEstimatesAndGauges
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace WeightCoordinates

def boolSign : Bool → ℝ
  | true => 1
  | false => -1

def rotationWeight : Fin 3 → ℝ := ![0, 2, -2]

def quaternionComplexCoord (s : Bool) : ℍ →ₗ[ℝ] ℂ where
  toFun c := if s then ⟨c.imI, -c.imK⟩ else ⟨c.re, c.imJ⟩
  map_add' x y := by cases s <;> apply Complex.ext <;> simp <;> ring
  map_smul' r x := by cases s <;> apply Complex.ext <;> simp

theorem quaternionComplexCoord_true (c : ℍ) : quaternionComplexCoord true c = ⟨c.imI, -c.imK⟩ := rfl
theorem quaternionComplexCoord_false (c : ℍ) : quaternionComplexCoord false c = ⟨c.re, c.imJ⟩ := rfl

theorem quaternionComplexCoord_mul_star_quaternionExpJ (s : Bool) (c : ℍ) (α : ℝ) :
    quaternionComplexCoord s (c * star (quaternionExpJ α)) = Complex.exp ((boolSign s * α : ℝ) * Complex.I) * quaternionComplexCoord s c := by
  cases s
  · rw [show ((boolSign false * α : ℝ) : ℂ) * Complex.I = ((-α : ℝ) : ℂ) * Complex.I by simp [boolSign]]
    apply Complex.ext <;>
      simp only [quaternionComplexCoord_false, quaternionExpJ, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Complex.mul_re,
        Complex.mul_im, Real.cos_neg, Real.sin_neg] <;> simp <;> ring
  · apply Complex.ext <;>
      simp [quaternionComplexCoord_true, boolSign, quaternionExpJ, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem norm_sq_quaternionComplexCoord_add_norm_sq (c : ℍ) : ‖quaternionComplexCoord true c‖ ^ 2 + ‖quaternionComplexCoord false c‖ ^ 2 = ‖c‖ ^ 2 := by
  rw [sq ‖c‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Complex.sq_norm,
    Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, quaternionComplexCoord_true, quaternionComplexCoord_false]
  simp; ring

def circleWeightCoord (t : Bool) (y : Fin 2 → ℂ) : ℂ := (y 0 + (boolSign t : ℂ) * Complex.I * y 1) / (Real.sqrt 2 : ℂ)

def rotationWeightCoord (m : Fin 3) (x : Fin 3 → ℂ) : ℂ :=
  if m = 0 then x 1 else if m = 1 then (x 0 - Complex.I * x 2) / (Real.sqrt 2 : ℂ)
  else (x 0 + Complex.I * x 2) / (Real.sqrt 2 : ℂ)

theorem norm_sq_add_I_mul_div_sqrt_two_add_sub (a b : ℂ) :
    ‖(a + Complex.I * b) / (Real.sqrt 2 : ℂ)‖ ^ 2 + ‖(a - Complex.I * b) / (Real.sqrt 2 : ℂ)‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [div_mul_div_comm, h2]; ring

theorem norm_sq_circleWeightCoord_add_norm_sq (y : Fin 2 → ℂ) : ‖circleWeightCoord true y‖ ^ 2 + ‖circleWeightCoord false y‖ ^ 2 = ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 := by
  have := norm_sq_add_I_mul_div_sqrt_two_add_sub (y 0) (y 1)
  simp only [circleWeightCoord, boolSign]; push_cast
  rw [← this]; congr 3 <;> ring

theorem norm_sq_rotationWeightCoord_sum (x : Fin 3 → ℂ) :
    ‖rotationWeightCoord 0 x‖ ^ 2 + ‖rotationWeightCoord 1 x‖ ^ 2 + ‖rotationWeightCoord 2 x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 := by
  have := norm_sq_add_I_mul_div_sqrt_two_add_sub (x 0) (x 2)
  have h0 : rotationWeightCoord 0 x = x 1 := by simp [rotationWeightCoord]
  have h1 : rotationWeightCoord 1 x = (x 0 - Complex.I * x 2) / (Real.sqrt 2 : ℂ) := by simp [rotationWeightCoord]
  have h2 : rotationWeightCoord 2 x = (x 0 + Complex.I * x 2) / (Real.sqrt 2 : ℂ) := by simp [rotationWeightCoord]
  rw [h0, h1, h2]; linarith

end WeightCoordinates
end MonopoleEquations
