import MonopoleEquations.RadialAndCylinderGauges.AdjointActionRotationLift
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace SymmetryGroupAction
open PlanarFieldEquations

open QuaternionStarNorm

theorem torusExp_mem_unitary (y : Fin 4 → ℝ) (θ : ℝ) : torusExp y θ ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [mem_unitary_iff]
  refine ⟨fun a => ?_, fun b => ?_⟩
  · fin_cases a <;> simp [torusExp, norm_quaternionExpJ]
  · fin_cases b <;> simp only [torusExp] <;> simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Fin.mk_one, Matrix.cons_val_one] <;> rw [← Complex.ofReal_mul] <;> exact Complex.norm_exp_ofReal_mul_I _

theorem torusExp_add (y : Fin 4 → ℝ) (θ θ' : ℝ) : torusExp y (θ + θ') = torusExp y θ * torusExp y θ' := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · fin_cases a <;> simp only [torusExp, Prod.fst_mul, Pi.mul_apply] <;> simp [quaternionExpJ_mul, add_mul]
  · fin_cases b <;> simp only [torusExp, Prod.snd_mul, Pi.mul_apply] <;>
      simp [← Complex.exp_add, add_mul]

theorem torusExp_commute_imaginaryUnitGauge (y : Fin 4 → ℝ) (θ : ℝ) : torusExp y θ * imaginaryUnitGauge = imaginaryUnitGauge * torusExp y θ := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · fin_cases a <;> ext <;> simp [torusExp, imaginaryUnitGauge, quaternionExpJ, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  · fin_cases b <;> simp [torusExp, imaginaryUnitGauge]

theorem quaternionExpJ_eq_cos_add_sin (a : ℝ) : quaternionExpJ a = Real.cos a • (1 : ℍ) + Real.sin a • imaginaryUnits 1 := by
  ext <;> simp [quaternionExpJ, imaginaryUnits]

theorem hasDerivAt_quaternionExpJ_mul (c θ : ℝ) : HasDerivAt (fun θ => quaternionExpJ (θ * c)) (c • (imaginaryUnits 1 * quaternionExpJ (θ * c))) θ := by
  have hf : (fun θ : ℝ => quaternionExpJ (θ * c)) = fun θ => Real.cos (θ * c) • (1 : ℍ) + Real.sin (θ * c) • imaginaryUnits 1 :=
    funext fun θ => quaternionExpJ_eq_cos_add_sin _
  rw [hf]
  have h := (((hasDerivAt_mul_const (x := θ) c).cos).smul_const (1 : ℍ)).add
    (((hasDerivAt_mul_const (x := θ) c).sin).smul_const (imaginaryUnits 1))
  refine HasDerivAt.congr_deriv h ?_
  ext <;> simp [quaternionExpJ, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem hasDerivAt_cexp_mul_I (c θ : ℝ) : HasDerivAt (fun θ : ℝ => Complex.exp (θ * c * Complex.I))
    ((c * Complex.I) * Complex.exp (θ * c * Complex.I)) θ := by
  have h := (((hasDerivAt_id θ).ofReal_comp).mul_const ((c : ℂ) * Complex.I)).cexp
  convert h using 1
  · funext x; simp [mul_assoc]
  · simp only [id]; push_cast; ring_nf

theorem hasDerivAt_torusExp (y : Fin 4 → ℝ) (θ : ℝ) :
    HasDerivAt (torusExp y) (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExp y θ) θ := by
  have h1 : HasDerivAt (fun θ => (torusExp y θ).1) ((InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExp y θ).1) θ := by
    rw [hasDerivAt_pi]
    intro a
    fin_cases a
    · show HasDerivAt (fun θ => quaternionExpJ (θ * y 0)) _ θ
      convert hasDerivAt_quaternionExpJ_mul (y 0) θ using 1
      ext <;> simp [torusExp, torusVector, InfinitesimalGaugeAlgebra.toGaugeAlgebra_fst, InfinitesimalGaugeAlgebra.basisVector, EuclideanSpace.single_apply, quaternionExpJ, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    · show HasDerivAt (fun θ => quaternionExpJ (θ * y 1)) _ θ
      convert hasDerivAt_quaternionExpJ_mul (y 1) θ using 1
      ext <;> simp [torusExp, torusVector, InfinitesimalGaugeAlgebra.toGaugeAlgebra_fst, InfinitesimalGaugeAlgebra.basisVector, EuclideanSpace.single_apply, quaternionExpJ, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  have h2 : HasDerivAt (fun θ => (torusExp y θ).2) ((InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExp y θ).2) θ := by
    rw [hasDerivAt_pi]
    intro b
    fin_cases b
    · show HasDerivAt (fun θ : ℝ => Complex.exp (θ * y 2 * Complex.I)) _ θ
      convert hasDerivAt_cexp_mul_I (y 2) θ using 1
      simp only [Prod.snd_mul, Pi.mul_apply, InfinitesimalGaugeAlgebra.toGaugeAlgebra_snd]
      congr 1
      apply Complex.ext <;> simp [torusVector, InfinitesimalGaugeAlgebra.basisVector, EuclideanSpace.single_apply]
    · show HasDerivAt (fun θ : ℝ => Complex.exp (θ * y 3 * Complex.I)) _ θ
      convert hasDerivAt_cexp_mul_I (y 3) θ using 1
      simp only [Prod.snd_mul, Pi.mul_apply, InfinitesimalGaugeAlgebra.toGaugeAlgebra_snd]
      congr 1
      apply Complex.ext <;> simp [torusVector, InfinitesimalGaugeAlgebra.basisVector, EuclideanSpace.single_apply]
  exact h1.prodMk h2

def planeRotationMatrix (α : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![Real.cos α, 0, -Real.sin α, 0], ![0, 1, 0, 0], ![Real.sin α, 0, Real.cos α, 0], ![0, 0, 0, 1]]

theorem leftRightMulMatrix_quaternionExpJ_eq_planeRotation_two_mul (a : ℝ) (j i : Fin 4) :
    leftRightMulMatrix (star (quaternionExpJ (-a))) (star (quaternionExpJ a)) j i = planeRotationMatrix (2 * a) j i := by
  have hs := Real.sin_sq_add_cos_sq a
  fin_cases j <;> fin_cases i <;>
    simp [leftRightMulMatrix, quaternionCoords, quaternionBasis, quaternionExpJ, planeRotationMatrix, Real.cos_two_mul, Real.sin_two_mul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> nlinarith [hs]

theorem leftRightMulMatrix_quaternionExpJ_half_eq_planeRotation (α : ℝ) (j i : Fin 4) :
    leftRightMulMatrix (star (quaternionExpJ (-α / 2))) (star (quaternionExpJ (α / 2))) j i = planeRotationMatrix α j i := by
  rw [neg_div, leftRightMulMatrix_quaternionExpJ_eq_planeRotation_two_mul, show 2 * (α / 2) = α by ring]

theorem fieldSymmetryAction_rotationLift (α : ℝ) (h : GaugeAmbientAlgebra 2 2) (v : FieldSpace) :
    (fieldSymmetryAction (rotationLift α h) v).fst 0 = InfinitesimalGaugeAlgebra.adjointAction h (Real.cos α • v.fst 0 + Real.sin α • v.fst 2) ∧
    (fieldSymmetryAction (rotationLift α h) v).fst 2 = InfinitesimalGaugeAlgebra.adjointAction h (-Real.sin α • v.fst 0 + Real.cos α • v.fst 2) ∧
    (fieldSymmetryAction (rotationLift α h) v).fst 1 = InfinitesimalGaugeAlgebra.adjointAction h (v.fst 1) ∧ (fieldSymmetryAction (rotationLift α h) v).fst 3 = InfinitesimalGaugeAlgebra.adjointAction h (v.fst 3) := by
  simp only [fieldSymmetryAction_fst, cotangentTensorMap_leftRightMulCLM_apply, rotationLift, leftRightMulMatrix_quaternionExpJ_half_eq_planeRotation, Fin.sum_univ_four, map_add, map_smul]
  simp [planeRotationMatrix]

theorem leftRightMulMatrix_star_i_eq_diagonal (j i : Fin 4) : leftRightMulMatrix (star (-imaginaryUnits 0)) (star (imaginaryUnits 0)) j i =
    if j = i then (![-1, -1, 1, 1] i : ℝ) else 0 := by
  fin_cases j <;> fin_cases i <;> simp [leftRightMulMatrix, quaternionCoords, quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem fieldSymmetryAction_reflectionLift (v : FieldSpace) (i : Fin 4) :
    (fieldSymmetryAction reflectionLift v).fst i = (![-1, -1, 1, 1] i : ℝ) • InfinitesimalGaugeAlgebra.adjointAction reflectionLift.2.2 (v.fst i) := by
  rw [fieldSymmetryAction_fst, cotangentTensorMap_leftRightMulCLM_apply]
  simp only [reflectionLift, leftRightMulMatrix_star_i_eq_diagonal, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end SymmetryGroupAction
end MonopoleEquations
