import MonopoleEquations.GaugeRepresentations.RotationWeightCoordinates
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace WeightCoordinates

theorem groupAction_bifundamentalDoubletFirstRep_apply (g : GaugeAmbientAlgebra 2 2) (v : MatterSpace) (i : BifundamentalIndex ⊕ Fin 2) :
    bifundamentalDoubletFirstRep.groupAction g v i = ∑ j, v j * blockDiagonal (bifundamentalMatrix (g.1 0) (g.1 1) (g.2 0)) (doubletMatrix (g.1 0) (g.2 1)) i j := rfl

theorem groupAction_bifundamentalDoubletFirstRep_inl (g : GaugeAmbientAlgebra 2 2) (v : MatterSpace) (a : Fin 2) (k : Fin 3) :
    bifundamentalDoubletFirstRep.groupAction g v (Sum.inl (a, k)) =
      ∑ b, ∑ l, (complexMulMatrix (g.2 0) a b * conjImMatrix (g.1 1) k l) • (v (Sum.inl (b, l)) * star (g.1 0)) := by
  rw [groupAction_bifundamentalDoubletFirstRep_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [blockDiagonal, bifundamentalMatrix, mul_smul_comm]

theorem groupAction_bifundamentalDoubletFirstRep_inr (g : GaugeAmbientAlgebra 2 2) (v : MatterSpace) (a : Fin 2) :
    bifundamentalDoubletFirstRep.groupAction g v (Sum.inr a) = ∑ b, complexMulMatrix (g.2 1) a b • (v (Sum.inr b) * star (g.1 0)) := by
  rw [groupAction_bifundamentalDoubletFirstRep_apply, Fintype.sum_sum_type]
  simp [blockDiagonal, doubletMatrix, mul_smul_comm]

def signedUnitRow (t : Bool) : Fin 2 → ℂ := ![1 / (Real.sqrt 2 : ℂ), (boolSign t : ℂ) * Complex.I / (Real.sqrt 2 : ℂ)]

def sphericalBasisRow (m : Fin 3) : Fin 3 → ℂ := ![![0, 1, 0],
  ![1 / (Real.sqrt 2 : ℂ), 0, -Complex.I / (Real.sqrt 2 : ℂ)],
  ![1 / (Real.sqrt 2 : ℂ), 0, Complex.I / (Real.sqrt 2 : ℂ)]] m

theorem circleWeightCoord_eq_sum (t : Bool) (y : Fin 2 → ℂ) : circleWeightCoord t y = ∑ a, signedUnitRow t a * y a := by
  simp [circleWeightCoord, signedUnitRow, Fin.sum_univ_two]; ring

theorem rotationWeightCoord_eq_sum (m : Fin 3) (x : Fin 3 → ℂ) : rotationWeightCoord m x = ∑ k, sphericalBasisRow m k * x k := by
  fin_cases m <;> simp [rotationWeightCoord, sphericalBasisRow, Fin.sum_univ_three] <;> ring

theorem complexMulMatrix_exp_mul_I (φ : ℝ) (a b : Fin 2) :
    complexMulMatrix (Complex.exp (φ * Complex.I)) a b = ![![Real.cos φ, -Real.sin φ], ![Real.sin φ, Real.cos φ]] a b := by
  fin_cases a <;> fin_cases b <;> simp [complexMulMatrix, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem conjImMatrix_quaternionExpJ (β : ℝ) (k l : Fin 3) :
    conjImMatrix (quaternionExpJ β) k l = ![![Real.cos (2 * β), 0, Real.sin (2 * β)], ![0, 1, 0],
      ![-Real.sin (2 * β), 0, Real.cos (2 * β)]] k l := by
  have h := Real.sin_sq_add_cos_sq β
  rw [Real.cos_two_mul, Real.sin_two_mul]
  fin_cases k <;> fin_cases l <;>
    simp [conjImMatrix, quaternionExpJ, imCoords, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    first | ring1 | linear_combination h | linear_combination -h

theorem exp_mul_I_eq_cos_add_sin_mul_I (x : ℝ) : Complex.exp (x * Complex.I) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem signedUnitRow_true_vecMul_complexMulMatrix (φ : ℝ) (b : Fin 2) :
    ∑ a, signedUnitRow true a * (complexMulMatrix (Complex.exp (φ * Complex.I)) a b : ℂ) =
      Complex.exp ((boolSign true * φ : ℝ) * Complex.I) * signedUnitRow true b := by
  rw [show boolSign true * φ = φ by simp [boolSign]]
  simp only [complexMulMatrix_exp_mul_I]; rw [exp_mul_I_eq_cos_add_sin_mul_I]
  generalize Real.cos φ = c; generalize Real.sin φ = s
  fin_cases b <;> simp [signedUnitRow, boolSign, Fin.sum_univ_two] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring1

theorem signedUnitRow_false_vecMul_complexMulMatrix (φ : ℝ) (b : Fin 2) :
    ∑ a, signedUnitRow false a * (complexMulMatrix (Complex.exp (φ * Complex.I)) a b : ℂ) =
      Complex.exp ((boolSign false * φ : ℝ) * Complex.I) * signedUnitRow false b := by
  rw [show boolSign false * φ = -φ by simp [boolSign]]
  simp only [complexMulMatrix_exp_mul_I]; rw [exp_mul_I_eq_cos_add_sin_mul_I, Real.cos_neg, Real.sin_neg]
  generalize Real.cos φ = c; generalize Real.sin φ = s
  fin_cases b <;> simp [signedUnitRow, boolSign, Fin.sum_univ_two] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring1

theorem signedUnitRow_vecMul_complexMulMatrix (t : Bool) (φ : ℝ) (b : Fin 2) :
    ∑ a, signedUnitRow t a * (complexMulMatrix (Complex.exp (φ * Complex.I)) a b : ℂ) =
      Complex.exp ((boolSign t * φ : ℝ) * Complex.I) * signedUnitRow t b := by
  cases t
  · exact signedUnitRow_false_vecMul_complexMulMatrix φ b
  · exact signedUnitRow_true_vecMul_complexMulMatrix φ b

theorem sphericalBasisRow_zero_vecMul_conjImMatrix (β : ℝ) (l : Fin 3) :
    ∑ k, sphericalBasisRow 0 k * (conjImMatrix (quaternionExpJ β) k l : ℂ) = Complex.exp ((rotationWeight 0 * β : ℝ) * Complex.I) * sphericalBasisRow 0 l := by
  simp only [conjImMatrix_quaternionExpJ]
  fin_cases l <;> simp [sphericalBasisRow, rotationWeight, Fin.sum_univ_three]

theorem sphericalBasisRow_one_vecMul_conjImMatrix (β : ℝ) (l : Fin 3) :
    ∑ k, sphericalBasisRow 1 k * (conjImMatrix (quaternionExpJ β) k l : ℂ) = Complex.exp ((rotationWeight 1 * β : ℝ) * Complex.I) * sphericalBasisRow 1 l := by
  rw [show rotationWeight 1 * β = 2 * β by simp [rotationWeight]]
  simp only [conjImMatrix_quaternionExpJ]; rw [exp_mul_I_eq_cos_add_sin_mul_I]
  generalize Real.cos (2 * β) = c; generalize Real.sin (2 * β) = s
  fin_cases l <;> simp [sphericalBasisRow, Fin.sum_univ_three] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring1

theorem sphericalBasisRow_two_vecMul_conjImMatrix (β : ℝ) (l : Fin 3) :
    ∑ k, sphericalBasisRow 2 k * (conjImMatrix (quaternionExpJ β) k l : ℂ) = Complex.exp ((rotationWeight 2 * β : ℝ) * Complex.I) * sphericalBasisRow 2 l := by
  rw [show rotationWeight 2 * β = -(2 * β) by simp [rotationWeight]]
  simp only [conjImMatrix_quaternionExpJ]; rw [exp_mul_I_eq_cos_add_sin_mul_I, Real.cos_neg, Real.sin_neg]
  generalize Real.cos (2 * β) = c; generalize Real.sin (2 * β) = s
  fin_cases l <;> simp [sphericalBasisRow, Fin.sum_univ_three] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring1

theorem sphericalBasisRow_vecMul_conjImMatrix (m : Fin 3) (β : ℝ) (l : Fin 3) :
    ∑ k, sphericalBasisRow m k * (conjImMatrix (quaternionExpJ β) k l : ℂ) = Complex.exp ((rotationWeight m * β : ℝ) * Complex.I) * sphericalBasisRow m l := by
  fin_cases m
  · exact sphericalBasisRow_zero_vecMul_conjImMatrix β l
  · exact sphericalBasisRow_one_vecMul_conjImMatrix β l
  · exact sphericalBasisRow_two_vecMul_conjImMatrix β l

theorem sum_tensor_mul_eq_of_eigenvectors (w : Fin 2 → ℂ) (u : Fin 3 → ℂ) (C : Fin 2 → Fin 2 → ℂ) (A : Fin 3 → Fin 3 → ℂ)
    (lw lu e : ℂ) (X : Fin 2 → Fin 3 → ℂ)
    (hw : ∀ b, ∑ a, w a * C a b = lw * w b) (hu : ∀ l, ∑ k, u k * A k l = lu * u l) :
    ∑ a, w a * ∑ k, u k * ∑ b, ∑ l, C a b * A k l * (e * X b l) =
      lw * lu * e * ∑ a, w a * ∑ k, u k * X a k := by
  have hw0 := hw 0; have hw1 := hw 1; have hu0 := hu 0; have hu1 := hu 1; have hu2 := hu 2
  simp only [Fin.sum_univ_two, Fin.sum_univ_three] at hw0 hw1 hu0 hu1 hu2 ⊢
  linear_combination e * (X 0 0 * ((w 0 * C 0 0 + w 1 * C 1 0) * hu0 + lu * u 0 * hw0) +
    X 0 1 * ((w 0 * C 0 0 + w 1 * C 1 0) * hu1 + lu * u 1 * hw0) +
    X 0 2 * ((w 0 * C 0 0 + w 1 * C 1 0) * hu2 + lu * u 2 * hw0) +
    X 1 0 * ((w 0 * C 0 1 + w 1 * C 1 1) * hu0 + lu * u 0 * hw1) +
    X 1 1 * ((w 0 * C 0 1 + w 1 * C 1 1) * hu1 + lu * u 1 * hw1) +
    X 1 2 * ((w 0 * C 0 1 + w 1 * C 1 1) * hu2 + lu * u 2 * hw1))

theorem sum_mul_eq_of_eigenvector (w : Fin 2 → ℂ) (C : Fin 2 → Fin 2 → ℂ) (lw e : ℂ) (Y : Fin 2 → ℂ)
    (hw : ∀ b, ∑ a, w a * C a b = lw * w b) :
    ∑ a, w a * ∑ b, C a b * (e * Y b) = lw * e * ∑ a, w a * Y a := by
  have hw0 := hw 0; have hw1 := hw 1
  simp only [Fin.sum_univ_two] at hw0 hw1 ⊢
  linear_combination e * (Y 0 * hw0 + Y 1 * hw1)

end WeightCoordinates
end MonopoleEquations
