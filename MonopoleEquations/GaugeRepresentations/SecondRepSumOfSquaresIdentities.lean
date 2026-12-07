import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations.SecondRepSumOfSquares

theorem inner_eq_sum_mul_components (a b : ℍ) : ⟪a, b⟫ = a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
  rw [Quaternion.inner_def]; simp [Quaternion.re_mul]

theorem norm_sq_eq_sum_sq_components (a : ℍ) : ‖a‖ ^ 2 = a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_mul_components]; ring

theorem inner_imaginaryUnits_mul_swap (k : Fin 3) (u v : ℍ) : ⟪imaginaryUnits k * v, u⟫ = -⟪imaginaryUnits k * u, v⟫ := by
  fin_cases k <;> simp [inner_eq_sum_mul_components, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;> ring

theorem sum_quaternionMomentMatrix_mul (a c : ℍ) :
    ∑ k : Fin 3, ∑ j : Fin 3, quaternionMomentMatrix a k j * quaternionMomentMatrix c k j = 4 * ⟪a, c⟫ ^ 2 - ‖a‖ ^ 2 * ‖c‖ ^ 2 := by
  simp [Fin.sum_univ_three, quaternionMomentMatrix, inner_eq_sum_mul_components, norm_sq_eq_sum_sq_components, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

theorem sum_inner_imaginaryUnits_mul_sq (u v : ℍ) : ∑ k : Fin 3, ⟪imaginaryUnits k * u, v⟫ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  simp [Fin.sum_univ_three, inner_eq_sum_mul_components, norm_sq_eq_sum_sq_components, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

theorem sum_inner_imaginaryUnits_mul_mul_add (a b c d : ℍ) :
    ∑ k : Fin 3, (⟪imaginaryUnits k * a, b⟫ * ⟪imaginaryUnits k * c, d⟫ + ⟪imaginaryUnits k * a, c⟫ * ⟪imaginaryUnits k * b, d⟫)
      = ⟪a, c⟫ * ⟪b, d⟫ + ⟪a, b⟫ * ⟪c, d⟫ - 2 * (⟪a, d⟫ * ⟪b, c⟫) := by
  simp [Fin.sum_univ_three, inner_eq_sum_mul_components, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

theorem matrixEntriesSqSum_doubletMomentSp_add (x : Fin 2 → ℍ) : matrixEntriesSqSum (doubletMomentSp x) + 2 * vectorEntriesSqSum (doubletMomentCircle x) = 3 * normSqSum x ^ 2 := by
  simp [matrixEntriesSqSum, vectorEntriesSqSum, doubletMomentSp, doubletMomentCircle, normSqSum, quaternionMomentMatrix, Fin.sum_univ_three, Fin.sum_univ_two, inner_eq_sum_mul_components, norm_sq_eq_sum_sq_components, imaginaryUnits,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

theorem sum_alternatingSymbol_mul_quaternionMomentMatrix (u : Fin 3 → ℍ) (x : ℍ) :
    ∑ k : Fin 3, ∑ m : Fin 3, (2 * ∑ l : Fin 3, ∑ n : Fin 3, alternatingSymbolThree m l n * ⟪imaginaryUnits k * u l, u n⟫) * quaternionMomentMatrix x k m
      = 2 * ‖∑ k : Fin 3, star (u k) * x * imaginaryUnits k‖ ^ 2 - 2 * (∑ k : Fin 3, ‖u k‖ ^ 2) * ‖x‖ ^ 2 := by
  simp [Fin.sum_univ_three, alternatingSymbolThree, quaternionMomentMatrix, inner_eq_sum_mul_components, norm_sq_eq_sum_sq_components, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul]
  ring

end MonopoleEquations.SecondRepSumOfSquares
