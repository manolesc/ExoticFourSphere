import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace FirstRepSumOfSquares

theorem inner_eq_sum_mul_components (a b : ℍ) : ⟪a, b⟫ = a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
  rw [Quaternion.inner_def]
  simp [Quaternion.re_mul]

theorem norm_sq_eq_sum_sq_components (a : ℍ) : ‖a‖ ^ 2 = a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum_mul_components]
  ring

end FirstRepSumOfSquares
open FirstRepSumOfSquares

theorem bifundamentalDoubletFirstSumOfSquares : BifundamentalDoubletFirstSumOfSquares := by
  intro R x
  simp only [doubletFirstSumOfSquares, matrixEntriesSqSum, vectorEntriesSqSum, normSqSum, bifundamentalMomentFirst, doubletMomentSp, bifundamentalMomentSecond, bifundamentalMomentCircle, doubletMomentCircle, bifundamentalRowNormSq, bifundamentalRowInner, bifundamentalCrossInner, bifundamentalRightMomentCircle, quaternionMomentMatrix,
    Pi.add_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  simp only [alternatingSymbolThree, imaginaryUnits, inner_eq_sum_mul_components, norm_sq_eq_sum_sq_components, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
    quaternionMk_re, quaternionMk_imI, quaternionMk_imJ, quaternionMk_imK, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

instance instFactBifundamentalDoubletFirstSumOfSquares : Fact BifundamentalDoubletFirstSumOfSquares := ⟨bifundamentalDoubletFirstSumOfSquares⟩

end MonopoleEquations
