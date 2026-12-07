import MonopoleEquations.GaugeRepresentations.SecondRepSumOfSquaresIdentities
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
open SecondRepSumOfSquares

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
theorem bifundamentalDoubletSecondSumOfSquares : BifundamentalDoubletSecondSumOfSquares := by
  intro R x
  have h1_00 := sum_quaternionMomentMatrix_mul (R (0, 0)) (R (0, 0))
  have h1_01 := sum_quaternionMomentMatrix_mul (R (0, 0)) (R (0, 1))
  have h1_02 := sum_quaternionMomentMatrix_mul (R (0, 0)) (R (0, 2))
  have h1_03 := sum_quaternionMomentMatrix_mul (R (0, 0)) (R (1, 0))
  have h1_04 := sum_quaternionMomentMatrix_mul (R (0, 0)) (R (1, 1))
  have h1_05 := sum_quaternionMomentMatrix_mul (R (0, 0)) (R (1, 2))
  have h1_11 := sum_quaternionMomentMatrix_mul (R (0, 1)) (R (0, 1))
  have h1_12 := sum_quaternionMomentMatrix_mul (R (0, 1)) (R (0, 2))
  have h1_13 := sum_quaternionMomentMatrix_mul (R (0, 1)) (R (1, 0))
  have h1_14 := sum_quaternionMomentMatrix_mul (R (0, 1)) (R (1, 1))
  have h1_15 := sum_quaternionMomentMatrix_mul (R (0, 1)) (R (1, 2))
  have h1_22 := sum_quaternionMomentMatrix_mul (R (0, 2)) (R (0, 2))
  have h1_23 := sum_quaternionMomentMatrix_mul (R (0, 2)) (R (1, 0))
  have h1_24 := sum_quaternionMomentMatrix_mul (R (0, 2)) (R (1, 1))
  have h1_25 := sum_quaternionMomentMatrix_mul (R (0, 2)) (R (1, 2))
  have h1_33 := sum_quaternionMomentMatrix_mul (R (1, 0)) (R (1, 0))
  have h1_34 := sum_quaternionMomentMatrix_mul (R (1, 0)) (R (1, 1))
  have h1_35 := sum_quaternionMomentMatrix_mul (R (1, 0)) (R (1, 2))
  have h1_44 := sum_quaternionMomentMatrix_mul (R (1, 1)) (R (1, 1))
  have h1_45 := sum_quaternionMomentMatrix_mul (R (1, 1)) (R (1, 2))
  have h1_55 := sum_quaternionMomentMatrix_mul (R (1, 2)) (R (1, 2))
  have h2_001 := sum_inner_imaginaryUnits_mul_sq (R (0, 0)) (R (0, 1))
  have h2_002 := sum_inner_imaginaryUnits_mul_sq (R (0, 0)) (R (0, 2))
  have h2_012 := sum_inner_imaginaryUnits_mul_sq (R (0, 1)) (R (0, 2))
  have h2_101 := sum_inner_imaginaryUnits_mul_sq (R (1, 0)) (R (1, 1))
  have h2_102 := sum_inner_imaginaryUnits_mul_sq (R (1, 0)) (R (1, 2))
  have h2_112 := sum_inner_imaginaryUnits_mul_sq (R (1, 1)) (R (1, 2))
  have h0_0 := sum_inner_imaginaryUnits_mul_sq (R (0, 0)) (R (1, 0))
  have h0_1 := sum_inner_imaginaryUnits_mul_sq (R (0, 1)) (R (1, 1))
  have h0_2 := sum_inner_imaginaryUnits_mul_sq (R (0, 2)) (R (1, 2))
  have h3_01 := sum_inner_imaginaryUnits_mul_mul_add (R (0, 0)) (R (0, 1)) (R (1, 0)) (R (1, 1))
  have h3_02 := sum_inner_imaginaryUnits_mul_mul_add (R (0, 0)) (R (0, 2)) (R (1, 0)) (R (1, 2))
  have h3_12 := sum_inner_imaginaryUnits_mul_mul_add (R (0, 1)) (R (0, 2)) (R (1, 1)) (R (1, 2))
  have hx_00 := sum_alternatingSymbol_mul_quaternionMomentMatrix (fun l => R (0, l)) (x 0)
  have hx_01 := sum_alternatingSymbol_mul_quaternionMomentMatrix (fun l => R (0, l)) (x 1)
  have hx_10 := sum_alternatingSymbol_mul_quaternionMomentMatrix (fun l => R (1, l)) (x 0)
  have hx_11 := sum_alternatingSymbol_mul_quaternionMomentMatrix (fun l => R (1, l)) (x 1)
  have h4 := matrixEntriesSqSum_doubletMomentSp_add x
  simp only [matrixEntriesSqSum, vectorEntriesSqSum, bifundamentalMomentFirst, bifundamentalMomentSecond, bifundamentalMomentCircle, doubletMomentSp, doubletMomentCircle, normSqSum, bifundamentalRowNormSq, bifundamentalRowInner, bifundamentalColumnInnerSum, bifundamentalCrossInner, bifundamentalDoubletProduct, Fin.sum_univ_three, Fin.sum_univ_two,
    Fintype.sum_prod_type, Pi.add_apply, Pi.smul_apply, smul_eq_mul, alternatingSymbolThree, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceEq, ↓reduceIte, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, one_mul, neg_mul,
    real_inner_self_eq_norm_sq, inner_imaginaryUnits_mul_swap 0 (R (0, 0)) (R (0, 1)), inner_imaginaryUnits_mul_swap 0 (R (0, 0)) (R (0, 2)), inner_imaginaryUnits_mul_swap 0 (R (0, 1)) (R (0, 2)), inner_imaginaryUnits_mul_swap 0 (R (1, 0)) (R (1, 1)), inner_imaginaryUnits_mul_swap 0 (R (1, 0)) (R (1, 2)), inner_imaginaryUnits_mul_swap 0 (R (1, 1)) (R (1, 2)), inner_imaginaryUnits_mul_swap 1 (R (0, 0)) (R (0, 1)), inner_imaginaryUnits_mul_swap 1 (R (0, 0)) (R (0, 2)), inner_imaginaryUnits_mul_swap 1 (R (0, 1)) (R (0, 2)), inner_imaginaryUnits_mul_swap 1 (R (1, 0)) (R (1, 1)), inner_imaginaryUnits_mul_swap 1 (R (1, 0)) (R (1, 2)), inner_imaginaryUnits_mul_swap 1 (R (1, 1)) (R (1, 2)), inner_imaginaryUnits_mul_swap 2 (R (0, 0)) (R (0, 1)), inner_imaginaryUnits_mul_swap 2 (R (0, 0)) (R (0, 2)), inner_imaginaryUnits_mul_swap 2 (R (0, 1)) (R (0, 2)), inner_imaginaryUnits_mul_swap 2 (R (1, 0)) (R (1, 1)), inner_imaginaryUnits_mul_swap 2 (R (1, 0)) (R (1, 2)), inner_imaginaryUnits_mul_swap 2 (R (1, 1)) (R (1, 2)),
    real_inner_comm (R (0, 0)) (R (0, 1)), real_inner_comm (R (0, 0)) (R (0, 2)), real_inner_comm (R (0, 0)) (R (1, 0)), real_inner_comm (R (0, 0)) (R (1, 1)), real_inner_comm (R (0, 0)) (R (1, 2)), real_inner_comm (R (0, 1)) (R (0, 2)), real_inner_comm (R (0, 1)) (R (1, 0)), real_inner_comm (R (0, 1)) (R (1, 1)), real_inner_comm (R (0, 1)) (R (1, 2)), real_inner_comm (R (0, 2)) (R (1, 0)), real_inner_comm (R (0, 2)) (R (1, 1)), real_inner_comm (R (0, 2)) (R (1, 2)), real_inner_comm (R (1, 0)) (R (1, 1)), real_inner_comm (R (1, 0)) (R (1, 2)), real_inner_comm (R (1, 1)) (R (1, 2))] at h1_00 h1_01 h1_02 h1_03 h1_04 h1_05 h1_11 h1_12 h1_13 h1_14 h1_15 h1_22 h1_23 h1_24 h1_25 h1_33 h1_34 h1_35 h1_44 h1_45 h1_55 h2_001 h2_002 h2_012 h2_101 h2_102 h2_112 h0_0 h0_1 h0_2 h3_01 h3_02 h3_12 hx_00 hx_01 hx_10 hx_11 h4 ⊢
  linear_combination 1 * h1_00 + 2 * h1_01 + 2 * h1_02 + 2 * h1_03 + 2 * h1_04 + 2 * h1_05 + 1 * h1_11 + 2 * h1_12 + 2 * h1_13 + 2 * h1_14 + 2 * h1_15 + 1 * h1_22 + 2 * h1_23 + 2 * h1_24 + 2 * h1_25 + 1 * h1_33 + 2 * h1_34 + 2 * h1_35 + 1 * h1_44 + 2 * h1_45 + 1 * h1_55 + 4 * h2_001 + 4 * h2_002 + 4 * h2_012 + 4 * h2_101 + 4 * h2_102 + 4 * h2_112 + 4 * h0_0 + 4 * h0_1 + 4 * h0_2 + 8 * h3_01 + 8 * h3_02 + 8 * h3_12 + 7 / 12 * hx_00 + 7 / 12 * hx_01 + 7 / 12 * hx_10 + 7 / 12 * hx_11 + 47 / 144 * h4

instance instFactBifundamentalDoubletSecondSumOfSquares : Fact BifundamentalDoubletSecondSumOfSquares := ⟨bifundamentalDoubletSecondSumOfSquares⟩

end MonopoleEquations
