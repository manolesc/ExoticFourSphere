import MonopoleEquations.ConnectionsAndCurvature.SelfDualConnectionFormCurvature
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace SelfDualFormCurvature
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem codiffSelfDualSymbolAdjoint_apply (i : Fin 4) (v : OrthogonalSum W (SelfDualTensor W)) (j : Fin 4) :
    codiffSelfDualSymbolAdjoint W i v j = -(if i = j then v.fst else 0) + ∑ a, imagMulBasisCoeff a i j • v.snd a := by
  simp only [codiffSelfDualSymbolAdjoint, piLpCLM_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, quaternionCoords_imaginaryUnits_mul_quaternionBasis]
  split_ifs <;> simp

theorem codiffSelfDualSymbol_fst (j : Fin 4) (t : CotangentTensor W) : (codiffSelfDualSymbol W j t).fst = -t j := by simp [codiffSelfDualSymbol]

theorem codiffSelfDualSymbol_snd (j : Fin 4) (t : CotangentTensor W) (a : Fin 3) :
    (codiffSelfDualSymbol W j t).snd a = -∑ l, basisMulStarBasisImCoeff j l a • t l := by
  simp [codiffSelfDualSymbol, imCoords_quaternionBasis_mul_star]

theorem codiffAntiSelfDualSymbolAdjoint_apply (i : Fin 4) (v : OrthogonalSum W (SelfDualTensor W)) (j : Fin 4) :
    codiffAntiSelfDualSymbolAdjoint W i v j = -(if i = j then v.fst else 0) + ∑ a, basisMulImagCoeff i a j • v.snd a := by
  simp only [codiffAntiSelfDualSymbolAdjoint, piLpCLM_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, quaternionCoords_quaternionBasis_mul_imaginaryUnits]
  split_ifs <;> simp

theorem codiffAntiSelfDualSymbol_fst (j : Fin 4) (t : CotangentTensor W) : (codiffAntiSelfDualSymbol W j t).fst = -t j := by simp [codiffAntiSelfDualSymbol]

theorem codiffAntiSelfDualSymbol_snd (i : Fin 4) (t : CotangentTensor W) (a : Fin 3) :
    (codiffAntiSelfDualSymbol W i t).snd a = ∑ j, starBasisMulBasisImCoeff i j a • t j := by
  simp [codiffAntiSelfDualSymbol, imCoords_star_quaternionBasis_mul]

theorem sum_adjoint_comp_codiffSelfDualSymbol_of_isSkew (C : Fin 4 → Fin 4 → (W →L[ℝ] W)) (hC : IsSkew C) (w : CotangentTensor W) (k : Fin 4) :
    (∑ i, ∑ j, codiffSelfDualSymbolAdjoint W i (codiffSelfDualSymbol W j (WithLp.toLp 2 fun m => C i j (w m)))) k =
      (-2 : ℝ) • ∑ c, ∑ l, quaternionCoords (quaternionBasis l * imaginaryUnits c) k •
        (![C 0 1 - C 2 3, C 0 2 - C 3 1, C 0 3 - C 1 2] c) (w l) := by
  simp only [piLp_finset_sum_apply, codiffSelfDualSymbolAdjoint_apply, codiffSelfDualSymbol_fst, codiffSelfDualSymbol_snd]
  fin_cases k <;>
  simp [Fin.sum_univ_four, Fin.sum_univ_three, imagMulBasisCoeff, basisMulStarBasisImCoeff, quaternionCoords_quaternionBasis_mul_imaginaryUnits, basisMulImagCoeff, hC.one_zero_eq_neg, hC.two_zero_eq_neg, hC.three_zero_eq_neg, hC.two_one_eq_neg, hC.three_one_eq_neg, hC.three_two_eq_neg, hC.zero_zero_eq_zero, hC.one_one_eq_zero, hC.two_two_eq_zero, hC.three_three_eq_zero] <;> module

theorem sum_adjoint_comp_codiffSelfDualSymbol_of_curvatureSymmetries (r : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (hR : CurvatureSymmetries r) (w : CotangentTensor W) (k : Fin 4) :
    (∑ i, ∑ j, codiffSelfDualSymbolAdjoint W i (codiffSelfDualSymbol W j (WithLp.toLp 2 fun m => ∑ l, r i j m l • w l))) k =
      (2 : ℝ) • ∑ l, (∑ i, r i k l i) • w l := by
  simp only [piLp_finset_sum_apply, codiffSelfDualSymbolAdjoint_apply, codiffSelfDualSymbol_fst, codiffSelfDualSymbol_snd]
  fin_cases k <;>
  simp [Fin.sum_univ_four, Fin.sum_univ_three, imagMulBasisCoeff, basisMulStarBasisImCoeff, hR.apply_one_zero_left, hR.apply_one_zero_right, hR.apply_two_zero_left, hR.apply_two_zero_right, hR.apply_three_zero_left, hR.apply_three_zero_right, hR.apply_two_one_left, hR.apply_two_one_right, hR.apply_three_one_left, hR.apply_three_one_right, hR.apply_three_two_left, hR.apply_three_two_right, hR.apply_zero_zero_left, hR.apply_zero_zero_right, hR.apply_one_one_left, hR.apply_one_one_right, hR.two_two_left_eq_zero, hR.two_two_right_eq_zero, hR.three_three_left_eq_zero, hR.three_three_right_eq_zero, hR.pair_swap_zero_two_zero_one, hR.pair_swap_zero_three_zero_one, hR.pair_swap_one_two_zero_one, hR.pair_swap_one_three_zero_one, hR.pair_swap_two_three_zero_one, hR.pair_swap_zero_three_zero_two, hR.pair_swap_one_two_zero_two, hR.pair_swap_one_three_zero_two, hR.pair_swap_two_three_zero_two, hR.pair_swap_one_two_zero_three, hR.pair_swap_one_three_zero_three, hR.pair_swap_two_three_zero_three, hR.pair_swap_one_three_one_two, hR.pair_swap_two_three_one_two, hR.pair_swap_two_three_one_three, hR.zero_three_one_two_eq_cyclic_sub] <;> module

end SelfDualFormCurvature
end MonopoleEquations
