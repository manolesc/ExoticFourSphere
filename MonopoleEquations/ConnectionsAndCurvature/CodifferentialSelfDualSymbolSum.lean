import MonopoleEquations.ConnectionsAndCurvature.CodifferentialSymbolAdjoint
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace SelfDualFormCurvature
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def selfDualComponents (A : Fin 4 → Fin 4 → ℝ) : Fin 3 → ℝ := ![A 0 1 + A 2 3, A 0 2 + A 3 1, A 0 3 + A 1 2]

def antiSelfDualCoords (A : Fin 4 → Fin 4 → ℝ) : Fin 3 → ℝ := ![A 0 1 - A 2 3, A 0 2 - A 3 1, A 0 3 - A 1 2]

theorem WithLp.fst_finset_sum {ι : Type} (s : Finset ι) (f : ι → OrthogonalSum W (SelfDualTensor W)) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := map_sum (orthogonalSumFst W (SelfDualTensor W)) f s
theorem WithLp.snd_finset_sum {ι : Type} (s : Finset ι) (f : ι → OrthogonalSum W (SelfDualTensor W)) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := map_sum (orthogonalSumSnd W (SelfDualTensor W)) f s

theorem sum_codiffSelfDualSymbol_comp_adjoint_of_isSkew (C : Fin 4 → Fin 4 → (W →L[ℝ] W)) (hC : IsSkew C) (f0 : W) (s : SelfDualTensor W) :
    (∑ i, ∑ j, codiffSelfDualSymbol W i (codiffSelfDualSymbolAdjoint W j (WithLp.toLp 2 (C i j f0, (WithLp.toLp 2 fun a => C i j (s a) : SelfDualTensor W)) :
      OrthogonalSum W (SelfDualTensor W)))).fst = (2 : ℝ) • ∑ a, (![C 0 1 + C 2 3, C 0 2 + C 3 1, C 0 3 + C 1 2] a) (s a) ∧
    ∀ f, (∑ i, ∑ j, codiffSelfDualSymbol W i (codiffSelfDualSymbolAdjoint W j (WithLp.toLp 2 (C i j f0, (WithLp.toLp 2 fun a => C i j (s a) : SelfDualTensor W)) :
      OrthogonalSum W (SelfDualTensor W)))).snd f = (-2 : ℝ) • ((![C 0 1 + C 2 3, C 0 2 + C 3 1, C 0 3 + C 1 2] f) f0 +
        ∑ a, ∑ c, imagMulImagImCoeff a c f • (![C 0 1 + C 2 3, C 0 2 + C 3 1, C 0 3 + C 1 2] a) (s c)) := by
  constructor
  · simp only [WithLp.fst_finset_sum, piLp_finset_sum_apply, codiffSelfDualSymbolAdjoint_apply, codiffSelfDualSymbol_fst, codiffSelfDualSymbol_snd]
    simp [Fin.sum_univ_four, Fin.sum_univ_three, imagMulBasisCoeff, basisMulStarBasisImCoeff, imagMulImagImCoeff, hC.one_zero_eq_neg, hC.two_zero_eq_neg, hC.three_zero_eq_neg, hC.two_one_eq_neg, hC.three_one_eq_neg, hC.three_two_eq_neg, hC.zero_zero_eq_zero, hC.one_one_eq_zero, hC.two_two_eq_zero, hC.three_three_eq_zero]
    module
  · intro f
    simp only [WithLp.snd_finset_sum, piLp_finset_sum_apply, codiffSelfDualSymbolAdjoint_apply, codiffSelfDualSymbol_fst, codiffSelfDualSymbol_snd]
    fin_cases f <;> simp [Fin.sum_univ_four, Fin.sum_univ_three, imagMulBasisCoeff, basisMulStarBasisImCoeff, imagMulImagImCoeff, hC.one_zero_eq_neg, hC.two_zero_eq_neg, hC.three_zero_eq_neg, hC.two_one_eq_neg, hC.three_one_eq_neg, hC.three_two_eq_neg, hC.zero_zero_eq_zero, hC.one_one_eq_zero, hC.two_two_eq_zero, hC.three_three_eq_zero] <;> module

set_option maxHeartbeats 1600000 in
theorem sum_codiffSelfDualSymbol_comp_adjoint_of_curvatureSymmetries (r : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (hR : CurvatureSymmetries r) (s : SelfDualTensor W) :
    (∑ i, ∑ j, codiffSelfDualSymbol W i (codiffSelfDualSymbolAdjoint W j (WithLp.toLp 2 (0, (WithLp.toLp 2 fun a =>
      ∑ b, (∑ k, ∑ l, r i j k l / 4 * adBasisMulStarBasisCoeff k l a b) • s b : SelfDualTensor W)) : OrthogonalSum W (SelfDualTensor W)))).fst = 0 ∧
    ∀ f, (∑ i, ∑ j, codiffSelfDualSymbol W i (codiffSelfDualSymbolAdjoint W j (WithLp.toLp 2 (0, (WithLp.toLp 2 fun a =>
      ∑ b, (∑ k, ∑ l, r i j k l / 4 * adBasisMulStarBasisCoeff k l a b) • s b : SelfDualTensor W)) : OrthogonalSum W (SelfDualTensor W)))).snd f =
      (-2 : ℝ) • (∑ c, selfDualComponents (fun k l => selfDualComponents (fun i j => r i j k l) c) f • s c +
        ((∑ j, ∑ i, r i j j i) / 2) • s f) := by
  constructor
  · simp only [WithLp.fst_finset_sum, piLp_finset_sum_apply, codiffSelfDualSymbolAdjoint_apply, codiffSelfDualSymbol_fst, codiffSelfDualSymbol_snd]
    simp [Fin.sum_univ_four, Fin.sum_univ_three, imagMulBasisCoeff, basisMulStarBasisImCoeff, adBasisMulStarBasisCoeff, hR.apply_one_zero_left, hR.apply_one_zero_right, hR.apply_two_zero_left, hR.apply_two_zero_right, hR.apply_three_zero_left, hR.apply_three_zero_right, hR.apply_two_one_left, hR.apply_two_one_right, hR.apply_three_one_left, hR.apply_three_one_right, hR.apply_three_two_left, hR.apply_three_two_right, hR.apply_zero_zero_left, hR.apply_zero_zero_right, hR.apply_one_one_left, hR.apply_one_one_right, hR.two_two_left_eq_zero, hR.two_two_right_eq_zero, hR.three_three_left_eq_zero, hR.three_three_right_eq_zero, hR.pair_swap_zero_two_zero_one, hR.pair_swap_zero_three_zero_one, hR.pair_swap_one_two_zero_one, hR.pair_swap_one_three_zero_one, hR.pair_swap_two_three_zero_one, hR.pair_swap_zero_three_zero_two, hR.pair_swap_one_two_zero_two, hR.pair_swap_one_three_zero_two, hR.pair_swap_two_three_zero_two, hR.pair_swap_one_two_zero_three, hR.pair_swap_one_three_zero_three, hR.pair_swap_two_three_zero_three, hR.pair_swap_one_three_one_two, hR.pair_swap_two_three_one_two, hR.pair_swap_two_three_one_three, hR.zero_three_one_two_eq_cyclic_sub]
    module
  · intro f
    simp only [WithLp.snd_finset_sum, piLp_finset_sum_apply, codiffSelfDualSymbolAdjoint_apply, codiffSelfDualSymbol_fst, codiffSelfDualSymbol_snd]
    fin_cases f <;> simp [Fin.sum_univ_four, Fin.sum_univ_three, imagMulBasisCoeff, basisMulStarBasisImCoeff, adBasisMulStarBasisCoeff, selfDualComponents, hR.apply_one_zero_left, hR.apply_one_zero_right, hR.apply_two_zero_left, hR.apply_two_zero_right, hR.apply_three_zero_left, hR.apply_three_zero_right, hR.apply_two_one_left, hR.apply_two_one_right, hR.apply_three_one_left, hR.apply_three_one_right, hR.apply_three_two_left, hR.apply_three_two_right, hR.apply_zero_zero_left, hR.apply_zero_zero_right, hR.apply_one_one_left, hR.apply_one_one_right, hR.two_two_left_eq_zero, hR.two_two_right_eq_zero, hR.three_three_left_eq_zero, hR.three_three_right_eq_zero, hR.pair_swap_zero_two_zero_one, hR.pair_swap_zero_three_zero_one, hR.pair_swap_one_two_zero_one, hR.pair_swap_one_three_zero_one, hR.pair_swap_two_three_zero_one, hR.pair_swap_zero_three_zero_two, hR.pair_swap_one_two_zero_two, hR.pair_swap_one_three_zero_two, hR.pair_swap_two_three_zero_two, hR.pair_swap_one_two_zero_three, hR.pair_swap_one_three_zero_three, hR.pair_swap_two_three_zero_three, hR.pair_swap_one_three_one_two, hR.pair_swap_two_three_one_two, hR.pair_swap_two_three_one_three, hR.zero_three_one_two_eq_cyclic_sub] <;> module

end SelfDualFormCurvature
end MonopoleEquations
