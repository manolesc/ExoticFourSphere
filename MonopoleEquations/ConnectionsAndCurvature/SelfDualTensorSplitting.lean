import MonopoleEquations.ConnectionsAndCurvature.ImaginaryUnitMultiplicationCoefficients
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace TensorSelfDualSplitting
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

structure IsImagUnitMulTable (τ : Fin 3 → Fin 4 → Fin 4 → ℝ) : Prop where
  add_swap_eq_zero : ∀ a i j, τ a i j + τ a j i = 0
  sum_mul_symm_eq : ∀ a b i j, ∑ l, (τ a i l * τ b j l + τ a j l * τ b i l) = if i = j ∧ a = b then 2 else 0
  delta_add_sum_mul_eq : ∀ i j k l, (if i = k ∧ j = l then (1 : ℝ) else 0) + (if j = k ∧ i = l then 1 else 0) +
    ∑ a, (τ a i k * τ a j l + τ a j k * τ a i l) = if i = j ∧ k = l then 2 else 0

def leftMulImagUnitTable : Fin 3 → Fin 4 → Fin 4 → ℝ := fun a i k => (leftMulImagUnitCoeff a i k : ℝ)
def rightMulImagUnitTable : Fin 3 → Fin 4 → Fin 4 → ℝ := fun a i k => (rightMulImagUnitCoeff a i k : ℝ)

theorem isImagUnitMulTable_leftMulImagUnitTable : IsImagUnitMulTable leftMulImagUnitTable where
  add_swap_eq_zero a i j := by simp only [leftMulImagUnitTable]; exact_mod_cast leftMulImagUnitCoeff_add_swap_eq_zero a i j
  sum_mul_symm_eq a b i j := by simp only [leftMulImagUnitTable]; exact_mod_cast sum_leftMulImagUnitCoeff_mul_add_swap a b i j
  delta_add_sum_mul_eq i j k l := by simp only [leftMulImagUnitTable]; exact_mod_cast delta_add_sum_leftMulImagUnitCoeff_mul_add_swap i j k l
theorem isImagUnitMulTable_rightMulImagUnitTable : IsImagUnitMulTable rightMulImagUnitTable where
  add_swap_eq_zero a i j := by simp only [rightMulImagUnitTable]; exact_mod_cast rightMulImagUnitCoeff_add_swap_eq_zero a i j
  sum_mul_symm_eq a b i j := by simp only [rightMulImagUnitTable]; exact_mod_cast sum_rightMulImagUnitCoeff_mul_add_swap a b i j
  delta_add_sum_mul_eq i j k l := by simp only [rightMulImagUnitTable]; exact_mod_cast delta_add_sum_rightMulImagUnitCoeff_mul_add_swap i j k l

variable (W) in
def tensorSplitComponent (τ : Fin 3 → Fin 4 → Fin 4 → ℝ) (i : Fin 4) : CotangentTensor W →L[ℝ] OrthogonalSum W (SelfDualTensor W) :=
  orthogonalSumProd (-piLpProj W i) (piLpCLM fun a => ∑ j, τ a i j • piLpProj W j)
variable (W) in
def tensorSplitComponentAdjoint (τ : Fin 3 → Fin 4 → Fin 4 → ℝ) (i : Fin 4) : OrthogonalSum W (SelfDualTensor W) →L[ℝ] CotangentTensor W :=
  piLpCLM fun j => -(if i = j then orthogonalSumFst W (SelfDualTensor W) else 0) + ∑ a, τ a i j • (piLpProj W a ∘L orthogonalSumSnd W (SelfDualTensor W))

theorem tensorSplitComponent_fst (τ) (i) (v : CotangentTensor W) : (tensorSplitComponent W τ i v).fst = -v i := by simp [tensorSplitComponent]
theorem tensorSplitComponent_snd (τ) (i) (v : CotangentTensor W) (a : Fin 3) : (tensorSplitComponent W τ i v).snd a = ∑ j, τ a i j • v j := by
  simp [tensorSplitComponent]
theorem tensorSplitComponentAdjoint_apply (τ) (i) (b : OrthogonalSum W (SelfDualTensor W)) (j : Fin 4) :
    tensorSplitComponentAdjoint W τ i b j = -(if i = j then b.fst else 0) + ∑ a, τ a i j • b.snd a := by
  by_cases h : i = j <;> simp [tensorSplitComponentAdjoint, h]

theorem codiffSelfDualSymbol_eq_tensorSplitComponent (i : Fin 4) : codiffSelfDualSymbol W i = tensorSplitComponent W leftMulImagUnitTable i := by
  unfold codiffSelfDualSymbol tensorSplitComponent; congr 1; congr 1; funext a
  simp only [imCoords_basis_mul_star_basis, leftMulImagUnitTable, neg_smul, Finset.sum_neg_distrib, neg_neg]
theorem codiffSelfDualSymbolAdjoint_eq_tensorSplitComponentAdjoint (i : Fin 4) : codiffSelfDualSymbolAdjoint W i = tensorSplitComponentAdjoint W leftMulImagUnitTable i := by
  unfold codiffSelfDualSymbolAdjoint tensorSplitComponentAdjoint; simp only [quaternionCoords_imaginaryUnits_mul_quaternionBasis, leftMulImagUnitTable]
theorem codiffAntiSelfDualSymbol_eq_tensorSplitComponent (i : Fin 4) : codiffAntiSelfDualSymbol W i = tensorSplitComponent W rightMulImagUnitTable i := by
  unfold codiffAntiSelfDualSymbol tensorSplitComponent; simp only [imCoords_star_basis_mul_basis, rightMulImagUnitTable]
theorem codiffAntiSelfDualSymbolAdjoint_eq_adjoint (i : Fin 4) : codiffAntiSelfDualSymbolAdjoint W i = tensorSplitComponentAdjoint W rightMulImagUnitTable i := by
  unfold codiffAntiSelfDualSymbolAdjoint tensorSplitComponentAdjoint; simp only [quaternionCoords_basis_mul_imaginaryUnit, rightMulImagUnitTable]

theorem orthogonalSum_ext {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {x y : OrthogonalSum W W'}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective _ (Prod.ext h1 h2)

theorem ite_eq_sum_ite_smul (p : Prop) [Decidable p] (v : CotangentTensor W) (j : Fin 4) :
    (if p then v j else 0) = ∑ l, (if p ∧ j = l then (1 : ℝ) else 0) • v l := by
  by_cases h : p <;> simp [h]
theorem sum_smul_sum_eq_sum_sum_mul_smul {ι κ X : Type} [Fintype ι] [Fintype κ] [AddCommGroup X] [Module ℝ X]
    (c : ι → ℝ) (d : ι → κ → ℝ) (v : κ → X) :
    ∑ a, c a • ∑ l, d a l • v l = ∑ l, (∑ a, c a * d a l) • v l := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]; exact Finset.sum_comm
theorem tensorSplitComponentAdjoint_tensorSplitComponent_apply (τ) (i j : Fin 4) (v : CotangentTensor W) (k : Fin 4) :
    tensorSplitComponentAdjoint W τ i (tensorSplitComponent W τ j v) k = (if i = k then v j else 0) + ∑ l, (∑ a, τ a i k * τ a j l) • v l := by
  rw [tensorSplitComponentAdjoint_apply, tensorSplitComponent_fst]; simp only [tensorSplitComponent_snd, sum_smul_sum_eq_sum_sum_mul_smul]; by_cases h : i = k <;> simp [h]

theorem tensorSplitComponentAdjoint_anticomm {τ} (hτ : IsImagUnitMulTable τ) (i j : Fin 4) (v : CotangentTensor W) :
    tensorSplitComponentAdjoint W τ i (tensorSplitComponent W τ j v) + tensorSplitComponentAdjoint W τ j (tensorSplitComponent W τ i v) = if i = j then (2 : ℝ) • v else 0 := by
  refine PiLp.ext fun k => ?_
  rw [PiLp.add_apply, tensorSplitComponentAdjoint_tensorSplitComponent_apply, tensorSplitComponentAdjoint_tensorSplitComponent_apply, ite_eq_sum_ite_smul, ite_eq_sum_ite_smul]
  have hr : (if i = j then (2 : ℝ) • v else 0) k = ∑ l, (if i = j ∧ k = l then (2 : ℝ) else 0) • v l := by
    by_cases h : i = j <;> simp [h]
  rw [hr, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← add_smul, ← add_smul, ← add_smul, ← hτ.delta_add_sum_mul_eq i j k l, Finset.sum_add_distrib]
  congr 1; ring

theorem tensorSplitComponent_anticomm {τ} (hτ : IsImagUnitMulTable τ) (i j : Fin 4) (w : OrthogonalSum W (SelfDualTensor W)) :
    tensorSplitComponent W τ i (tensorSplitComponentAdjoint W τ j w) + tensorSplitComponent W τ j (tensorSplitComponentAdjoint W τ i w) = if i = j then (2 : ℝ) • w else 0 := by
  have hneg : ∀ a, τ a j i = -τ a i j := fun a => eq_neg_of_add_eq_zero_left (hτ.add_swap_eq_zero a j i)
  apply orthogonalSum_ext
  · rw [WithLp.add_fst, tensorSplitComponent_fst, tensorSplitComponent_fst, tensorSplitComponentAdjoint_apply, tensorSplitComponentAdjoint_apply]
    simp only [hneg, neg_smul, Finset.sum_neg_distrib]
    by_cases h : i = j
    · subst h; simp; module
    · simp [h, Ne.symm h]
  · refine PiLp.ext fun b => ?_
    rw [WithLp.add_snd, PiLp.add_apply, tensorSplitComponent_snd, tensorSplitComponent_snd]
    simp only [tensorSplitComponentAdjoint_apply, smul_add, Finset.sum_add_distrib, smul_neg, sum_smul_sum_eq_sum_sum_mul_smul]
    have hr : (if i = j then (2 : ℝ) • w else 0).snd b =
        ∑ a, (if i = j ∧ b = a then (2 : ℝ) else 0) • w.snd a := by
      by_cases h : i = j <;> simp [h]
    rw [hr]
    simp_rw [← hτ.sum_mul_symm_eq b _ i j, Finset.sum_add_distrib, add_smul, Finset.sum_add_distrib]
    have e1 : ∑ l, τ b i l • (if j = l then w.fst else 0) = τ b i j • w.fst := by simp
    have e2 : ∑ l, τ b j l • (if i = l then w.fst else 0) = τ b j i • w.fst := by simp
    rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, e1, e2, hneg]
    simp only [neg_smul, neg_neg]; abel

theorem inner_tensorSplitComponent_left (τ) (i : Fin 4) (v : CotangentTensor W) (w : OrthogonalSum W (SelfDualTensor W)) : ⟪tensorSplitComponent W τ i v, w⟫ = ⟪v, tensorSplitComponentAdjoint W τ i w⟫ := by
  change ⟪(tensorSplitComponent W τ i v).fst, w.fst⟫ + ⟪(tensorSplitComponent W τ i v).snd, w.snd⟫ = _
  rw [tensorSplitComponent_fst, PiLp.inner_apply, PiLp.inner_apply]
  simp only [tensorSplitComponent_snd, tensorSplitComponentAdjoint_apply, sum_inner, inner_add_right, inner_neg_right, inner_neg_left,
    real_inner_smul_left, real_inner_smul_right, inner_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a j => τ a i j * ⟪v j, w.snd a⟫)]
  congr 1
  have : ∀ j, ⟪v j, if i = j then w.fst else 0⟫ = if i = j then ⟪v j, w.fst⟫ else 0 := by
    intro j; split_ifs <;> simp
  simp [this, Finset.sum_neg_distrib]

end TensorSelfDualSplitting
end MonopoleEquations
