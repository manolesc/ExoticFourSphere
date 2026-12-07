import MonopoleEquations.GaugeRepresentations.UnitChargeBlockCriterion
import MonopoleEquations.GaugeRepresentations.QuaternionicUnitaryRepresentations
import MonopoleEquations.GaugeRepresentations.InfinitesimalActionIdentities
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.UnitChargeBlockCriterion
variable {r s : ℕ}

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem rightMatrixAction_blockDiagonal_inl (M : ι → ι → ℍ) (N : κ → κ → ℍ) (v : QuaternionInnerProductSpace (ι ⊕ κ)) (i : ι) :
    QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal M N) v (.inl i) = ∑ j, v (.inl j) * M i j := by
  simp [QuaternionInnerProductSpace.rightMatrixAction_apply, Fintype.sum_sum_type, blockDiagonal]

theorem rightMatrixAction_blockDiagonal_inr (M : ι → ι → ℍ) (N : κ → κ → ℍ) (v : QuaternionInnerProductSpace (ι ⊕ κ)) (i : κ) :
    QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal M N) v (.inr i) = ∑ j, v (.inr j) * N i j := by
  simp [QuaternionInnerProductSpace.rightMatrixAction_apply, Fintype.sum_sum_type, blockDiagonal]

theorem projInl_apply_inl (v : QuaternionInnerProductSpace (ι ⊕ κ)) (i : ι) : QuaternionInnerProductSpace.projInl v (.inl i) = v (.inl i) := by
  simp [QuaternionInnerProductSpace.projInl, rightMatrixAction_blockDiagonal_inl]
theorem projInl_apply_inr (v : QuaternionInnerProductSpace (ι ⊕ κ)) (i : κ) : QuaternionInnerProductSpace.projInl v (.inr i) = 0 := by
  simp [QuaternionInnerProductSpace.projInl, rightMatrixAction_blockDiagonal_inr]
theorem projInr_apply_inl (v : QuaternionInnerProductSpace (ι ⊕ κ)) (i : ι) : QuaternionInnerProductSpace.projInr v (.inl i) = 0 := by
  simp [QuaternionInnerProductSpace.projInr, rightMatrixAction_blockDiagonal_inl]
theorem projInr_inr (v : QuaternionInnerProductSpace (ι ⊕ κ)) (i : κ) : QuaternionInnerProductSpace.projInr v (.inr i) = v (.inr i) := by
  simp [QuaternionInnerProductSpace.projInr, rightMatrixAction_blockDiagonal_inr]

theorem ext_inl_inr {x y : QuaternionInnerProductSpace (ι ⊕ κ)} (h1 : ∀ i, x (.inl i) = y (.inl i))
    (h2 : ∀ i, x (.inr i) = y (.inr i)) : x = y :=
  PiLp.ext fun j => by rcases j with i | i; exacts [h1 i, h2 i]

theorem projInl_add_projInr : (QuaternionInnerProductSpace.projInl + QuaternionInnerProductSpace.projInr : QuaternionInnerProductSpace (ι ⊕ κ) →L[ℝ] _) = 1 := by
  ext1 v; refine ext_inl_inr (fun i => ?_) (fun i => ?_) <;>
    simp [projInl_apply_inl, projInl_apply_inr, projInr_apply_inl, projInr_inr]

theorem idem_symm_commute_of_apply_eq_ite (π : QuaternionInnerProductSpace (ι ⊕ κ) →L[ℝ] QuaternionInnerProductSpace (ι ⊕ κ)) (c₁ c₂ : Prop) [Decidable c₁] [Decidable c₂]
    (h1 : ∀ v i, π v (.inl i) = if c₁ then v (.inl i) else 0)
    (h2 : ∀ v i, π v (.inr i) = if c₂ then v (.inr i) else 0) :
    π * π = π ∧ (∀ v w, ⟪π v, w⟫ = ⟪v, π w⟫) ∧ (∀ a, π * QuaternionInnerProductSpace.leftMul a = QuaternionInnerProductSpace.leftMul a * π) ∧
    ∀ M N, π * QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal M N) = QuaternionInnerProductSpace.rightMatrixAction (blockDiagonal M N) * π := by
  refine ⟨?_, fun v w => ?_, fun a => ?_, fun M N => ?_⟩
  · ext1 v; refine ext_inl_inr (fun i => ?_) (fun i => ?_)
    · simp only [ContinuousLinearMap.mul_apply, h1]; split_ifs <;> simp
    · simp only [ContinuousLinearMap.mul_apply, h2]; split_ifs <;> simp
  · simp only [QuaternionInnerProductSpace.inner_eq_sum, Fintype.sum_sum_type, h1, h2]
    split_ifs <;> simp
  · ext1 v; refine ext_inl_inr (fun i => ?_) (fun i => ?_)
    · simp only [ContinuousLinearMap.mul_apply, h1, QuaternionInnerProductSpace.leftMul_apply]; split_ifs <;> simp
    · simp only [ContinuousLinearMap.mul_apply, h2, QuaternionInnerProductSpace.leftMul_apply]; split_ifs <;> simp
  · ext1 v; refine ext_inl_inr (fun i => ?_) (fun i => ?_)
    · simp only [ContinuousLinearMap.mul_apply, h1, rightMatrixAction_blockDiagonal_inl]; split_ifs <;> simp
    · simp only [ContinuousLinearMap.mul_apply, h2, rightMatrixAction_blockDiagonal_inr]; split_ifs <;> simp

end

theorem sum_mul_bifundamentalMatrix_one_one (z : ℂ) (v : BifundamentalIndex → ℍ) (i : BifundamentalIndex) :
    ∑ j, v j * bifundamentalMatrix 1 1 z i j = z.re • v i + z.im • ∑ b, complexMulMatrix Complex.I i.1 b • v (b, i.2) := by
  obtain ⟨a, k⟩ := i
  simp only [bifundamentalMatrix, conjImMatrix_one, star_one, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_smul,
    zero_smul, mul_smul_comm, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  fin_cases a <;> simp [complexMulMatrix, Fin.sum_univ_two] <;> module

theorem sum_mul_doubletMatrix_one (z : ℂ) (v : Fin 2 → ℍ) (a : Fin 2) :
    ∑ j, v j * doubletMatrix 1 z a j = z.re • v a + z.im • ∑ b, complexMulMatrix Complex.I a b • v b := by
  simp only [doubletMatrix, star_one, mul_smul_comm, mul_one]
  fin_cases a <;> simp [complexMulMatrix, Fin.sum_univ_two] <;> module

theorem sum_mul_trifundamentalHalfMatrix_one (v : Fin 4 → ℍ) (m : Fin 4) : ∑ n, v n * trifundamentalHalfMatrix 1 1 1 m n = v m := by
  simp [trifundamentalHalfMatrix, leftRightMulMatrix_one]

theorem basisVector_inr_apply_inl (b : Fin s) (p : Fin r × Fin 3) : (InfinitesimalGaugeAlgebra.basisVector (.inr b) : InfinitesimalGaugeAlgebra r s) (.inl p) = 0 := by
  simp [InfinitesimalGaugeAlgebra.basisVector, EuclideanSpace.single_apply]
theorem basisVector_inr_apply_inr (b c : Fin s) : (InfinitesimalGaugeAlgebra.basisVector (.inr b) : InfinitesimalGaugeAlgebra r s) (.inr c) = if c = b then 1 else 0 := by
  simp [InfinitesimalGaugeAlgebra.basisVector, EuclideanSpace.single_apply]
theorem spComponent_basisVector_inr_eq_zero (b : Fin s) (a : Fin r) : (InfinitesimalGaugeAlgebra.basisVector (.inr b) : InfinitesimalGaugeAlgebra r s).spComponent a = 0 := by
  ext <;> simp [InfinitesimalGaugeAlgebra.spComponent, basisVector_inr_apply_inl]

theorem imCoords_zero : imCoords 0 = 0 := by funext k; fin_cases k <;> simp [imCoords]
theorem quaternionCoords_zero : quaternionCoords 0 = 0 := by funext k; fin_cases k <;> simp [quaternionCoords]

theorem bifundamentalAction_zero_zero (θ : ℝ) (v : BifundamentalIndex → ℍ) (i : BifundamentalIndex) :
    bifundamentalAction 0 0 θ v i = θ • ∑ b, complexMulMatrix Complex.I i.1 b • v (b, i.2) := by
  simp [bifundamentalAction, imCoords_zero]
theorem doubletAction_zero_eq_smul_sum (θ : ℝ) (v : Fin 2 → ℍ) (a : Fin 2) :
    doubletAction 0 θ v a = θ • ∑ b, complexMulMatrix Complex.I a b • v b := by
  simp [doubletAction]
theorem trifundamentalAction_zero_zero_zero (v : Fin 4 → ℍ) (m : Fin 4) : trifundamentalAction 0 0 0 v m = 0 := by
  simp [trifundamentalAction, quaternionCoords_zero]

end MonopoleEquations.UnitChargeBlockCriterion
