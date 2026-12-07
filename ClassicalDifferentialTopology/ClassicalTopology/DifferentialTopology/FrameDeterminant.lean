import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.Real.Basic

noncomputable section

open Matrix

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.FrameDeterminant

variable {ι κ V : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [AddCommGroup V] [Module ℝ V]

def matrixOfApplyFamily (G : V →ₗ[ℝ] (κ → ℝ)) (B : κ → V) : Matrix κ κ ℝ := Matrix.of fun k j => G (B j) k

theorem det_sumElim_mul_det_matrixOfApplyFamily (b : Module.Basis (ι ⊕ κ) ℝ V) (G : V →ₗ[ℝ] (κ → ℝ)) (A : ι → V) (hA : ∀ i, G (A i) = 0)
    (B C : κ → V) (hC : LinearIndependent ℝ (Sum.elim A C) ∧ Submodule.span ℝ (Set.range (Sum.elim A C)) = ⊤) :
    b.det (Sum.elim A B) * (matrixOfApplyFamily G C).det = b.det (Sum.elim A C) * (matrixOfApplyFamily G B).det := by
  let e : Module.Basis (ι ⊕ κ) ℝ V := Module.Basis.mk hC.1 (by rw [hC.2])
  have he : ⇑e = Sum.elim A C := Module.Basis.coe_mk _ _
  have hfac : ∀ F : ι ⊕ κ → V, b.det F = b.det e * e.det F := fun F => by
    have h := congrArg (fun (g : V [⋀^(ι ⊕ κ)]→ₗ[ℝ] ℝ) => g F) (b.det.eq_smul_basis_det e)
    simpa only [AlternatingMap.smul_apply, smul_eq_mul] using h
  have heAC : e.det (Sum.elim A C) = 1 := by rw [← he, Module.Basis.det_self]
  let Y : Matrix κ κ ℝ := Matrix.of fun k j => e.repr (B j) (Sum.inr k)
  have hM : e.toMatrix (Sum.elim A B) = Matrix.fromBlocks 1 (Matrix.of fun i j => e.repr (B j) (Sum.inl i)) 0 Y := by
    ext p q
    rw [Module.Basis.toMatrix_apply]
    rcases p with i | k <;> rcases q with i' | j
    · simp only [Sum.elim_inl, Matrix.fromBlocks_apply₁₁]
      rw [show A i' = e (Sum.inl i') by rw [he, Sum.elim_inl], e.repr_self]
      simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
    · simp [Matrix.fromBlocks_apply₁₂]
    · simp only [Sum.elim_inl, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      rw [show A i' = e (Sum.inl i') by rw [he, Sum.elim_inl], e.repr_self]
      simp
    · simp [Matrix.fromBlocks_apply₂₂, Y]
  have hdetAB : e.det (Sum.elim A B) = Y.det := by
    rw [Module.Basis.det_apply, hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  have hGB : matrixOfApplyFamily G B = matrixOfApplyFamily G C * Y := by
    ext k j
    have hBj : B j = ∑ p, e.repr (B j) p • e p := (e.sum_repr (B j)).symm
    simp only [matrixOfApplyFamily, Matrix.of_apply, Matrix.mul_apply]
    conv_lhs => rw [hBj]
    rw [map_sum, Finset.sum_apply, Fintype.sum_sum_type]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, he, Sum.elim_inl, Sum.elim_inr, hA, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add, Y, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k' _ => ?_
    ring
  rw [hfac (Sum.elim A B), hfac (Sum.elim A C), heAC, hdetAB, hGB, Matrix.det_mul]
  ring

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.FrameDeterminant
