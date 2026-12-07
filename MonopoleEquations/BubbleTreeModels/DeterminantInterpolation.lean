import Mathlib
import MonopoleEquations.BubbleTreeModels.EquivariantMultisection

namespace MonopoleEquations.DeterminantDerivativeIntegral
open Polynomial

theorem coeff_eq_sum_interpolationBasis_coeff_mul_eval (n : ℕ) (v : Fin (n+1) → ℝ) (hv : Function.Injective v) (p : ℝ[X])
    (hp : p.natDegree ≤ n) :
    p.coeff n = ∑ j, (Lagrange.basis Finset.univ v j).coeff n * p.eval (v j) := by
  have hdeg : p.degree < (Finset.univ : Finset (Fin (n+1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hp)
  conv_lhs => rw [Lagrange.eq_interpolate hv.injOn hdeg]
  rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_C_mul, mul_comm]

theorem sum_interpolationBasis_coeff_eq_zero (n : ℕ) (hn : 0 < n) (v : Fin (n+1) → ℝ) (hv : Function.Injective v) :
    ∑ j, (Lagrange.basis Finset.univ v j).coeff n = 0 := by
  rw [← Polynomial.finsetSum_coeff, Lagrange.sum_basis hv.injOn Finset.univ_nonempty,
    Polynomial.coeff_one]
  simp [hn.ne']

theorem det_X_smul_add_one_natDegree_coeff_eval (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.det ((X : ℝ[X]) • M.map C + (1 : Matrix (Fin n) (Fin n) ℝ).map C)).natDegree ≤ n ∧
    (Matrix.det ((X : ℝ[X]) • M.map C + (1 : Matrix (Fin n) (Fin n) ℝ).map C)).coeff n = M.det ∧
    ∀ s : ℝ, (Matrix.det ((X : ℝ[X]) • M.map C + (1 : Matrix (Fin n) (Fin n) ℝ).map C)).eval s =
      (1 + s • M).det := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using Polynomial.natDegree_det_X_add_C_le M 1
  · simpa using Polynomial.coeff_det_X_add_C_card M 1
  · intro s
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext a b
    by_cases h : a = b <;> simp [h] <;> ring

theorem det_eq_sum_interpolationBasis_coeff_mul_det_one_add (n : ℕ) (v : Fin (n+1) → ℝ) (hv : Function.Injective v)
    (A : StandardInnerSpace n →L[ℝ] StandardInnerSpace n) :
    A.det = ∑ j, (Lagrange.basis Finset.univ v j).coeff n * (1 + v j • A).det := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let M := LinearMap.toMatrix b b (A : StandardInnerSpace n →ₗ[ℝ] StandardInnerSpace n)
  obtain ⟨h1, h2, h3⟩ := det_X_smul_add_one_natDegree_coeff_eval n M
  have hA : A.det = M.det := by
    rw [ContinuousLinearMap.det, LinearMap.det_toMatrix]
  have hs : ∀ s : ℝ, (1 + s • A).det = (1 + s • M).det := by
    intro s
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
    congr 1
    simp [M, map_add, map_smul, LinearMap.toMatrix_one]
  rw [hA, ← h2, coeff_eq_sum_interpolationBasis_coeff_mul_eval n v hv _ h1]
  simp only [h3, hs]

end MonopoleEquations.DeterminantDerivativeIntegral
