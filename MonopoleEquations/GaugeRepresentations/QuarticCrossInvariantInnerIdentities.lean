import MonopoleEquations.GaugeRepresentations.QuaternionMomentMatrixIdentities
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace QuarticCrossInvariantAction

theorem inner_mul_mul_right (x y g : ℍ) : ⟪x * g, y * g⟫ = ‖g‖ ^ 2 * ⟪x, y⟫ := by
  rw [quaternion_norm_sq_eq_coords]; simp [inner_eq_sum_components, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]; ring

theorem inner_mul_mul_left (x y g : ℍ) : ⟪g * x, g * y⟫ = ‖g‖ ^ 2 * ⟪x, y⟫ := by
  rw [quaternion_norm_sq_eq_coords]; simp [inner_eq_sum_components, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]; ring

theorem bifundamentalCrossInner_mul_right (S : BifundamentalIndex → ℍ) (g : ℍ) (m : Fin 3) :
    bifundamentalCrossInner (fun i => S i * g) m = ‖g‖ ^ 2 * bifundamentalCrossInner S m := by
  simp only [bifundamentalCrossInner, inner_mul_mul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem bifundamentalCrossInner_mul_left (S : BifundamentalIndex → ℍ) (g : ℍ) (m : Fin 3) :
    bifundamentalCrossInner (fun i => g * S i) m = ‖g‖ ^ 2 * bifundamentalCrossInner S m := by
  simp only [bifundamentalCrossInner, inner_mul_mul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem bifundamentalCrossInner_complexMulMatrix_sum (z : ℂ) (T : BifundamentalIndex → ℍ) (m : Fin 3) :
    bifundamentalCrossInner (fun i => ∑ b, complexMulMatrix z i.1 b • T (b, i.2)) m = (z.re ^ 2 + z.im ^ 2) * bifundamentalCrossInner T m := by
  simp only [bifundamentalCrossInner, Fin.sum_univ_two, Fin.sum_univ_three, complexMulMatrix, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  simp
  ring

theorem alternatingSymbolThree_conjImMatrix (g : ℍ) (m k' l' : Fin 3) :
    ∑ k, ∑ l, alternatingSymbolThree m k l * (conjImMatrix g k k' * conjImMatrix g l l') =
      (g.re ^ 2 + g.imI ^ 2 + g.imJ ^ 2 + g.imK ^ 2) * ∑ n, conjImMatrix g m n * alternatingSymbolThree n k' l' := by
  fin_cases m <;> fin_cases k' <;> fin_cases l' <;>
    simp [alternatingSymbolThree, conjImMatrix, imCoords, imaginaryUnits, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem bifundamentalCrossInner_conjImMatrix_sum (g : ℍ) (R : BifundamentalIndex → ℍ) (m : Fin 3) :
    bifundamentalCrossInner (fun i => ∑ l, conjImMatrix g i.2 l • R (i.1, l)) m =
      (g.re ^ 2 + g.imI ^ 2 + g.imJ ^ 2 + g.imK ^ 2) * ∑ n, conjImMatrix g m n * bifundamentalCrossInner R n := by
  set B : Fin 3 → Fin 3 → ℝ := fun k l => ⟪R (0, k), R (1, l)⟫ - ⟪R (1, k), R (0, l)⟫ with hB
  have h1 : ∀ k l, ⟪∑ l', conjImMatrix g k l' • R (0, l'), ∑ l'', conjImMatrix g l l'' • R (1, l'')⟫ -
      ⟪∑ l', conjImMatrix g k l' • R (1, l'), ∑ l'', conjImMatrix g l l'' • R (0, l'')⟫ =
      ∑ k', ∑ l', conjImMatrix g k k' * conjImMatrix g l l' * B k' l' := by
    intro k l
    simp only [hB, Fin.sum_univ_three, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    ring
  have h2 : ∀ n, bifundamentalCrossInner R n = ∑ k', ∑ l', alternatingSymbolThree n k' l' * B k' l' := fun n => rfl
  show ∑ k, ∑ l, alternatingSymbolThree m k l * (_ - _) = _
  simp_rw [h1, h2]
  calc ∑ k, ∑ l, alternatingSymbolThree m k l * ∑ k', ∑ l', conjImMatrix g k k' * conjImMatrix g l l' * B k' l'
      = ∑ k', ∑ l', (∑ k, ∑ l, alternatingSymbolThree m k l * (conjImMatrix g k k' * conjImMatrix g l l')) * B k' l' := by
        simp only [Fin.sum_univ_three]; ring
    _ = ∑ k', ∑ l', ((g.re ^ 2 + g.imI ^ 2 + g.imJ ^ 2 + g.imK ^ 2) * ∑ n, conjImMatrix g m n * alternatingSymbolThree n k' l') * B k' l' := by
        simp only [alternatingSymbolThree_conjImMatrix]
    _ = _ := by simp only [Fin.sum_univ_three]; ring

end QuarticCrossInvariantAction
end MonopoleEquations
