import MonopoleEquations.SectionSpacesAndFibreAlgebras.FlatJetNormEstimates
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace FirstOrderIntegralEstimate

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

abbrev basisVector (m : Fin 4) : RealFourSpace := EuclideanSpace.single m 1

theorem eq_sum_smul_basisVector (u : RealFourSpace) : u = ∑ m, u m • basisVector m := by
  have := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr u
  simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using this.symm

theorem clm_apply_eq_sum_smul_basisVector (L : RealFourSpace →L[ℝ] W) (u : RealFourSpace) : L u = ∑ m, u m • L (basisVector m) := by
  conv_lhs => rw [eq_sum_smul_basisVector u]
  simp [map_sum, map_smul]

theorem norm_sum_sq_eq_add_cross_terms (γ : Fin 4 → W →L[ℝ] W')
    (hγ : ∀ i j v w, ⟪γ i v, γ j w⟫ + ⟪γ j v, γ i w⟫ = if i = j then 2 * ⟪v, w⟫ else 0)
    (v : Fin 4 → W) :
    ‖∑ i, γ i (v i)‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 +
      ∑ i, ∑ j, (if i = j then (0 : ℝ) else ⟪γ i (v i), γ j (v j)⟫) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum]
  have h : ∀ i j, ⟪γ i (v i), γ j (v j)⟫ =
      (if i = j then ‖v i‖ ^ 2 else 0) + (if i = j then (0 : ℝ) else ⟪γ i (v i), γ j (v j)⟫) := by
    intro i j
    split_ifs with hij
    · subst hij
      have := hγ i i (v i) (v i)
      rw [if_pos rfl] at this
      rw [add_zero, ← real_inner_self_eq_norm_sq]
      linarith
    · rw [zero_add]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem cross_terms_eq_sum_coords (γ : Fin 4 → W →L[ℝ] W') (L : RealFourSpace →L[ℝ] W) (u : Fin 4 → RealFourSpace) :
    ∑ i, ∑ j, (if i = j then (0 : ℝ) else ⟪γ i (L (u i)), γ j (L (u j))⟫) =
      ∑ i, ∑ j, ∑ m, ∑ n, (if i = j then (0 : ℝ) else
        u i m * u j n * ⟪γ i (L (basisVector m)), γ j (L (basisVector n))⟫) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · simp
  · rw [clm_apply_eq_sum_smul_basisVector L (u i), clm_apply_eq_sum_smul_basisVector L (u j)]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    ring

theorem sum_cross_terms_symmetric_eq_zero (γ : Fin 4 → W →L[ℝ] W')
    (hγ : ∀ i j v w, ⟪γ i v, γ j w⟫ + ⟪γ j v, γ i w⟫ = if i = j then 2 * ⟪v, w⟫ else 0)
    (a : Fin 4 → Fin 4 → ℝ) (v : W) (D : Fin 4 → Fin 4 → W) (hD : ∀ m n, D m n = D n m) :
    ∑ i, ∑ j, ∑ m, ∑ n, (if i = j then (0 : ℝ) else a i m * a j n * ⟪γ i v, γ j (D m n)⟫) = 0 := by
  set F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun i j m n =>
    if i = j then (0 : ℝ) else a i m * a j n * ⟪γ i v, γ j (D m n)⟫ with hF
  have h1 : ∑ i, ∑ j, ∑ m, ∑ n, F i j m n = ∑ i, ∑ j, ∑ m, ∑ n, F j i n m := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have h2 : ∀ i j m n, F j i n m = - F i j m n := by
    intro i j m n
    by_cases h' : i = j
    · subst h'; simp [hF]
    have h : ¬ j = i := fun e => h' e.symm
    simp only [hF, if_neg h, if_neg h']
    · have := hγ i j v (D m n)
      rw [if_neg h'] at this
      rw [hD n m]
      have e : ⟪γ j v, γ i (D m n)⟫ = -⟪γ i v, γ j (D m n)⟫ := by linarith
      rw [e]; ring
  have h3 : ∑ i, ∑ j, ∑ m, ∑ n, F j i n m = -∑ i, ∑ j, ∑ m, ∑ n, F i j m n := by
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => h2 i j m n
  linarith

theorem opNorm_le_sum_norm_basisVector (T : RealFourSpace →L[ℝ] W) : ‖T‖ ≤ ∑ i, ‖T (basisVector i)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => norm_nonneg _) ?_
  intro u
  rw [clm_apply_eq_sum_smul_basisVector T u, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u i) (norm_nonneg _)

end FirstOrderIntegralEstimate
end MonopoleEquations
