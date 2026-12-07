import MonopoleEquations.ConnectionsAndCurvature.LocalIsometryOrthogonalMatrix
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace LocalIsometryFrameChange

variable {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']

theorem sum_inner_sum_smul_eq_sum_inner_of_orthonormal {ι : Type} [Fintype ι] [DecidableEq ι] (M : ι → ι → ℝ)
    (hM : ∀ j l, ∑ i, M i j * M i l = if j = l then 1 else 0) (κ : W →L[ℝ] W')
    (hκ : ∀ v w, ⟪κ v, κ w⟫ = ⟪v, w⟫) (w w' : ι → W) :
    ∑ i, ⟪∑ j, M i j • κ (w j), ∑ l, M i l • κ (w' l)⟫ = ∑ j, ⟪w j, w' j⟫ := by
  calc _ = ∑ i, ∑ j, ∑ l, M i j * (M i l * ⟪w j, w' l⟫) := by
          simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hκ,
            RCLike.conj_to_real, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ j, ∑ l, (∑ i, M i j * M i l) * ⟪w j, w' l⟫ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by simp [hM]

theorem norm_apply_eq_of_orthonormal_columns {ι : Type} [Fintype ι] [DecidableEq ι] (M : ι → ι → ℝ)
    (hM : ∀ j l, ∑ i, M i j * M i l = if j = l then 1 else 0) (κ : W →L[ℝ] W')
    (hκ : ∀ v, ‖κ v‖ = ‖v‖) (T : PiLp 2 (fun _ : ι => W) →L[ℝ] PiLp 2 (fun _ : ι => W'))
    (hT : ∀ w i, T w i = ∑ j, M i j • κ (w j)) (w : PiLp 2 (fun _ : ι => W)) :
    ‖T w‖ = ‖w‖ := by
  have hκ' := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) κ).1 hκ
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply]
  simp only [hT]
  exact sum_inner_sum_smul_eq_sum_inner_of_orthonormal M hM κ hκ' (fun j => w j) (fun j => w j)

theorem sum_prod_mul_prod_eq_ite_of_isometry {k : ℕ} {O : RealFourSpace →L[ℝ] RealFourSpace} (hO : ∀ v, ‖O v‖ = ‖v‖) (J L : Fin k → Fin 4) :
    ∑ I : Fin k → Fin 4, (∏ a, O ((EuclideanSpace.single (I a) (1 : ℝ) : RealFourSpace)) (J a)) *
      (∏ a, O ((EuclideanSpace.single (I a) (1 : ℝ) : RealFourSpace)) (L a)) =
      if J = L then 1 else 0 := by
  have h1 : ∀ I : Fin k → Fin 4,
      (∏ a, O ((EuclideanSpace.single (I a) (1 : ℝ) : RealFourSpace)) (J a)) *
        (∏ a, O ((EuclideanSpace.single (I a) (1 : ℝ) : RealFourSpace)) (L a)) =
      ∏ a, (O ((EuclideanSpace.single (I a) (1 : ℝ) : RealFourSpace)) (J a) *
        O ((EuclideanSpace.single (I a) (1 : ℝ) : RealFourSpace)) (L a)) :=
    fun I => Finset.prod_mul_distrib.symm
  simp only [h1]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (t := fun _ => Finset.univ)
    (f := fun a i => O ((EuclideanSpace.single i (1 : ℝ) : RealFourSpace)) (J a) *
      O ((EuclideanSpace.single i (1 : ℝ) : RealFourSpace)) (L a))]
  simp only [rows_orthonormal_of_norm_map hO]
  by_cases hJL : J = L
  · subst hJL; simp
  · obtain ⟨a, ha⟩ := Function.ne_iff.mp hJL
    rw [if_neg hJL]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])

theorem norm_cotangentTensorMap_apply_and_iterated {O : RealFourSpace →L[ℝ] RealFourSpace} {κ : W →L[ℝ] W'} (hO : ∀ v, ‖O v‖ = ‖v‖)
    (hκ : ∀ v, ‖κ v‖ = ‖v‖) : (∀ w, ‖pullbackTensorMap O κ w‖ = ‖w‖) ∧ ∀ k w, ‖iteratedTensorMap k O κ w‖ = ‖w‖ := by
  constructor
  · intro w
    have hT : ∀ (w : CotangentTensor W) (i : Fin 4),
        pullbackTensorMap O κ w i = ∑ j, O ((EuclideanSpace.single i (1 : ℝ) : RealFourSpace)) j • κ (w j) :=
      fun w i => cotangentTensorMap_apply O κ w i
    exact norm_apply_eq_of_orthonormal_columns (ι := Fin 4) (fun i j => O ((EuclideanSpace.single i (1 : ℝ) : RealFourSpace)) j)
      (fun j l => rows_orthonormal_of_norm_map hO j l) κ hκ (pullbackTensorMap O κ) hT w
  · intro k w
    have hT : ∀ (w : CotangentTensorPow k W) (I : Fin k → Fin 4),
        iteratedTensorMap k O κ w I = ∑ J, (∏ a, O ((EuclideanSpace.single (I a) (1 : ℝ) : RealFourSpace)) (J a)) •
          κ (w J) :=
      fun w I => iteratedTensorMap_apply k O κ w I
    exact norm_apply_eq_of_orthonormal_columns (ι := Fin k → Fin 4)
      (fun I J => ∏ a, O ((EuclideanSpace.single (I a) (1 : ℝ) : RealFourSpace)) (J a))
      (fun J L => sum_prod_mul_prod_eq_ite_of_isometry hO J L) κ hκ (iteratedTensorMap k O κ) hT w

theorem cotangentTensorMap_comp_and_iteratedTensorMap_comp (O O' : RealFourSpace →L[ℝ] RealFourSpace) (κ : W' →L[ℝ] W'') (κ' : W →L[ℝ] W') :
    pullbackTensorMap O κ ∘L pullbackTensorMap O' κ' = pullbackTensorMap (O' ∘L O) (κ ∘L κ') ∧
      ∀ k, iteratedTensorMap k O κ ∘L iteratedTensorMap k O' κ' = iteratedTensorMap k (O' ∘L O) (κ ∘L κ') := by
  refine ⟨ContinuousLinearMap.ext fun w => PiLp.ext fun i => ?_, fun k =>
    ContinuousLinearMap.ext fun w => PiLp.ext fun I => ?_⟩
  · simp only [ContinuousLinearMap.comp_apply, cotangentTensorMap_apply, map_sum, map_smul, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [continuousLinearMap_apply_eq_sum_basis O' (O ((EuclideanSpace.single i (1 : ℝ) : RealFourSpace))) l, Finset.sum_smul]
  · simp only [ContinuousLinearMap.comp_apply, iteratedTensorMap_apply, map_sum, map_smul, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [← Finset.prod_mul_distrib]
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (t := fun _ => Finset.univ)
      (f := fun a j => O ((EuclideanSpace.single (I a) (1 : ℝ) : RealFourSpace)) j *
        O' ((EuclideanSpace.single j (1 : ℝ) : RealFourSpace)) (L a))]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [continuousLinearMap_apply_eq_sum_basis O' (O ((EuclideanSpace.single (I a) (1 : ℝ) : RealFourSpace))) (L a)]

end LocalIsometryFrameChange
end MonopoleEquations
