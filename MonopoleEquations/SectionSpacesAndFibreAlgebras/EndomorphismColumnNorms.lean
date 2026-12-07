import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraStructure
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace OrthogonalTransitionCocycles
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem endColumnSpace_toContinuousLinearMap_apply (c : EndColumnSpace W) (v : W) :
    EndColumnSpace.toContinuousLinearMap W c v = ∑ i, ⟪stdOrthonormalBasis ℝ W i, v⟫ • c i := by
  simp [EndColumnSpace.toContinuousLinearMap]

theorem endColumnSpace_columns_apply (T : W →L[ℝ] W) (i : Fin (Module.finrank ℝ W)) :
    EndColumnSpace.columns W T i = T (stdOrthonormalBasis ℝ W i) := rfl

theorem endColumnSpace_toContinuousLinearMap_columns (T : W →L[ℝ] W) : EndColumnSpace.toContinuousLinearMap W (EndColumnSpace.columns W T) = T := by
  ext1 v
  rw [endColumnSpace_toContinuousLinearMap_apply]
  simp only [endColumnSpace_columns_apply, ← map_smul, ← map_sum]
  rw [(stdOrthonormalBasis ℝ W).sum_repr' v]

theorem endColumnSpace_columns_toContinuousLinearMap (c : EndColumnSpace W) : EndColumnSpace.columns W (EndColumnSpace.toContinuousLinearMap W c) = c := by
  ext i
  rw [endColumnSpace_columns_apply, endColumnSpace_toContinuousLinearMap_apply]
  rw [Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq, (stdOrthonormalBasis ℝ W).orthonormal.1 i]; simp
  · intro j _ hj
    rw [(stdOrthonormalBasis ℝ W).orthonormal.2 hj]; simp
  · simp

theorem endColumnSpace_norm_columns_sq (T : W →L[ℝ] W) :
    ‖EndColumnSpace.columns W T‖ ^ 2 = ∑ i, ‖T (stdOrthonormalBasis ℝ W i)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; rfl

theorem sum_inner_stdOrthonormalBasis_sq (w : W) : ∑ i, ⟪stdOrthonormalBasis ℝ W i, w⟫ ^ 2 = ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← (stdOrthonormalBasis ℝ W).sum_inner_mul_inner w w]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm w, sq]

theorem norm_columns_conj_of_isometry (κ κ' T : W →L[ℝ] W) (hκ : ∀ v, ‖κ v‖ = ‖v‖) (h1 : κ * κ' = 1) :
    ‖EndColumnSpace.columns W (κ * T * κ')‖ = ‖EndColumnSpace.columns W T‖ := by
  set b := stdOrthonormalBasis ℝ W
  have hin : ∀ u v, ⟪κ u, κ v⟫ = ⟪u, v⟫ := fun u v =>
    LinearIsometry.inner_map_map ⟨κ.toLinearMap, hκ⟩ u v
  have hadj : ∀ u v, ⟪κ' v, u⟫ = ⟪v, κ u⟫ := fun u v => by
    rw [← hin]; congr 1
    show (κ * κ') v = v
    rw [h1]; rfl
  set Ts := ContinuousLinearMap.adjoint T
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), endColumnSpace_norm_columns_sq, endColumnSpace_norm_columns_sq]
  have key : ∀ i, ‖(κ * T * κ') (b i)‖ ^ 2 = ∑ j, ⟪κ (Ts (b j)), b i⟫ ^ 2 := fun i => by
    show ‖κ (T (κ' (b i)))‖ ^ 2 = _
    rw [hκ, ← sum_inner_stdOrthonormalBasis_sq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_comm, hadj, real_inner_comm]
  rw [Finset.sum_congr rfl fun i _ => key i]
  rw [Finset.sum_comm]
  have key2 : ∀ j, ∑ i, ⟪κ (Ts (b j)), b i⟫ ^ 2 = ∑ i, ⟪b j, T (b i)⟫ ^ 2 := fun j => by
    have e1 : ∑ i, ⟪κ (Ts (b j)), b i⟫ ^ 2 = ‖Ts (b j)‖ ^ 2 := by
      rw [← hκ, ← sum_inner_stdOrthonormalBasis_sq]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
    rw [e1, ← sum_inner_stdOrthonormalBasis_sq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  rw [Finset.sum_congr rfl fun j _ => key2 j]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sum_inner_stdOrthonormalBasis_sq]

theorem conjugateBy_apply (κ κ' : W →L[ℝ] W) (c : EndColumnSpace W) :
    EndColumnSpace.conjugateBy κ κ' c = EndColumnSpace.columns W (κ * EndColumnSpace.toContinuousLinearMap W c * κ') := by
  simp [EndColumnSpace.conjugateBy, ContinuousLinearMap.mulLeftRight_apply]

end OrthogonalTransitionCocycles
end MonopoleEquations
