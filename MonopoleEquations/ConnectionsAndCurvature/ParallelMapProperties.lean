import MonopoleEquations.ConnectionsAndCurvature.ParallelMapCurvature
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ParallelBundleMap
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem isParallel_orthogonalSum_maps (e : Frame) (U : Set RealFourSpace) (Γ : Connection W) (Γ' : Connection W') :
    IsParallel e U (Γ.orthogonalSum Γ') Γ (fun _ => orthogonalSumFst W W') ∧ IsParallel e U (Γ.orthogonalSum Γ') Γ' (fun _ => orthogonalSumSnd W W') ∧
    IsParallel e U Γ (Γ.orthogonalSum Γ') (fun _ => orthogonalSumProd 1 0) ∧ IsParallel e U Γ' (Γ.orthogonalSum Γ') fun _ => orthogonalSumProd 0 1 := by
  refine ⟨⟨contDiffOn_const, fun x _ i => ?_⟩, ⟨contDiffOn_const, fun x _ i => ?_⟩,
    ⟨contDiffOn_const, fun x _ i => ?_⟩, ⟨contDiffOn_const, fun x _ i => ?_⟩⟩ <;>
    ext v <;> try simp [Connection.orthogonalSum]
  all_goals (rw [WithLp.ext_iff]; refine Prod.ext ?_ ?_ <;> simp)

theorem isParallel_trace_transpose_antisymmetrize (e : Frame) (U : Set RealFourSpace) (Γ : Connection W) :
    IsParallel e U ((Γ.cotangentTensor e).cotangentTensor e) Γ (fun _ => ∑ i, cotangentTensorEntry W i i) ∧
    IsParallel e U ((Γ.cotangentTensor e).cotangentTensor e) ((Γ.cotangentTensor e).cotangentTensor e) (fun _ => piLpCLM fun i => piLpCLM fun j => cotangentTensorEntry W j i) ∧
    IsParallel e U ((Γ.cotangentTensor e).cotangentTensor e) ((Γ.cotangentTensor e).cotangentTensor e) fun _ => antisymmetrize W := by
  refine ⟨⟨contDiffOn_const, fun x _ i => ?_⟩, ⟨contDiffOn_const, fun x _ i => ?_⟩,
    ⟨contDiffOn_const, fun x _ i => ?_⟩⟩
  · ext B
    simp [Connection.cotangentTensor_apply, map_sum, Finset.sum_sub_distrib]
    have hz : ∑ j, ∑ k, e.connectionCoeff i j k x • B k j = -∑ j, ∑ k, e.connectionCoeff i j k x • B j k := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Frame.connectionCoeff_swap_right e i y z x, neg_smul]
    rw [hz]; abel
  · ext B a b
    simp [Connection.cotangentTensor_apply]
    abel
  · ext B a b
    simp [Connection.cotangentTensor_apply]
    simp only [smul_sub, Finset.sum_sub_distrib]; abel

end ParallelBundleMap

theorem parallelMapProperties_of_curvatureIdentities [Fact CurvatureIdentities] : ParallelMapProperties where
  covariantDerivAlong_map_eq := fun hU h x hx hu i => ParallelBundleMap.covariantDerivAlong_comp_eq_of_isParallel hU h hx hu i
  isParallel_cotangentTensorMap := fun hU h => ⟨ParallelBundleMap.isParallel_cotangentTensor hU h, fun k => ParallelBundleMap.isParallel_cotangentTensorPow hU h k⟩
  iteratedCovariantDeriv_map_eq := @fun W W' _ _ _ _ e U Γ Γ' κ u he hΓ h hu x hx k => by
    have h1 := ParallelBundleMap.iteratedCovariantDerivTensor_comp_eq_of_isParallel he hΓ h hu k x hx
    have h2 : ∀ I, iteratedCovariantDerivTensor e Γ' k (fun y => κ y (u y)) x I = κ x (iteratedCovariantDerivTensor e Γ k u x I) := fun I => by
      rw [h1, iteratedTensorMap_one_apply]
    exact ⟨h2, ParallelBundleMap.norm_le_opNorm_mul_of_apply_eq _ _ _ h2⟩
  curvature_comp_eq_comp_curvature := fun he hΓ hΓ' h x hx i j => ParallelBundleMap.curvature_comp_eq_comp_curvature_of_isParallel (Fact.out : CurvatureIdentities) he hΓ hΓ' h hx i j
  isParallel_comp := fun hU h h' => ParallelBundleMap.isParallel_comp hU h h'
  isParallel_adjoint := fun hU hm hm' h hs ha => ParallelBundleMap.isParallel_adjoint hU hm hm' h hs ha
  isParallel_orthogonalSum_maps := ParallelBundleMap.isParallel_orthogonalSum_maps
  isParallel_trace_transpose_antisymmetrize := ParallelBundleMap.isParallel_trace_transpose_antisymmetrize

instance instFactParallelMapProperties [Fact CurvatureIdentities] : Fact ParallelMapProperties := ⟨parallelMapProperties_of_curvatureIdentities⟩

end MonopoleEquations
