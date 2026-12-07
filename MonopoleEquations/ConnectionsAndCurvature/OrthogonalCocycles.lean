import MonopoleEquations.ConnectionsAndCurvature.CocycleTransitionTensorMaps
import MonopoleEquations.ConnectionsAndCurvature.CurvatureIdentities
open scoped RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace CocycleBundleSections
open _root_.MonopoleEquations.Frame QuaternionicConnectionTensor
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem isOrthogonalCocycle_trivial : (TransitionCocycle.trivial 𝒜 W).IsOrthogonalCocycle where
  contDiffOn _ _ := contDiffOn_const
  norm_apply_eq _ _ _ _ v := by simp [TransitionCocycle.trivial]
  apply_self_eq_one _ _ _ := rfl
  mul_comp_eq _ _ _ _ _ := by simp [TransitionCocycle.trivial]

theorem isOrthogonalCocycle_cotangentTensor (hA : 𝒜.IsAdmissible) (hI : LocalIsometryNaturality) (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) :
    (κ.cotangentTensor G).IsOrthogonalCocycle where
  contDiffOn a b := contDiffOn_cotangentTensorMap (hI.contDiffOn_frameChange (G.frame_isLocalIsometry a b)) (hκ.contDiffOn a b)
  norm_apply_eq a b x hx v := (hI.norm_cotangentTensorMap ((G.frame_isLocalIsometry a b).norm_frameChange_apply x hx) (hκ.norm_apply_eq a b x hx)).1 v
  apply_self_eq_one a x hx := by
    show pullbackTensorMap _ _ = _
    rw [transitionRotation_self hA G a x hx, hκ.apply_self_eq_one a x hx, cotangentTensorMap_one_one]
  mul_comp_eq a b c x hx := by
    have h1 := transitionRotation_mul_transitionRotation hA G a b c x hx
    have h2 := hκ.mul_comp_eq a b c x hx
    rw [ContinuousLinearMap.mul_def] at h1 h2
    rw [ContinuousLinearMap.mul_def]
    show pullbackTensorMap _ _ ∘L pullbackTensorMap _ _ = pullbackTensorMap _ _
    rw [(hI.cotangentTensorMap_comp _ _ _ _).1, h1, h2]

theorem isOrthogonalCocycle_cotangentTensorPow (hA : 𝒜.IsAdmissible) (hI : LocalIsometryNaturality) (G : OrthonormalFrameMetric 𝒜) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle)
    (k : ℕ) : (κ.cotangentTensorPow G k).IsOrthogonalCocycle where
  contDiffOn a b := contDiffOn_iteratedTensorMap k (hI.contDiffOn_frameChange (G.frame_isLocalIsometry a b)) (hκ.contDiffOn a b)
  norm_apply_eq a b x hx v := (hI.norm_cotangentTensorMap ((G.frame_isLocalIsometry a b).norm_frameChange_apply x hx) (hκ.norm_apply_eq a b x hx)).2 k v
  apply_self_eq_one a x hx := by
    show iteratedTensorMap _ _ _ = _
    rw [transitionRotation_self hA G a x hx, hκ.apply_self_eq_one a x hx, iteratedTensorMap_one_one]
  mul_comp_eq a b c x hx := by
    have h1 := transitionRotation_mul_transitionRotation hA G a b c x hx
    have h2 := hκ.mul_comp_eq a b c x hx
    rw [ContinuousLinearMap.mul_def] at h1 h2
    rw [ContinuousLinearMap.mul_def]
    show iteratedTensorMap _ _ _ ∘L iteratedTensorMap _ _ _ = iteratedTensorMap _ _ _
    rw [(hI.cotangentTensorMap_comp _ _ _ _).2 k, h1, h2]

theorem isOrthogonalCocycle_orthogonalSum {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} (hκ : κ.IsOrthogonalCocycle) (hκ' : κ'.IsOrthogonalCocycle) :
    (κ.orthogonalSum κ').IsOrthogonalCocycle where
  contDiffOn a b := by
    have : (κ.orthogonalSum κ') a b = fun x => orthogonalSumProd (ContinuousLinearMap.id ℝ W) 0 ∘L (κ a b x ∘L orthogonalSumFst W W') +
        orthogonalSumProd 0 (ContinuousLinearMap.id ℝ W') ∘L (κ' a b x ∘L orthogonalSumSnd W W') := by
      funext x; exact orthogonalSumProd_eq_add_comp _ _
    rw [this]
    exact (contDiffOn_const.clm_comp ((hκ.contDiffOn a b).clm_comp contDiffOn_const)).add
      (contDiffOn_const.clm_comp ((hκ'.contDiffOn a b).clm_comp contDiffOn_const))
  norm_apply_eq a b x hx v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    simp only [TransitionCocycle.orthogonalSum, orthogonalSumProd_fst, orthogonalSumProd_snd, ContinuousLinearMap.comp_apply, orthogonalSumFst_apply,
      orthogonalSumSnd_apply, hκ.norm_apply_eq a b x hx, hκ'.norm_apply_eq a b x hx]
  apply_self_eq_one a x hx := by
    ext1 v
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ ?_
    · show κ a a x v.fst = v.fst
      rw [hκ.apply_self_eq_one a x hx]; rfl
    · show κ' a a x v.snd = v.snd
      rw [hκ'.apply_self_eq_one a x hx]; rfl
  mul_comp_eq a b c x hx := by
    ext1 v
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ ?_
    · show κ a b x (κ b c (𝒜.transition a b x) v.fst) = κ a c x v.fst
      rw [← hκ.mul_comp_eq a b c x hx]; rfl
    · show κ' a b x (κ' b c (𝒜.transition a b x) v.snd) = κ' a c x v.snd
      rw [← hκ'.mul_comp_eq a b c x hx]; rfl

theorem inner_apply_apply_of_isOrthogonalCocycle {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) (a b : Fin 𝒜.numCharts) (x : RealFourSpace) (hx : x ∈ 𝒜.overlap a b)
    (v w : W) : ⟪κ a b x v, κ a b x w⟫ = ⟪v, w⟫ :=
  LinearIsometry.inner_map_map ⟨(κ a b x).toLinearMap, hκ.norm_apply_eq a b x hx⟩ v w

theorem mul_swap_eq_one_of_isOrthogonalCocycle (hA : 𝒜.IsAdmissible) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) (a b : Fin 𝒜.numCharts) (x : RealFourSpace)
    (hx : x ∈ 𝒜.overlap a b) :
    κ a b x * κ b a (𝒜.transition a b x) = 1 ∧ κ b a (𝒜.transition a b x) * κ a b x = 1 := by
  have hxa : x ∈ 𝒜.chartTarget a := hA.overlap_subset a b hx
  have hy : 𝒜.transition a b x ∈ 𝒜.overlap b a := hA.transition_mem_overlap a b x hx
  have hyb : 𝒜.transition a b x ∈ 𝒜.chartTarget b := hA.overlap_subset b a hy
  constructor
  · rw [hκ.mul_comp_eq a b a x ⟨hx, by rw [hA.overlap_self]; exact hxa⟩, hκ.apply_self_eq_one a x hxa]
  · have := hκ.mul_comp_eq b a b _ ⟨hy, by rw [hA.overlap_self]; exact hyb⟩
    rw [hA.transition_transition a b a x hx, hA.transition_self a x hxa, hκ.apply_self_eq_one b _ hyb] at this
    exact this

end CocycleBundleSections
end MonopoleEquations
