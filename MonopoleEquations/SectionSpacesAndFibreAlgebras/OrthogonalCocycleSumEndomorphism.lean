import MonopoleEquations.SectionSpacesAndFibreAlgebras.EndomorphismColumnNorms
open scoped RealInnerProductSpace ContDiff Topology Manifold
noncomputable section
namespace MonopoleEquations
namespace OrthogonalTransitionCocycles
open QuaternionicConnectionTensor
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem mul_transition_swap_eq_one (hA : 𝒜.IsAdmissible) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) (a b : Fin 𝒜.numCharts) (x : RealFourSpace)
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

theorem isOrthogonalCocycle_endomorphisms [FiniteDimensional ℝ W] (hA : 𝒜.IsAdmissible) {κ : TransitionCocycle 𝒜 W} (hκ : κ.IsOrthogonalCocycle) :
    κ.endomorphisms.IsOrthogonalCocycle where
  contDiffOn a b := by
    have h2 : ContDiffOn ℝ ∞ (fun x => κ b a (𝒜.transition a b x)) (𝒜.overlap a b) :=
      (hκ.contDiffOn b a).comp (hA.contDiffOn_transition a b) (fun x hx => hA.transition_mem_overlap a b x hx)
    have h3 : ContDiffOn ℝ ∞ (fun x => ContinuousLinearMap.mulLeftRight ℝ (W →L[ℝ] W) (κ a b x)
        (κ b a (𝒜.transition a b x))) (𝒜.overlap a b) :=
      (contDiffOn_const.clm_apply (hκ.contDiffOn a b)).clm_apply h2
    exact contDiffOn_const.clm_comp (h3.clm_comp contDiffOn_const)
  norm_apply_eq a b x hx c := by
    show ‖EndColumnSpace.conjugateBy (κ a b x) (κ b a (𝒜.transition a b x)) c‖ = ‖c‖
    rw [conjugateBy_apply, norm_columns_conj_of_isometry _ _ _ (hκ.norm_apply_eq a b x hx) (mul_transition_swap_eq_one hA hκ a b x hx).1, endColumnSpace_columns_toContinuousLinearMap]
  apply_self_eq_one a x hx := by
    show EndColumnSpace.conjugateBy (κ a a x) (κ a a (𝒜.transition a a x)) = 1
    rw [hA.transition_self a x hx, hκ.apply_self_eq_one a x hx]
    ext1 c
    rw [conjugateBy_apply]
    simp [endColumnSpace_columns_toContinuousLinearMap]
  mul_comp_eq a b c x hx := by
    obtain ⟨hab, hac⟩ := hx
    have hy1 : 𝒜.transition a c x ∈ 𝒜.overlap c b := hA.transition_mem_overlap_of_mem_inter a c b x ⟨hac, hab⟩
    have hy2 : 𝒜.transition a c x ∈ 𝒜.overlap c a := hA.transition_mem_overlap a c x hac
    have e1 := hκ.mul_comp_eq a b c x ⟨hab, hac⟩
    have e2 := hκ.mul_comp_eq c b a _ ⟨hy1, hy2⟩
    rw [hA.transition_transition a c b x hac] at e2
    show EndColumnSpace.conjugateBy (κ a b x) (κ b a (𝒜.transition a b x)) *
      EndColumnSpace.conjugateBy (κ b c (𝒜.transition a b x)) (κ c b (𝒜.transition b c (𝒜.transition a b x))) =
        EndColumnSpace.conjugateBy (κ a c x) (κ c a (𝒜.transition a c x))
    rw [hA.transition_transition a b c x hab]
    ext1 u
    simp only [ContinuousLinearMap.mul_apply, conjugateBy_apply, endColumnSpace_toContinuousLinearMap_columns]
    congr 1
    rw [← e1, ← e2]
    simp only [mul_assoc]

end OrthogonalTransitionCocycles
end MonopoleEquations
