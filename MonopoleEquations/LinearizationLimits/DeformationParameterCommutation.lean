import MonopoleEquations.LinearizationLimits.AdjointChiralCodiffDeformation
open scoped ContDiff Topology RealInnerProductSpace Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace DeformationOperatorProductRule

theorem eq_zero_of_forall_sum_smul_eq_zero {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) {F : Type}
    [AddCommGroup F] [Module ℝ F] (D : Fin 4 → F)
    (h : ∀ L : RealFourSpace →L[ℝ] ℝ, ∑ j, L (e.basisVector j x) • D j = 0) (i : Fin 4) : D i = 0 := by
  have := h ((EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ) ∘L e.coframe x)
  have hL : ∀ j, ((EuclideanSpace.proj i : RealFourSpace →L[ℝ] ℝ) ∘L e.coframe x) (e.basisVector j x) =
      if i = j then 1 else 0 := by
    intro j
    simp [Frame.basisVector, he.coframe_apply_frame hx]
  simpa [hL] using this

theorem directionalDeriv_eq_of_eventuallyEq_linear {e : Frame} {x : RealFourSpace} {g : RealFourSpace → ℝ} (L : RealFourSpace →L[ℝ] ℝ) (h : ∀ᶠ y in 𝓝 x, g y = L (y - x))
    (j : Fin 4) : e.directionalDeriv j g x = L (e.basisVector j x) := by
  rw [Frame.directionalDeriv_congr (h : g =ᶠ[𝓝 x] fun y => L (y - x)) j]
  have : (fun y => L (y - x)) = fun y => L y - L x := funext fun y => map_sub L y x
  unfold Frame.directionalDeriv
  rw [this, (L.hasFDerivAt.sub_const (L x)).fderiv]

end DeformationOperatorProductRule

open DeformationOperatorProductRule in
theorem parallelOfCommDeformationSecondOrder_holds [Fact FunctionLinearEndomorphismIsBundleMap] [Fact AtlasPropertiesHold] [Fact DeformationOperatorLocalCalculus] [Fact FirstOrderOperatorIdentities] [Fact BilinearProductRule]
    [Fact DeformationOperatorGlobalProperties] : ParallelOfCommDeformationSecondOrder := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP A hAp π hπ hcomm a
  have hT : FunctionLinearEndomorphismIsBundleMap := @Fact.out FunctionLinearEndomorphismIsBundleMap _
  have hAt : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _ : AtlasPropertiesHold) 𝒜
  have hD : DeformationOperatorLocalCalculus := @Fact.out DeformationOperatorLocalCalculus _
  have hW : FirstOrderOperatorIdentities := @Fact.out FirstOrderOperatorIdentities _
  have hbil : BilinearProductRule := @Fact.out BilinearProductRule _
  have hG : DeformationOperatorGlobalProperties := @Fact.out DeformationOperatorGlobalProperties _
  have hval : B.positiveFieldCocycle.IsOrthogonalCocycle := (hG r s V X P 𝒜 B M hP).1
  obtain ⟨h1, h2, -⟩ := hT X 𝒜 (DeformationDomainFiber r s V) B.positiveFieldCocycle hval
  refine ⟨hπ a, fun x hx i => ?_⟩
  have he : (M.frame a).IsSmoothOn (𝒜.chartTarget a) := M.frame_isSmoothOn a
  have hAa : ContDiffOn ℝ ∞ (A a) (𝒜.chartTarget a) := hAp.smooth a
  have hUo := he.isOpen
  ext w0 : 1
  obtain ⟨u, hu, hue⟩ := (h1 a x hx).1 w0
  have hux : u a x = w0 := hue.self_of_nhds
  have hus : ContDiffOn ℝ ∞ (u a) (𝒜.chartTarget a) := hu.1.1 a
  have hw1 : ContDiffOn ℝ ∞ (fun y => π a y (u a y)) (𝒜.chartTarget a) := (hπ a).clm_apply hus
  have key : ∀ L : RealFourSpace →L[ℝ] ℝ, ∑ j, L ((M.frame a).basisVector j x) •
      (covariantDerivAlong (M.frame a) (P.domainFiberConnection (M.frame a) (A a)) j (fun y => π a y (u a y)) x -
        π a x (covariantDerivAlong (M.frame a) (P.domainFiberConnection (M.frame a) (A a)) j (u a) x)) = 0 := by
    intro L
    obtain ⟨f, hf, hfe⟩ := (h1 a x hx).2 L
    have hv := h2 f hf u hu
    have hc := hcomm _ hv a x hx
    have hg : ContDiffOn ℝ ∞ (𝒜.localize f a) (𝒜.chartTarget a) := hAt.isSmooth_localize hf a
    have hg0 : 𝒜.localize f a x = 0 := by rw [hfe.self_of_nhds, sub_self, map_zero]
    have e1 : (fun y => π a y (𝒜.localize f a y • u a y)) = fun y => 𝒜.localize f a y • π a y (u a y) :=
      funext fun y => map_smul _ _ _
    change P.adjointChiralCodiffOperator (M.frame a) (A a) (P.unperturbedDeformationOperator (M.frame a) (A a) fun y => π a y (𝒜.localize f a y • u a y)) x =
      π a x (P.adjointChiralCodiffOperator (M.frame a) (A a) (P.unperturbedDeformationOperator (M.frame a) (A a) fun y => 𝒜.localize f a y • u a y) x) at hc
    rw [e1, adjointChiralCodiffOperator_deformationOperator_smul_of_eq_zero hD hW hbil hP he hAa hg hw1 hx hg0, adjointChiralCodiffOperator_deformationOperator_smul_of_eq_zero hD hW hbil hP he hAa hg hus hx hg0] at hc
    have hd : ∀ j, (M.frame a).directionalDeriv j (𝒜.localize f a) x = L ((M.frame a).basisVector j x) := directionalDeriv_eq_of_eventuallyEq_linear L hfe
    simp only [hd, map_sub, map_neg, map_smul, map_sum] at hc
    have hc2 := smul_right_injective _ (two_ne_zero (α := ℝ)) (sub_right_inj.1 hc)
    simp only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero]
    exact hc2
  have hDi := eq_zero_of_forall_sum_smul_eq_zero he hx _ key i
  rw [sub_eq_zero] at hDi
  unfold covariantDerivAlong at hDi
  rw [Frame.directionalDeriv_clm_apply (((hπ a).differentiableOn (by simp)).differentiableAt (hUo.mem_nhds hx))
    ((hus.differentiableOn (by simp)).differentiableAt (hUo.mem_nhds hx))] at hDi
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, map_add, hux] at hDi ⊢
  calc _ = ((M.frame a).directionalDeriv i (π a) x w0 + π a x ((M.frame a).directionalDeriv i (u a) x) +
          P.domainFiberConnection (M.frame a) (A a) x i (π a x w0)) - π a x ((M.frame a).directionalDeriv i (u a) x) := by abel
    _ = _ := by rw [hDi]; abel

instance instFactParameterCommutation
    [Fact FunctionLinearEndomorphismIsBundleMap] [Fact AtlasPropertiesHold] [Fact DeformationOperatorLocalCalculus] [Fact FirstOrderOperatorIdentities] [Fact BilinearProductRule] [Fact DeformationOperatorGlobalProperties] :
    Fact ParallelOfCommDeformationSecondOrder := ⟨parallelOfCommDeformationSecondOrder_holds⟩

end MonopoleEquations
