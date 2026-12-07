import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace GlobalDeformationOperator

section
variable {W₁ W₂ W₃ : Type} [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
  [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [NormedAddCommGroup W₃] [InnerProductSpace ℝ W₃]

theorem cotangentTensorMap_one_apply (κ : W₁ →L[ℝ] W₂) (w : CotangentTensor W₁) (i : Fin 4) :
    pullbackTensorMap 1 κ w i = κ (w i) := by
  simp [pullbackTensorMap, piLpCLM_apply, piLpProj_apply, ite_smul]

theorem principalSymbol_apply (γ : Fin 4 → (W₁ →L[ℝ] W₂)) (w : CotangentTensor W₁) : principalSymbol γ w = ∑ i, γ i (w i) := by
  simp [principalSymbol, piLpProj_apply]

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem isConstantBundleMap_comp {κ₁ : TransitionCocycle 𝒜 W₁} {κ₂ : TransitionCocycle 𝒜 W₂} {κ₃ : TransitionCocycle 𝒜 W₃} {L : W₁ →L[ℝ] W₂}
    {L' : W₂ →L[ℝ] W₃} (h : κ₁.IsConstantBundleMap κ₂ L) (h' : κ₂.IsConstantBundleMap κ₃ L') : κ₁.IsConstantBundleMap κ₃ (L' ∘L L) := by
  intro a b x hx
  refine ContinuousLinearMap.ext fun v => ?_
  have e1 := DFunLike.congr_fun (h' a b x hx) (L v)
  have e2 := DFunLike.congr_fun (h a b x hx) v
  simp only [ContinuousLinearMap.comp_apply] at e1 e2 ⊢
  rw [e1, e2]

theorem isConstantBundleMap_neg {κ₁ : TransitionCocycle 𝒜 W₁} {κ₂ : TransitionCocycle 𝒜 W₂} {L : W₁ →L[ℝ] W₂} (h : κ₁.IsConstantBundleMap κ₂ L) :
    κ₁.IsConstantBundleMap κ₂ (-L) := by
  intro a b x hx
  refine ContinuousLinearMap.ext fun v => ?_
  have e := DFunLike.congr_fun (h a b x hx) v
  simp only [ContinuousLinearMap.comp_apply, neg_apply, map_neg] at e ⊢
  rw [e]

theorem isConstantBundleMap_orthogonalSumProd {κ : TransitionCocycle 𝒜 W₁} {κ₂ : TransitionCocycle 𝒜 W₂} {κ₃ : TransitionCocycle 𝒜 W₃} {f : W₁ →L[ℝ] W₂}
    {g : W₁ →L[ℝ] W₃} (hf : κ.IsConstantBundleMap κ₂ f) (hg : κ.IsConstantBundleMap κ₃ g) : κ.IsConstantBundleMap (κ₂.orthogonalSum κ₃) (orthogonalSumProd f g) := by
  intro a b x hx
  refine ContinuousLinearMap.ext fun v => ?_
  have e1 := DFunLike.congr_fun (hf a b x hx) v
  have e2 := DFunLike.congr_fun (hg a b x hx) v
  simp only [ContinuousLinearMap.comp_apply] at e1 e2 ⊢
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · exact e1
  · exact e2

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]
  [FiniteDimensional ℝ W₁] [FiniteDimensional ℝ W₂]

theorem isSmoothSection_orthogonalSum_iff (hC : HasSmoothSectionCalculus) (G : OrthonormalFrameMetric 𝒜) (κ : TransitionCocycle 𝒜 W₁) (κ' : TransitionCocycle 𝒜 W₂)
    (u : 𝒜.LocalFamily (OrthogonalSum W₁ W₂)) :
    (κ.orthogonalSum κ').IsSmoothSection u ↔ κ.IsSmoothSection (fun a x => (u a x).fst) ∧ κ'.IsSmoothSection fun a x => (u a x).snd := by
  constructor
  · intro h
    exact ⟨(hC G (κ.orthogonalSum κ') κ).isSmoothSection_map (hC G κ κ').hom_orthogonalSumFst h, (hC G (κ.orthogonalSum κ') κ').isSmoothSection_map (hC G κ κ').hom_orthogonalSumSnd h⟩
  · rintro ⟨h1, h2⟩
    exact (hC G κ κ').isSmoothSection_pair h1 h2
end

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem principalSymbol_deformationSymbol (P : QuaternionicRepresentation r s V) : principalSymbol P.deformationSymbol =
    orthogonalSumProd (principalSymbol P.symbol ∘L pullbackTensorMap 1 (orthogonalSumFst V (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s)))))
      (-(principalSymbol (codiffSelfDualSymbolAdjoint (InfinitesimalGaugeAlgebra r s))) ∘L pullbackTensorMap 1 (orthogonalSumSnd V (OrthogonalSum (InfinitesimalGaugeAlgebra r s) (SelfDualTensor (InfinitesimalGaugeAlgebra r s))))) := by
  refine ContinuousLinearMap.ext fun t => ?_
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · change orthogonalSumFst _ _ (principalSymbol P.deformationSymbol t) = principalSymbol P.symbol (pullbackTensorMap 1 (orthogonalSumFst _ _) t)
    rw [principalSymbol_apply, principalSymbol_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cotangentTensorMap_one_apply]
    rfl
  · change orthogonalSumSnd _ _ (principalSymbol P.deformationSymbol t) = -principalSymbol (codiffSelfDualSymbolAdjoint (InfinitesimalGaugeAlgebra r s)) (pullbackTensorMap 1 (orthogonalSumSnd _ _) t)
    rw [principalSymbol_apply, principalSymbol_apply, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cotangentTensorMap_one_apply]
    rfl

theorem principalSymbol_adjointDeformationSymbol (P : QuaternionicRepresentation r s V) : principalSymbol P.adjointDeformationSymbol =
    orthogonalSumProd (principalSymbol P.adjointSymbol ∘L pullbackTensorMap 1 (orthogonalSumFst V (CotangentTensor (InfinitesimalGaugeAlgebra r s))))
      (-(principalSymbol (codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s))) ∘L pullbackTensorMap 1 (orthogonalSumSnd V (CotangentTensor (InfinitesimalGaugeAlgebra r s)))) := by
  refine ContinuousLinearMap.ext fun t => ?_
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · change orthogonalSumFst _ _ (principalSymbol P.adjointDeformationSymbol t) = principalSymbol P.adjointSymbol (pullbackTensorMap 1 (orthogonalSumFst _ _) t)
    rw [principalSymbol_apply, principalSymbol_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cotangentTensorMap_one_apply]
    rfl
  · change orthogonalSumSnd _ _ (principalSymbol P.adjointDeformationSymbol t) = -principalSymbol (codiffSelfDualSymbol (InfinitesimalGaugeAlgebra r s)) (pullbackTensorMap 1 (orthogonalSumSnd _ _) t)
    rw [principalSymbol_apply, principalSymbol_apply, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cotangentTensorMap_one_apply]
    rfl
end

end GlobalDeformationOperator
end MonopoleEquations
