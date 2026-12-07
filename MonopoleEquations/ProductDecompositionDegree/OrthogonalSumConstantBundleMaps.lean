import MonopoleEquations.ProductDecompositionDegree.NonlinearSplittingConditions
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations.CompletedSpaceSplitting
open MonopoleEquations

section
variable {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']

theorem orthogonalSum_ext {u w : OrthogonalSum W W'} (h1 : orthogonalSumFst W W' u = orthogonalSumFst W W' w) (h2 : orthogonalSumSnd W W' u = orthogonalSumSnd W W' w) :
    u = w := (WithLp.ext_iff 2).2 (Prod.ext h1 h2)
@[simp] theorem orthogonalSumFst_orthogonalSumProd {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : A →L[ℝ] W)
    (g : A →L[ℝ] W') (a : A) : orthogonalSumFst W W' (orthogonalSumProd f g a) = f a := rfl
@[simp] theorem orthogonalSumSnd_orthogonalSumProd {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : A →L[ℝ] W)
    (g : A →L[ℝ] W') (a : A) : orthogonalSumSnd W W' (orthogonalSumProd f g a) = g a := rfl
theorem conjImMatrix_one (a b : Fin 3) : conjImMatrix 1 a b = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [conjImMatrix, imCoords, imaginaryUnits]
theorem selfDualTensorMap_apply (p : ℍ) (κ : W →L[ℝ] W') (w : SelfDualTensor W) (a : Fin 3) :
    selfDualTensorMap p κ w a = ∑ b, conjImMatrix p a b • κ (w b) := by
  simp [selfDualTensorMap, piLpCLM_apply, piLpProj_apply]
theorem selfDualTensorMap_one_apply (κ : W →L[ℝ] W') (w : SelfDualTensor W) (a : Fin 3) : selfDualTensorMap 1 κ w a = κ (w a) := by
  simp [selfDualTensorMap_apply, conjImMatrix_one, ite_smul]
theorem selfDualTensorMap_one_comp_apply (p : ℍ) (κ : W' →L[ℝ] W'') (κ' : W →L[ℝ] W') (w : SelfDualTensor W) :
    selfDualTensorMap 1 κ (selfDualTensorMap p κ' w) = selfDualTensorMap p (κ ∘L κ') w := by
  refine PiLp.ext fun a => ?_
  simp only [selfDualTensorMap_one_apply, selfDualTensorMap_apply p, map_sum, map_smul, ContinuousLinearMap.comp_apply]
theorem selfDualTensorMap_comp_one_apply (p : ℍ) (κ : W' →L[ℝ] W'') (κ' : W →L[ℝ] W') (w : SelfDualTensor W) :
    selfDualTensorMap p κ (selfDualTensorMap 1 κ' w) = selfDualTensorMap p (κ ∘L κ') w := by
  refine PiLp.ext fun a => ?_
  simp only [selfDualTensorMap_one_apply, selfDualTensorMap_apply p, ContinuousLinearMap.comp_apply]
theorem cotangentTensorMap_apply (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') (w : CotangentTensor W) (i : Fin 4) :
    pullbackTensorMap O κ w i = ∑ j, O (EuclideanSpace.single i 1) j • κ (w j) := by
  simp [pullbackTensorMap, piLpCLM_apply, piLpProj_apply]
theorem cotangentTensorMap_one_apply (κ : W →L[ℝ] W') (u : CotangentTensor W) (i : Fin 4) : pullbackTensorMap 1 κ u i = κ (u i) := by
  simp [pullbackTensorMap, ite_smul]
theorem cotangentTensorMap_one_comp_apply (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W' →L[ℝ] W'') (κ' : W →L[ℝ] W') (w : CotangentTensor W) :
    pullbackTensorMap 1 κ (pullbackTensorMap O κ' w) = pullbackTensorMap O (κ ∘L κ') w := by
  refine PiLp.ext fun a => ?_
  simp only [cotangentTensorMap_one_apply, cotangentTensorMap_apply O, map_sum, map_smul, ContinuousLinearMap.comp_apply]
theorem cotangentTensorMap_comp_one_apply (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W' →L[ℝ] W'') (κ' : W →L[ℝ] W') (w : CotangentTensor W) :
    pullbackTensorMap O κ (pullbackTensorMap 1 κ' w) = pullbackTensorMap O (κ ∘L κ') w := by
  refine PiLp.ext fun a => ?_
  simp only [cotangentTensorMap_one_apply, cotangentTensorMap_apply O, ContinuousLinearMap.comp_apply]
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {W W' W₁ W₁' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
  [NormedAddCommGroup W₁'] [InnerProductSpace ℝ W₁'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']

theorem isConstantBundleMap_orthogonalSumMap {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {κ₁ : TransitionCocycle 𝒜 W₁} {κ₁' : TransitionCocycle 𝒜 W₁'}
    {f : W →L[ℝ] W₁} {g : W' →L[ℝ] W₁'} (hf : κ.IsConstantBundleMap κ₁ f) (hg : κ'.IsConstantBundleMap κ₁' g) :
    (κ.orthogonalSum κ').IsConstantBundleMap (κ₁.orthogonalSum κ₁') (orthogonalSumMap f g) := by
  intro a b x hx
  refine ContinuousLinearMap.ext fun w => orthogonalSum_ext ?_ ?_
  · simpa [TransitionCocycle.orthogonalSum, orthogonalSumMap] using DFunLike.congr_fun (hf a b x hx) (orthogonalSumFst W W' w)
  · simpa [TransitionCocycle.orthogonalSum, orthogonalSumMap] using DFunLike.congr_fun (hg a b x hx) (orthogonalSumSnd W W' w)
theorem isConstantBundleMap_orthogonalSum_inl {κ : TransitionCocycle 𝒜 W} {κ₁ : TransitionCocycle 𝒜 W₁} {κ₁' : TransitionCocycle 𝒜 W₁'} {f : W →L[ℝ] W₁} (hf : κ.IsConstantBundleMap κ₁ f) :
    κ.IsConstantBundleMap (κ₁.orthogonalSum κ₁') (orthogonalSumProd f 0) := by
  intro a b x hx
  refine ContinuousLinearMap.ext fun w => orthogonalSum_ext ?_ ?_
  · simpa [TransitionCocycle.orthogonalSum] using DFunLike.congr_fun (hf a b x hx) w
  · simp [TransitionCocycle.orthogonalSum]
theorem isConstantBundleMap_orthogonalSum_inr {κ : TransitionCocycle 𝒜 W} {κ₁ : TransitionCocycle 𝒜 W₁} {κ₁' : TransitionCocycle 𝒜 W₁'} {g : W →L[ℝ] W₁'} (hg : κ.IsConstantBundleMap κ₁' g) :
    κ.IsConstantBundleMap (κ₁.orthogonalSum κ₁') (orthogonalSumProd 0 g) := by
  intro a b x hx
  refine ContinuousLinearMap.ext fun w => orthogonalSum_ext ?_ ?_
  · simp [TransitionCocycle.orthogonalSum]
  · simpa [TransitionCocycle.orthogonalSum] using DFunLike.congr_fun (hg a b x hx) w
theorem isConstantBundleMap_comp_orthogonalSumFst {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {κ₁ : TransitionCocycle 𝒜 W₁} {f : W →L[ℝ] W₁} (hf : κ.IsConstantBundleMap κ₁ f) :
    (κ.orthogonalSum κ').IsConstantBundleMap κ₁ (f ∘L orthogonalSumFst W W') := by
  intro a b x hx
  refine ContinuousLinearMap.ext fun w => ?_
  simpa [TransitionCocycle.orthogonalSum] using DFunLike.congr_fun (hf a b x hx) (orthogonalSumFst W W' w)
theorem isConstantBundleMap_comp_orthogonalSumSnd {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {κ₁ : TransitionCocycle 𝒜 W₁} {f : W' →L[ℝ] W₁} (hf : κ'.IsConstantBundleMap κ₁ f) :
    (κ.orthogonalSum κ').IsConstantBundleMap κ₁ (f ∘L orthogonalSumSnd W W') := by
  intro a b x hx
  refine ContinuousLinearMap.ext fun w => ?_
  simpa [TransitionCocycle.orthogonalSum] using DFunLike.congr_fun (hf a b x hx) (orthogonalSumSnd W W' w)
theorem isConstantBundleMap_cotangentTensorMap_one {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {L : W →L[ℝ] W'} (hL : κ.IsConstantBundleMap κ' L)
    (O O' : Fin 𝒜.numCharts → Fin 𝒜.numCharts → RealFourSpace → RealFourSpace →L[ℝ] RealFourSpace) (hO : ∀ a b, ∀ x ∈ 𝒜.overlap a b, O' a b x = O a b x) :
    TransitionCocycle.IsConstantBundleMap (fun a b x => pullbackTensorMap (O a b x) (κ a b x) : TransitionCocycle 𝒜 (CotangentTensor W))
      (fun a b x => pullbackTensorMap (O' a b x) (κ' a b x) : TransitionCocycle 𝒜 (CotangentTensor W')) (pullbackTensorMap 1 L) := by
  intro a b x hx
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [ContinuousLinearMap.comp_apply, cotangentTensorMap_one_comp_apply, cotangentTensorMap_comp_one_apply, hO a b x hx, hL a b x hx]
theorem isConstantBundleMap_selfDualTensorMap_one {κ : TransitionCocycle 𝒜 W} {κ' : TransitionCocycle 𝒜 W'} {L : W →L[ℝ] W'} (hL : κ.IsConstantBundleMap κ' L)
    (q q' : Fin 𝒜.numCharts → Fin 𝒜.numCharts → RealFourSpace → ℍ) (hq : ∀ a b, ∀ x ∈ 𝒜.overlap a b, q' a b x = q a b x) :
    TransitionCocycle.IsConstantBundleMap (fun a b x => selfDualTensorMap (q a b x) (κ a b x) : TransitionCocycle 𝒜 (SelfDualTensor W))
      (fun a b x => selfDualTensorMap (q' a b x) (κ' a b x) : TransitionCocycle 𝒜 (SelfDualTensor W')) (selfDualTensorMap 1 L) := by
  intro a b x hx
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [ContinuousLinearMap.comp_apply, selfDualTensorMap_one_comp_apply, selfDualTensorMap_comp_one_apply, hq a b x hx, hL a b x hx]
end
end MonopoleEquations.CompletedSpaceSplitting
