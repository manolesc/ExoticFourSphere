import MonopoleEquations.BundlePairOrientation.CodiffSelfDualBundleIsomorphism
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace CodiffSelfDualFunctoriality

section
variable {W W₁ : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]

def cotangentTensorSumMap : OrthogonalSum (CotangentTensor W) (CotangentTensor W₁) →L[ℝ] CotangentTensor (OrthogonalSum W W₁) := piLpCLM fun i => orthogonalSumMap (piLpProj W i) (piLpProj W₁ i)
def cotangentTensorSumSplit : CotangentTensor (OrthogonalSum W W₁) →L[ℝ] OrthogonalSum (CotangentTensor W) (CotangentTensor W₁) :=
  orthogonalSumProd (piLpCLM fun i => orthogonalSumFst W W₁ ∘L piLpProj _ i) (piLpCLM fun i => orthogonalSumSnd W W₁ ∘L piLpProj _ i)
def selfDualComplexSumMap : OrthogonalSum (OrthogonalSum W (SelfDualTensor W)) (OrthogonalSum W₁ (SelfDualTensor W₁)) →L[ℝ] OrthogonalSum (OrthogonalSum W W₁) (SelfDualTensor (OrthogonalSum W W₁)) :=
  orthogonalSumProd (orthogonalSumMap (orthogonalSumFst W (SelfDualTensor W)) (orthogonalSumFst W₁ (SelfDualTensor W₁)))
    (piLpCLM fun a => orthogonalSumMap (piLpProj W a ∘L orthogonalSumSnd W (SelfDualTensor W)) (piLpProj W₁ a ∘L orthogonalSumSnd W₁ (SelfDualTensor W₁)))
def selfDualComplexSumSplit : OrthogonalSum (OrthogonalSum W W₁) (SelfDualTensor (OrthogonalSum W W₁)) →L[ℝ] OrthogonalSum (OrthogonalSum W (SelfDualTensor W)) (OrthogonalSum W₁ (SelfDualTensor W₁)) :=
  orthogonalSumProd (orthogonalSumProd (orthogonalSumFst W W₁ ∘L orthogonalSumFst _ _) (piLpCLM fun a => orthogonalSumFst W W₁ ∘L piLpProj _ a ∘L orthogonalSumSnd _ _))
    (orthogonalSumProd (orthogonalSumSnd W W₁ ∘L orthogonalSumFst _ _) (piLpCLM fun a => orthogonalSumSnd W W₁ ∘L piLpProj _ a ∘L orthogonalSumSnd _ _))

@[simp] theorem cotangentTensorSumMap_apply_fst (v : OrthogonalSum (CotangentTensor W) (CotangentTensor W₁)) (i : Fin 4) : (cotangentTensorSumMap v i).fst = v.fst i := rfl
@[simp] theorem cotangentTensorSumMap_apply_snd (v : OrthogonalSum (CotangentTensor W) (CotangentTensor W₁)) (i : Fin 4) : (cotangentTensorSumMap v i).snd = v.snd i := rfl
@[simp] theorem cotangentTensorSumSplit_apply_fst (v : CotangentTensor (OrthogonalSum W W₁)) (i : Fin 4) : (cotangentTensorSumSplit v).fst i = (v i).fst := rfl
@[simp] theorem cotangentTensorSumSplit_apply_snd (v : CotangentTensor (OrthogonalSum W W₁)) (i : Fin 4) : (cotangentTensorSumSplit v).snd i = (v i).snd := rfl
@[simp] theorem selfDualComplexSumMap_apply_fst_fst (p : OrthogonalSum (OrthogonalSum W (SelfDualTensor W)) (OrthogonalSum W₁ (SelfDualTensor W₁))) : (selfDualComplexSumMap p).fst.fst = p.fst.fst := rfl
@[simp] theorem selfDualComplexSumMap_apply_fst_snd (p : OrthogonalSum (OrthogonalSum W (SelfDualTensor W)) (OrthogonalSum W₁ (SelfDualTensor W₁))) : (selfDualComplexSumMap p).fst.snd = p.snd.fst := rfl
@[simp] theorem selfDualComplexSumMap_apply_snd_fst (p : OrthogonalSum (OrthogonalSum W (SelfDualTensor W)) (OrthogonalSum W₁ (SelfDualTensor W₁))) (a : Fin 3) :
    ((selfDualComplexSumMap p).snd a).fst = p.fst.snd a := rfl
@[simp] theorem selfDualComplexSumMap_apply_snd_snd (p : OrthogonalSum (OrthogonalSum W (SelfDualTensor W)) (OrthogonalSum W₁ (SelfDualTensor W₁))) (a : Fin 3) :
    ((selfDualComplexSumMap p).snd a).snd = p.snd.snd a := rfl
@[simp] theorem selfDualComplexSumSplit_apply_fst_fst (p : OrthogonalSum (OrthogonalSum W W₁) (SelfDualTensor (OrthogonalSum W W₁))) : (selfDualComplexSumSplit p).fst.fst = p.fst.fst := rfl
@[simp] theorem selfDualComplexSumSplit_apply_snd_fst (p : OrthogonalSum (OrthogonalSum W W₁) (SelfDualTensor (OrthogonalSum W W₁))) : (selfDualComplexSumSplit p).snd.fst = p.fst.snd := rfl
@[simp] theorem selfDualComplexSumSplit_apply_fst_snd (p : OrthogonalSum (OrthogonalSum W W₁) (SelfDualTensor (OrthogonalSum W W₁))) (a : Fin 3) :
    (selfDualComplexSumSplit p).fst.snd a = (p.snd a).fst := rfl
@[simp] theorem selfDualComplexSumSplit_apply_snd_snd (p : OrthogonalSum (OrthogonalSum W W₁) (SelfDualTensor (OrthogonalSum W W₁))) (a : Fin 3) :
    (selfDualComplexSumSplit p).snd.snd a = (p.snd a).snd := rfl

theorem cotangentTensorSumMap_isInvertible : (cotangentTensorSumMap (W := W) (W₁ := W₁)).IsInvertible :=
  ⟨ContinuousLinearEquiv.equivOfInverse cotangentTensorSumMap cotangentTensorSumSplit
    (fun v => orthogonalSum_ext (PiLp.ext fun i => by simp) (PiLp.ext fun i => by simp))
    (fun v => PiLp.ext fun i => orthogonalSum_ext (by simp) (by simp)), rfl⟩
theorem selfDualComplexSumMap_isInvertible : (selfDualComplexSumMap (W := W) (W₁ := W₁)).IsInvertible :=
  ⟨ContinuousLinearEquiv.equivOfInverse selfDualComplexSumMap selfDualComplexSumSplit
    (fun p => orthogonalSum_ext (orthogonalSum_ext (by simp) (PiLp.ext fun a => by simp))
      (orthogonalSum_ext (by simp) (PiLp.ext fun a => by simp)))
    (fun p => orthogonalSum_ext (orthogonalSum_ext (by simp) (by simp)) (PiLp.ext fun a => orthogonalSum_ext (by simp) (by simp))), rfl⟩

theorem selfDualComplexSumMap_comp_orthogonalSumMap_symbol (i : Fin 4) : selfDualComplexSumMap (W := W) (W₁ := W₁) ∘L orthogonalSumMap (codiffSelfDualSymbol W i) (codiffSelfDualSymbol W₁ i) =
    codiffSelfDualSymbol (OrthogonalSum W W₁) i ∘L cotangentTensorSumMap (W := W) (W₁ := W₁) := by
  refine ContinuousLinearMap.ext fun p => orthogonalSum_ext (orthogonalSum_ext ?_ ?_) (PiLp.ext fun a => orthogonalSum_ext ?_ ?_)
  · simp [codiffSelfDualSymbol_fst]
  · simp [codiffSelfDualSymbol_fst]
  · simp [codiffSelfDualSymbol_snd_apply]
  · simp [codiffSelfDualSymbol_snd_apply]
theorem cotangentTensorSumMap_comp_orthogonalSumMap_symbolAdjoint (i : Fin 4) : cotangentTensorSumMap (W := W) (W₁ := W₁) ∘L orthogonalSumMap (codiffSelfDualSymbolAdjoint W i) (codiffSelfDualSymbolAdjoint W₁ i) =
    codiffSelfDualSymbolAdjoint (OrthogonalSum W W₁) i ∘L selfDualComplexSumMap (W := W) (W₁ := W₁) := by
  refine ContinuousLinearMap.ext fun p => PiLp.ext fun j => orthogonalSum_ext ?_ ?_
  · simp only [ContinuousLinearMap.comp_apply, cotangentTensorSumMap_apply_fst, orthogonalSumMap_fst, codiffSelfDualSymbolAdjoint_apply]
    split_ifs <;> simp
  · simp only [ContinuousLinearMap.comp_apply, cotangentTensorSumMap_apply_snd, orthogonalSumMap_snd, codiffSelfDualSymbolAdjoint_apply]
    split_ifs <;> simp

theorem oneFormMap_orthogonalSumMap_comp_cotangentTensorSumMap (L : W →L[ℝ] W) (L₁ : W₁ →L[ℝ] W₁) :
    oneFormMap (orthogonalSumMap L L₁) ∘L cotangentTensorSumMap (W := W) (W₁ := W₁) = cotangentTensorSumMap (W := W) (W₁ := W₁) ∘L orthogonalSumMap (oneFormMap L) (oneFormMap L₁) := by
  refine ContinuousLinearMap.ext fun p => PiLp.ext fun j => orthogonalSum_ext ?_ ?_ <;> simp
theorem scalarSelfDualMap_orthogonalSumMap_comp_selfDualComplexSumMap (L : W →L[ℝ] W) (L₁ : W₁ →L[ℝ] W₁) :
    scalarSelfDualMap (orthogonalSumMap L L₁) ∘L selfDualComplexSumMap (W := W) (W₁ := W₁) = selfDualComplexSumMap (W := W) (W₁ := W₁) ∘L orthogonalSumMap (scalarSelfDualMap L) (scalarSelfDualMap L₁) := by
  refine ContinuousLinearMap.ext fun p => orthogonalSum_ext (orthogonalSum_ext ?_ ?_) (PiLp.ext fun a => orthogonalSum_ext ?_ ?_) <;> simp
end
end CodiffSelfDualFunctoriality
end MonopoleEquations
