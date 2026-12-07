import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace CodiffSelfDualFunctoriality

section
variable {W W' W'' W₁ W₁' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [NormedAddCommGroup W₁'] [InnerProductSpace ℝ W₁']

theorem orthogonalSum_ext {v w : OrthogonalSum W W₁} (h1 : v.fst = w.fst) (h2 : v.snd = w.snd) : v = w := by
  rw [WithLp.ext_iff]; exact Prod.ext h1 h2

@[simp] theorem orthogonalSumProd_fst {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : A →L[ℝ] W)
    (g : A →L[ℝ] W') (a : A) : (orthogonalSumProd f g a).fst = f a := rfl
@[simp] theorem orthogonalSumProd_snd {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : A →L[ℝ] W)
    (g : A →L[ℝ] W') (a : A) : (orthogonalSumProd f g a).snd = g a := rfl
@[simp] theorem orthogonalSumFst_apply (w : OrthogonalSum W W') : orthogonalSumFst W W' w = w.fst := rfl
@[simp] theorem orthogonalSumSnd_apply (w : OrthogonalSum W W') : orthogonalSumSnd W W' w = w.snd := rfl
@[simp] theorem orthogonalSumMap_fst (f : W →L[ℝ] W') (g : W₁ →L[ℝ] W₁') (v : OrthogonalSum W W₁) :
    (orthogonalSumMap f g v).fst = f v.fst := rfl
@[simp] theorem orthogonalSumMap_snd (f : W →L[ℝ] W') (g : W₁ →L[ℝ] W₁') (v : OrthogonalSum W W₁) :
    (orthogonalSumMap f g v).snd = g v.snd := rfl
@[simp] theorem fst_add (v w : OrthogonalSum W W₁) : (v + w).fst = v.fst + w.fst := rfl
@[simp] theorem snd_add (v w : OrthogonalSum W W₁) : (v + w).snd = v.snd + w.snd := rfl
@[simp] theorem fst_smul (c : ℝ) (v : OrthogonalSum W W₁) : (c • v).fst = c • v.fst := rfl
@[simp] theorem snd_smul (c : ℝ) (v : OrthogonalSum W W₁) : (c • v).snd = c • v.snd := rfl
@[simp] theorem fst_neg (v : OrthogonalSum W W₁) : (-v).fst = -v.fst := rfl
@[simp] theorem snd_neg (v : OrthogonalSum W W₁) : (-v).snd = -v.snd := rfl
@[simp] theorem fst_zero : (0 : OrthogonalSum W W₁).fst = 0 := rfl
@[simp] theorem snd_zero : (0 : OrthogonalSum W W₁).snd = 0 := rfl
@[simp] theorem fst_sum {ι : Type} (s : Finset ι) (f : ι → OrthogonalSum W W₁) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := map_sum (orthogonalSumFst W W₁) f s
@[simp] theorem snd_sum {ι : Type} (s : Finset ι) (f : ι → OrthogonalSum W W₁) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := map_sum (orthogonalSumSnd W W₁) f s

theorem cotangentTensorMap_apply (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') (w : CotangentTensor W) (i : Fin 4) :
    pullbackTensorMap O κ w i = ∑ j, O (EuclideanSpace.single i 1) j • κ (w j) := by
  simp [pullbackTensorMap, piLpCLM_apply, piLpProj_apply]
theorem selfDualTensorMap_apply (p : ℍ) (κ : W →L[ℝ] W') (w : SelfDualTensor W) (a : Fin 3) :
    selfDualTensorMap p κ w a = ∑ b, conjImMatrix p a b • κ (w b) := by
  simp [selfDualTensorMap, piLpCLM_apply, piLpProj_apply]
@[simp] theorem oneFormMap_apply (L : W →L[ℝ] W') (w : CotangentTensor W) (i : Fin 4) : oneFormMap L w i = L (w i) := by
  simp [oneFormMap, cotangentTensorMap_apply, ite_smul]
@[simp] theorem selfDualTensorMap_one_apply (L : W →L[ℝ] W') (w : SelfDualTensor W) (a : Fin 3) : selfDualTensorMap 1 L w a = L (w a) := by
  simp [selfDualTensorMap_apply, conjImMatrix_one, ite_smul]
@[simp] theorem scalarSelfDualMap_fst (L : W →L[ℝ] W') (v : OrthogonalSum W (SelfDualTensor W)) : (scalarSelfDualMap L v).fst = L v.fst := rfl
@[simp] theorem scalarSelfDualMap_snd_apply (L : W →L[ℝ] W') (v : OrthogonalSum W (SelfDualTensor W)) (a : Fin 3) :
    (scalarSelfDualMap L v).snd a = L (v.snd a) := selfDualTensorMap_one_apply L v.snd a

theorem codiffSelfDualSymbol_fst (j : Fin 4) (t : CotangentTensor W) : (codiffSelfDualSymbol W j t).fst = -t j := by simp [codiffSelfDualSymbol]
theorem codiffSelfDualSymbol_snd_apply (j : Fin 4) (t : CotangentTensor W) (a : Fin 3) :
    (codiffSelfDualSymbol W j t).snd a = -∑ l, imCoords (quaternionBasis j * star (quaternionBasis l)) a • t l := by
  simp [codiffSelfDualSymbol]
theorem codiffSelfDualSymbolAdjoint_apply (i : Fin 4) (v : OrthogonalSum W (SelfDualTensor W)) (j : Fin 4) :
    codiffSelfDualSymbolAdjoint W i v j = -(if i = j then v.fst else 0) + ∑ a, quaternionCoords (imaginaryUnits a * quaternionBasis i) j • v.snd a := by
  simp only [codiffSelfDualSymbolAdjoint, piLpCLM_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply]
  split_ifs <;> simp

theorem oneFormMap_comp (L : W' →L[ℝ] W'') (L' : W →L[ℝ] W') : oneFormMap (L ∘L L') = oneFormMap L ∘L oneFormMap L' := by
  refine ContinuousLinearMap.ext fun w => PiLp.ext fun i => ?_
  simp
theorem scalarSelfDualMap_comp (L : W' →L[ℝ] W'') (L' : W →L[ℝ] W') : scalarSelfDualMap (L ∘L L') = scalarSelfDualMap L ∘L scalarSelfDualMap L' := by
  refine ContinuousLinearMap.ext fun w => orthogonalSum_ext ?_ (PiLp.ext fun a => ?_)
  · simp
  · simp
theorem oneFormMap_one : oneFormMap (1 : W →L[ℝ] W) = 1 := by
  refine ContinuousLinearMap.ext fun w => PiLp.ext fun i => ?_
  simp
theorem scalarSelfDualMap_one : scalarSelfDualMap (1 : W →L[ℝ] W) = 1 := by
  refine ContinuousLinearMap.ext fun w => orthogonalSum_ext ?_ (PiLp.ext fun a => ?_)
  · simp
  · simp
theorem oneFormMap_add_smul (c : ℝ) (L L' : W →L[ℝ] W') : oneFormMap (L + c • L') = oneFormMap L + c • oneFormMap L' := by
  refine ContinuousLinearMap.ext fun w => PiLp.ext fun i => ?_
  simp
theorem scalarSelfDualMap_add_smul (c : ℝ) (L L' : W →L[ℝ] W') : scalarSelfDualMap (L + c • L') = scalarSelfDualMap L + c • scalarSelfDualMap L' := by
  refine ContinuousLinearMap.ext fun w => orthogonalSum_ext ?_ (PiLp.ext fun a => ?_)
  · simp
  · simp
end
end CodiffSelfDualFunctoriality
end MonopoleEquations
