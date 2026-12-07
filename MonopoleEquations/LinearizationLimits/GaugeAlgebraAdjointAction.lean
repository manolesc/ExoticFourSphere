import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace DeformationOperatorAlgebra
variable {r s : ℕ}

theorem conjImMatrix_one (k l : Fin 3) : conjImMatrix 1 k l = if k = l then 1 else 0 := by
  fin_cases k <;> fin_cases l <;> simp [conjImMatrix, imCoords, imaginaryUnits]

theorem adjointAction_apply (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.adjointAction g ξ = InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star g) := rfl

def starCLM : GaugeAmbientAlgebra r s →L[ℝ] GaugeAmbientAlgebra r s := LinearMap.toContinuousLinearMap
  { toFun := star
    map_add' := star_add
    map_smul' := fun c x => by
      refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
      · ext <;> simp
      · apply Complex.ext <;> simp }

theorem starCLM_apply (g : GaugeAmbientAlgebra r s) : starCLM g = star g := rfl

theorem continuousLinearMap_mul_apply (A B : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) (x : InfinitesimalGaugeAlgebra r s) : (A * B) x = A (B x) := rfl

theorem adjointAction_eq_comp : (InfinitesimalGaugeAlgebra.adjointAction : GaugeAmbientAlgebra r s → InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) = fun g =>
    InfinitesimalGaugeAlgebra.ofGaugeAlgebra ∘L (ContinuousLinearMap.mulLeftRight ℝ (GaugeAmbientAlgebra r s) g
      (starCLM g) ∘L InfinitesimalGaugeAlgebra.toGaugeAlgebra) := rfl

theorem toGaugeAlgebra_fst (ξ : InfinitesimalGaugeAlgebra r s) (a : Fin r) : (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).1 a = imaginaryQuaternion fun k => ξ (.inl (a, k)) := rfl
theorem toGaugeAlgebra_snd (ξ : InfinitesimalGaugeAlgebra r s) (b : Fin s) : (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).2 b = ⟨0, ξ (.inr b)⟩ := rfl
theorem ofGaugeAlgebra_inl (g : GaugeAmbientAlgebra r s) (a : Fin r) (k : Fin 3) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra g (.inl (a, k)) = imCoords (g.1 a) k := rfl
theorem ofGaugeAlgebra_inr (g : GaugeAmbientAlgebra r s) (b : Fin s) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra g (.inr b) = (g.2 b).im := rfl
theorem ofGaugeAlgebra_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.ofGaugeAlgebra (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = ξ := by
  ext (⟨a, k⟩ | b)
  · fin_cases k <;> simp [ofGaugeAlgebra_inl, toGaugeAlgebra_fst, imCoords, imaginaryQuaternion]
  · simp [ofGaugeAlgebra_inr, toGaugeAlgebra_snd]
theorem toGaugeAlgebra_injective : Function.Injective (InfinitesimalGaugeAlgebra.toGaugeAlgebra : InfinitesimalGaugeAlgebra r s → GaugeAmbientAlgebra r s) := fun x y h => by
  rw [← ofGaugeAlgebra_toGaugeAlgebra x, h, ofGaugeAlgebra_toGaugeAlgebra]
theorem star_toGaugeAlgebra (ξ : InfinitesimalGaugeAlgebra r s) : star (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) = -InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · ext <;> simp [toGaugeAlgebra_fst, imaginaryQuaternion]
  · apply Complex.ext <;> simp [toGaugeAlgebra_snd]
theorem toGaugeAlgebra_ofGaugeAlgebra_eq_half_smul (g : GaugeAmbientAlgebra r s) : InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra g) = (1 / 2 : ℝ) • (g - star g) := by
  refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
  · ext <;> simp [toGaugeAlgebra_fst, ofGaugeAlgebra_inl, imCoords, imaginaryQuaternion] <;> ring
  · apply Complex.ext <;> simp [toGaugeAlgebra_snd, ofGaugeAlgebra_inr] <;> ring
theorem toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg {g : GaugeAmbientAlgebra r s} (hg : star g = -g) : InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra g) = g := by
  rw [toGaugeAlgebra_ofGaugeAlgebra_eq_half_smul, hg, sub_neg_eq_add, ← two_smul ℝ g, smul_smul]; norm_num
theorem toGaugeAlgebra_adjointAction (g : GaugeAmbientAlgebra r s) (ξ : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.adjointAction g ξ) = g * InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ * star g := by
  rw [adjointAction_apply, toGaugeAlgebra_ofGaugeAlgebra_of_star_eq_neg]
  simp [star_mul, star_toGaugeAlgebra, mul_assoc]
theorem adjointAction_one : InfinitesimalGaugeAlgebra.adjointAction (1 : GaugeAmbientAlgebra r s) = 1 := by
  refine ContinuousLinearMap.ext fun ξ => toGaugeAlgebra_injective ?_
  simp [toGaugeAlgebra_adjointAction]
theorem adjointAction_mul (g h : GaugeAmbientAlgebra r s) : InfinitesimalGaugeAlgebra.adjointAction (g * h) = InfinitesimalGaugeAlgebra.adjointAction g * InfinitesimalGaugeAlgebra.adjointAction h := by
  refine ContinuousLinearMap.ext fun ξ => toGaugeAlgebra_injective ?_
  rw [continuousLinearMap_mul_apply, toGaugeAlgebra_adjointAction, toGaugeAlgebra_adjointAction, toGaugeAlgebra_adjointAction, star_mul]; noncomm_ring
theorem contDiff_adjointAction : ContDiff ℝ ∞ (InfinitesimalGaugeAlgebra.adjointAction : GaugeAmbientAlgebra r s → InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) := by
  rw [adjointAction_eq_comp]
  exact contDiff_const.clm_comp (((ContinuousLinearMap.mulLeftRight ℝ (GaugeAmbientAlgebra r s)).contDiff.clm_apply
    starCLM.contDiff).clm_comp contDiff_const)

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem selfDualTensorMap_one_apply (κ : W →L[ℝ] W') (y : SelfDualTensor W) :
    selfDualTensorMap 1 κ y = WithLp.toLp 2 fun a => κ (y a) := by
  ext a
  simp [selfDualTensorMap, piLpCLM_apply, piLpProj_apply, conjImMatrix_one, ite_smul]

theorem selfDualTensorMap_one_apply_apply (κ : W →L[ℝ] W') (y : SelfDualTensor W) (a : Fin 3) : selfDualTensorMap 1 κ y a = κ (y a) := by
  rw [selfDualTensorMap_one_apply]

theorem fst_sum {ι : Type} (t : Finset ι) (f : ι → OrthogonalSum W W') :
    (∑ i ∈ t, f i).fst = ∑ i ∈ t, (f i).fst := map_sum (orthogonalSumFst W W') f t
theorem snd_sum {ι : Type} (t : Finset ι) (f : ι → OrthogonalSum W W') :
    (∑ i ∈ t, f i).snd = ∑ i ∈ t, (f i).snd := map_sum (orthogonalSumSnd W W') f t

def sumSelfDualTensorMap (κ : W →L[ℝ] W') : OrthogonalSum W (SelfDualTensor W) →L[ℝ] OrthogonalSum W' (SelfDualTensor W') :=
  orthogonalSumProd (κ ∘L orthogonalSumFst _ _) (selfDualTensorMap 1 κ ∘L orthogonalSumSnd _ _)

theorem codiffSelfDualSymbol_cotangentTensorMap (κ : W →L[ℝ] W') (i : Fin 4) (w : CotangentTensor W) :
    codiffSelfDualSymbol W' i (pullbackTensorMap 1 κ w) = sumSelfDualTensorMap κ (codiffSelfDualSymbol W i w) := by
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · simp [codiffSelfDualSymbol, sumSelfDualTensorMap, orthogonalSumProd]
  · ext a
    simp [codiffSelfDualSymbol, sumSelfDualTensorMap, orthogonalSumProd, cotangentTensorMap_one_apply, selfDualTensorMap_one_apply, piLpCLM_apply, piLpProj_apply, map_sum, map_smul]

theorem codiffSelfDualSymbolAdjoint_sumSelfDualTensorMap (κ : W →L[ℝ] W') (i : Fin 4) (b : OrthogonalSum W (SelfDualTensor W)) :
    codiffSelfDualSymbolAdjoint W' i (sumSelfDualTensorMap κ b) = pullbackTensorMap 1 κ (codiffSelfDualSymbolAdjoint W i b) := by
  ext j
  rw [cotangentTensorMap_one_apply]
  by_cases h : i = j
  · subst h; simp [codiffSelfDualSymbolAdjoint, sumSelfDualTensorMap, orthogonalSumProd, selfDualTensorMap_one_apply, piLpCLM_apply, piLpProj_apply, map_sum, map_smul]
  · simp [codiffSelfDualSymbolAdjoint, sumSelfDualTensorMap, orthogonalSumProd, selfDualTensorMap_one_apply, piLpCLM_apply, piLpProj_apply, map_sum, map_smul, h]

theorem hasParallelAnticommutingSymbol_neg {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'} {γ : Fin 4 → W →L[ℝ] W'}
    {γs : Fin 4 → W' →L[ℝ] W} (h : HasParallelAnticommutingSymbol e U Γ Γ' γ γs) :
    HasParallelAnticommutingSymbol e U Γ Γ' (fun i => -γ i) (fun i => -γs i) where
  inner_apply_eq_inner_adjoint i v w := by simp [inner_neg_left, inner_neg_right, h.inner_apply_eq_inner_adjoint]
  adjoint_comp_add_adjoint_comp i j v := by simpa using h.adjoint_comp_add_adjoint_comp i j v
  comp_adjoint_add_comp_adjoint i j w := by simpa using h.comp_adjoint_add_comp_adjoint i j w
  symbol_isParallel := by
    have hs : principalSymbol (fun i => -γ i) = -principalSymbol γ := by
      ext w : 1; simp [principalSymbol_apply, Finset.sum_neg_distrib]
    refine ⟨contDiffOn_const, fun x hx i => ?_⟩
    have := h.symbol_isParallel.frameDeriv_add_comp_eq_comp x hx i
    simp only [Frame.directionalDeriv_const, zero_add] at this ⊢
    rw [hs, ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp, this]

theorem isParallel_congr {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'} {κ κ' : RealFourSpace → W →L[ℝ] W'}
    (h : IsParallel e U Γ Γ' κ) (hk : ∀ x, κ x = κ' x) : IsParallel e U Γ Γ' κ' := by
  have : κ = κ' := funext hk
  subst this; exact h

theorem isParallel_add {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'} {κ κ' : RealFourSpace → W →L[ℝ] W'}
    (hU : IsOpen U) (h : IsParallel e U Γ Γ' κ) (h' : IsParallel e U Γ Γ' κ') :
    IsParallel e U Γ Γ' fun x => κ x + κ' x := by
  refine ⟨h.contDiffOn.add h'.contDiffOn, fun x hx i => ?_⟩
  have d1 : DifferentiableAt ℝ κ x :=
    (h.contDiffOn.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  have d2 : DifferentiableAt ℝ κ' x :=
    (h'.contDiffOn.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  rw [Frame.directionalDeriv_add d1 d2, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
    ← h.frameDeriv_add_comp_eq_comp x hx i, ← h'.frameDeriv_add_comp_eq_comp x hx i]
  abel

end
end DeformationOperatorAlgebra
end MonopoleEquations
