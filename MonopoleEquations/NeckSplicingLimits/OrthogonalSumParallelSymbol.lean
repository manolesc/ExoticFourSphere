import MonopoleEquations.NeckSplicingLimits.LocalControlHypotheses
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped ContDiff Topology RealInnerProductSpace Quaternion
noncomputable section
namespace MonopoleEquations
namespace ParallelSymbolTransformation
variable {W1 W2 X1 X2 : Type} [NormedAddCommGroup W1] [InnerProductSpace ℝ W1]
  [NormedAddCommGroup W2] [InnerProductSpace ℝ W2] [NormedAddCommGroup X1] [InnerProductSpace ℝ X1]
  [NormedAddCommGroup X2] [InnerProductSpace ℝ X2]

theorem orthogonalSum_fst_sum {κ : Type} (s : Finset κ) (f : κ → OrthogonalSum W1 W2) :
    (∑ j ∈ s, f j).fst = ∑ j ∈ s, (f j).fst := map_sum (orthogonalSumFst W1 W2) f s
theorem orthogonalSum_snd_sum {κ : Type} (s : Finset κ) (f : κ → OrthogonalSum W1 W2) :
    (∑ j ∈ s, f j).snd = ∑ j ∈ s, (f j).snd := map_sum (orthogonalSumSnd W1 W2) f s
theorem orthogonalSum_fst_smul (c : ℝ) (v : OrthogonalSum W1 W2) : (c • v).fst = c • v.fst := map_smul (orthogonalSumFst W1 W2) c v
theorem orthogonalSum_snd_smul (c : ℝ) (v : OrthogonalSum W1 W2) : (c • v).snd = c • v.snd := map_smul (orthogonalSumSnd W1 W2) c v
theorem orthogonalSum_ext {a b : OrthogonalSum W1 W2} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b :=
  (WithLp.ext_iff 2).2 (Prod.ext h1 h2)

theorem pullback_orthogonalSum (Γ1 : Connection W1) (Γ2 : Connection W2) (ψ : RealFourSpace → RealFourSpace) (O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) :
    (Γ1.orthogonalSum Γ2).pullback ψ O = (Γ1.pullback ψ O).orthogonalSum (Γ2.pullback ψ O) := by
  funext x i
  ext1 v
  refine orthogonalSum_ext ?_ ?_
  · simp [Connection.pullback, Connection.orthogonalSum, orthogonalSum_fst_sum]
  · simp [Connection.pullback, Connection.orthogonalSum, orthogonalSum_snd_sum]

variable {e : Frame} {U : Set RealFourSpace}

theorem isParallel_add {Γ : Connection W1} {Γ' : Connection X1} {κ κ' : RealFourSpace → (W1 →L[ℝ] X1)} (hU : IsOpen U)
    (h : IsParallel e U Γ Γ' κ) (h' : IsParallel e U Γ Γ' κ') : IsParallel e U Γ Γ' fun x => κ x + κ' x := by
  refine ⟨h.contDiffOn.add h'.contDiffOn, fun x hx i => ?_⟩
  have d1 : DifferentiableAt ℝ κ x := (h.contDiffOn.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have d2 : DifferentiableAt ℝ κ' x := (h'.contDiffOn.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  rw [Frame.directionalDeriv_add d1 d2, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, ← h.frameDeriv_add_comp_eq_comp x hx i,
    ← h'.frameDeriv_add_comp_eq_comp x hx i]
  abel

theorem isParallel_orthogonalSum_map (hPA : ParallelMapProperties) (hU : IsOpen U) {Γ1 : Connection W1} {Γ2 : Connection W2} {Γ1' : Connection X1}
    {Γ2' : Connection X2} {κ1 : RealFourSpace → (W1 →L[ℝ] X1)} {κ2 : RealFourSpace → (W2 →L[ℝ] X2)}
    (h1 : IsParallel e U Γ1 Γ1' κ1) (h2 : IsParallel e U Γ2 Γ2' κ2) :
    IsParallel e U (Γ1.orthogonalSum Γ2) (Γ1'.orthogonalSum Γ2') fun x => orthogonalSumProd (κ1 x ∘L orthogonalSumFst _ _) (κ2 x ∘L orthogonalSumSnd _ _) := by
  have a := hPA.isParallel_comp hU (hPA.isParallel_comp hU (hPA.isParallel_orthogonalSum_maps e U Γ1 Γ2).1 h1) (hPA.isParallel_orthogonalSum_maps e U Γ1' Γ2').2.2.1
  have b := hPA.isParallel_comp hU (hPA.isParallel_comp hU (hPA.isParallel_orthogonalSum_maps e U Γ1 Γ2).2.1 h2) (hPA.isParallel_orthogonalSum_maps e U Γ1' Γ2').2.2.2
  have c := isParallel_add hU a b
  have hf : (fun x => orthogonalSumProd (κ1 x ∘L orthogonalSumFst _ _) (κ2 x ∘L orthogonalSumSnd _ _)) = fun x =>
      orthogonalSumProd 1 0 ∘L (κ1 x ∘L orthogonalSumFst W1 W2) + orthogonalSumProd 0 1 ∘L (κ2 x ∘L orthogonalSumSnd W1 W2) := by
    funext x; ext1 v; refine orthogonalSum_ext ?_ ?_ <;> simp
  rw [hf]; exact c

theorem principalSymbol_orthogonalSum_comp_cotangentTensorMap (γ1 : Fin 4 → (W1 →L[ℝ] X1)) (γ2 : Fin 4 → (W2 →L[ℝ] X2)) (O : RealFourSpace →L[ℝ] RealFourSpace)
    (a1 : W1 →L[ℝ] W1) (a2 : W2 →L[ℝ] W2) (b1 : X1 →L[ℝ] X1) (b2 : X2 →L[ℝ] X2)
    (h1 : principalSymbol γ1 ∘L pullbackTensorMap O a1 = b1 ∘L principalSymbol γ1) (h2 : principalSymbol γ2 ∘L pullbackTensorMap O a2 = b2 ∘L principalSymbol γ2) :
    principalSymbol (fun i => orthogonalSumProd (γ1 i ∘L orthogonalSumFst W1 W2) (γ2 i ∘L orthogonalSumSnd W1 W2)) ∘L
        pullbackTensorMap O (orthogonalSumProd (a1 ∘L orthogonalSumFst W1 W2) (a2 ∘L orthogonalSumSnd W1 W2)) =
      orthogonalSumProd (b1 ∘L orthogonalSumFst X1 X2) (b2 ∘L orthogonalSumSnd X1 X2) ∘L
        principalSymbol (fun i => orthogonalSumProd (γ1 i ∘L orthogonalSumFst W1 W2) (γ2 i ∘L orthogonalSumSnd W1 W2)) := by
  ext1 c
  have e1 := congrArg (fun L => L (pullbackTensorMap 1 (orthogonalSumFst W1 W2) c)) h1
  have e2 := congrArg (fun L => L (pullbackTensorMap 1 (orthogonalSumSnd W1 W2) c)) h2
  simp only [ContinuousLinearMap.comp_apply, principalSymbol_apply, cotangentTensorMap_apply] at e1 e2
  refine orthogonalSum_ext ?_ ?_
  · simp only [ContinuousLinearMap.comp_apply, principalSymbol_apply, cotangentTensorMap_apply, orthogonalSum_fst_sum, orthogonalSumProd_fst,
      ContinuousLinearMap.comp_apply, orthogonalSumFst_apply, orthogonalSum_fst_smul, map_sum, map_smul]
    simpa [cotangentTensorMap_one_apply, map_sum, map_smul] using e1
  · simp only [ContinuousLinearMap.comp_apply, principalSymbol_apply, cotangentTensorMap_apply, orthogonalSum_snd_sum, orthogonalSumProd_snd,
      ContinuousLinearMap.comp_apply, orthogonalSumSnd_apply, orthogonalSum_snd_smul, map_sum, map_smul]
    simpa [cotangentTensorMap_one_apply, map_sum, map_smul] using e2

end ParallelSymbolTransformation
end MonopoleEquations
