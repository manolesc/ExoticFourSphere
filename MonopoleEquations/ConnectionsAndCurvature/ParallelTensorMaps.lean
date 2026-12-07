import MonopoleEquations.ConnectionsAndCurvature.IsometryFrameChangeEntries
import MonopoleEquations.ConnectionsAndCurvature.FinsetSumProductUpdate
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace IsometryCovariantPullback
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

section
variable {U : Set RealFourSpace} {O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {κ : RealFourSpace → (W →L[ℝ] W')}

theorem contDiffOn_entry (hO : ContDiffOn ℝ ∞ O U) (m n : Fin 4) :
    ContDiffOn ℝ ∞ (fun y => O y (EuclideanSpace.single m (1 : ℝ)) n) U :=
  ((piLpProj ℝ n).comp (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single m (1 : ℝ)))).contDiff.comp_contDiffOn hO

theorem contDiffOn_cotangentTensorMap (hO : ContDiffOn ℝ ∞ O U) (hκ : ContDiffOn ℝ ∞ κ U) :
    ContDiffOn ℝ ∞ (fun y => pullbackTensorMap (O y) (κ y)) U := by
  unfold pullbackTensorMap
  apply contDiffOn_piLpCLM; intro i
  apply ContDiffOn.sum; intro j _
  exact (contDiffOn_entry hO i j).smul (hκ.clm_comp contDiffOn_const)

theorem contDiffOn_iteratedTensorMap (k : ℕ) (hO : ContDiffOn ℝ ∞ O U) (hκ : ContDiffOn ℝ ∞ κ U) :
    ContDiffOn ℝ ∞ (fun y => iteratedTensorMap k (O y) (κ y)) U := by
  unfold iteratedTensorMap
  apply contDiffOn_piLpCLM; intro I
  apply ContDiffOn.sum; intro J _
  exact (contDiffOn_prod fun a _ => contDiffOn_entry hO (I a) (J a)).smul (hκ.clm_comp contDiffOn_const)
end

section
variable {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {x : RealFourSpace}

theorem directionalDeriv_cotangentTensorMap_id_apply [Fact LocalIsometryNaturality] (hI : e.IsLocalIsometry U e' U' ψ O) (hx : x ∈ U) (i : Fin 4) (w : CotangentTensor W)
    (m : Fin 4) : e.directionalDeriv i (fun y => pullbackTensorMap (O y) (1 : W →L[ℝ] W)) x w m =
      ∑ j, e.directionalDeriv i (fun y => O y (EuclideanSpace.single m (1 : ℝ)) j) x • w j := by
  have hs := contDiffOn_cotangentTensorMap (κ := fun _ => (1 : W →L[ℝ] W)) ((Fact.out : LocalIsometryNaturality).contDiffOn_frameChange hI) contDiffOn_const
  rw [directionalDeriv_apply_of_differentiableAt (hI.source_smoothOn.differentiableAt hs hx), Frame.directionalDeriv_piLp_apply ((hI.source_smoothOn.differentiableAt hs hx).clm_apply (differentiableAt_const _))]
  simp only [cotangentTensorMap_apply, ContinuousLinearMap.one_apply]
  rw [Frame.directionalDeriv_sum (f := fun j y => O y (EuclideanSpace.single m (1 : ℝ)) j • w j) _
    (fun j _ => ((differentiableAt_frameChange_entry hI hx m j).smul (differentiableAt_const _)))]
  simp [Frame.directionalDeriv_smul (differentiableAt_frameChange_entry hI hx m _) (differentiableAt_const _)]

theorem isParallel_cotangentTensorMap_id [Fact LocalIsometryNaturality] (hI : e.IsLocalIsometry U e' U' ψ O) (Γ' : Connection W') :
    IsParallel e U ((Γ'.cotangentTensor e').pullback ψ O) ((Γ'.pullback ψ O).cotangentTensor e) (fun x => pullbackTensorMap (O x) 1) := by
  refine ⟨contDiffOn_cotangentTensorMap ((Fact.out : LocalIsometryNaturality).contDiffOn_frameChange hI) contDiffOn_const, fun x hx i => ?_⟩
  ext w m
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, PiLp.add_apply,
    directionalDeriv_cotangentTensorMap_id_apply hI hx, directionalDeriv_frameChange_entry_eq_connectionCoeff hI hx, Connection.cotangentTensor_apply, cotangentTensorMap_apply, ContinuousLinearMap.one_apply, Connection.pullback,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.smul_apply, Connection.cotangentTensor_apply, map_sum, map_smul, sub_smul,
    Finset.sum_sub_distrib, Finset.sum_smul, smul_sub, Finset.smul_sum, smul_smul, PiLp.sub_apply,
    WithLp.ofLp_sub, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
  conv_lhs => enter [1, 1]; rw [Finset.sum_comm]
  conv_lhs => enter [2, 1]; rw [Finset.sum_comm]
  conv_lhs => enter [1, 2]; rw [Finset.sum_comm]
  conv_lhs => enter [1, 2, 2, b]; rw [Finset.sum_comm]
  conv_lhs => enter [1, 2]; rw [Finset.sum_comm]
  simp only [mul_assoc, mul_comm, mul_left_comm]
  abel

theorem directionalDeriv_prod {ι : Type} [Fintype ι] [DecidableEq ι] {g : ι → RealFourSpace → ℝ}
    (hg : ∀ a, DifferentiableAt ℝ (g a) x) (i : Fin 4) :
    e.directionalDeriv i (fun y => ∏ a, g a y) x = ∑ a, (∏ b ∈ Finset.univ.erase a, g b x) * e.directionalDeriv i (g a) x := by
  unfold Frame.directionalDeriv
  rw [fderiv_finsetProd (fun a _ => hg a)]
  simp

theorem directionalDeriv_iteratedTensorMap_id_apply [Fact LocalIsometryNaturality] (hI : e.IsLocalIsometry U e' U' ψ O) (hx : x ∈ U) (k : ℕ) (i : Fin 4)
    (w : CotangentTensorPow k W) (I : Fin k → Fin 4) : e.directionalDeriv i (fun y => iteratedTensorMap k (O y) (1 : W →L[ℝ] W)) x w I =
      ∑ J : Fin k → Fin 4, (∑ a, (∏ b ∈ Finset.univ.erase a,
          O x (EuclideanSpace.single (I b) (1 : ℝ)) (J b)) *
        e.directionalDeriv i (fun y => O y (EuclideanSpace.single (I a) (1 : ℝ)) (J a)) x) • w J := by
  have hs := contDiffOn_iteratedTensorMap k (κ := fun _ => (1 : W →L[ℝ] W)) ((Fact.out : LocalIsometryNaturality).contDiffOn_frameChange hI) contDiffOn_const
  rw [directionalDeriv_apply_of_differentiableAt (hI.source_smoothOn.differentiableAt hs hx), Frame.directionalDeriv_piLp_apply ((hI.source_smoothOn.differentiableAt hs hx).clm_apply (differentiableAt_const _))]
  simp only [iteratedTensorMap_apply, ContinuousLinearMap.one_apply]
  have hp : ∀ J : Fin k → Fin 4, DifferentiableAt ℝ
      (fun y => ∏ a, O y (EuclideanSpace.single (I a) (1 : ℝ)) (J a)) x :=
    fun J => hI.source_smoothOn.differentiableAt (contDiffOn_prod fun a _ => contDiffOn_entry ((Fact.out : LocalIsometryNaturality).contDiffOn_frameChange hI) (I a) (J a)) hx
  rw [Frame.directionalDeriv_sum (f := fun J y => (∏ a, O y (EuclideanSpace.single (I a) (1 : ℝ)) (J a)) • w J) _
    (fun J _ => ((hp J).smul (differentiableAt_const _)))]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Frame.directionalDeriv_smul (hp J) (differentiableAt_const _), directionalDeriv_prod (fun a => differentiableAt_frameChange_entry hI hx (I a) (J a))]
  simp

theorem isParallel_iteratedTensorMap_id [Fact LocalIsometryNaturality] (hI : e.IsLocalIsometry U e' U' ψ O) (Γ' : Connection W') (k : ℕ) :
    IsParallel e U ((Γ'.cotangentTensorPow e' k).pullback ψ O) ((Γ'.pullback ψ O).cotangentTensorPow e k) (fun x => iteratedTensorMap k (O x) 1) := by
  refine ⟨contDiffOn_iteratedTensorMap k ((Fact.out : LocalIsometryNaturality).contDiffOn_frameChange hI) contDiffOn_const, fun x hx i => ?_⟩
  ext w I
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, PiLp.add_apply,
    directionalDeriv_iteratedTensorMap_id_apply hI hx, directionalDeriv_frameChange_entry_eq_connectionCoeff hI hx, Connection.cotangentTensorPow_apply, iteratedTensorMap_apply, ContinuousLinearMap.one_apply, Connection.pullback,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    Connection.cotangentTensorPow_apply, PiLp.sub_apply]
  have key := sum_prod_update_smul_eq_neg_sum k (fun j m => O x (EuclideanSpace.single m (1 : ℝ)) j) (fun m p => e.connectionCoeff i m p x)
    (fun l j n => e'.connectionCoeff l j n (ψ x))
    (fun l => O x (EuclideanSpace.single i (1 : ℝ)) l) (fun J => w J) I
  simp only [smul_sub, Finset.sum_sub_distrib]
  rw [sum_smul_sum_smul_comm]
  rw [← sub_eq_zero] at key ⊢
  rw [← key]
  abel

theorem isParallel_cotangentTensorMap_and_iteratedTensorMap [Fact LocalIsometryNaturality] [Fact ParallelMapProperties] {Γ : Connection W} {Γ' : Connection W'} {κ : RealFourSpace → (W' →L[ℝ] W)}
    (hI : e.IsLocalIsometry U e' U' ψ O) (hκ : IsParallel e U (Γ'.pullback ψ O) Γ κ) :
    IsParallel e U ((Γ'.cotangentTensor e').pullback ψ O) (Γ.cotangentTensor e) (fun x => pullbackTensorMap (O x) (κ x)) ∧
      ∀ k, IsParallel e U ((Γ'.cotangentTensorPow e' k).pullback ψ O) (Γ.cotangentTensorPow e k) fun x => iteratedTensorMap k (O x) (κ x) := by
  have hU := hI.source_smoothOn.isOpen
  obtain ⟨h1, h2⟩ := (Fact.out : ParallelMapProperties).isParallel_cotangentTensorMap hU hκ
  constructor
  · have c := (Fact.out : ParallelMapProperties).isParallel_comp hU (isParallel_cotangentTensorMap_id hI Γ') h1
    have hf : (fun x => pullbackTensorMap (1 : RealFourSpace →L[ℝ] RealFourSpace) (κ x) ∘L pullbackTensorMap (O x) (1 : W' →L[ℝ] W')) =
        fun x => pullbackTensorMap (O x) (κ x) := by
      funext x; rw [((Fact.out : LocalIsometryNaturality).cotangentTensorMap_comp 1 (O x) (κ x) 1).1]
      congr 1 <;> exact ContinuousLinearMap.ext fun _ => rfl
    rwa [hf] at c
  · intro k
    have c := (Fact.out : ParallelMapProperties).isParallel_comp hU (isParallel_iteratedTensorMap_id hI Γ' k) (h2 k)
    have hf : (fun x => iteratedTensorMap k (1 : RealFourSpace →L[ℝ] RealFourSpace) (κ x) ∘L iteratedTensorMap k (O x) (1 : W' →L[ℝ] W')) =
        fun x => iteratedTensorMap k (O x) (κ x) := by
      funext x; rw [((Fact.out : LocalIsometryNaturality).cotangentTensorMap_comp 1 (O x) (κ x) 1).2 k]
      congr 1 <;> exact ContinuousLinearMap.ext fun _ => rfl
    rwa [hf] at c
end

end IsometryCovariantPullback
end MonopoleEquations
