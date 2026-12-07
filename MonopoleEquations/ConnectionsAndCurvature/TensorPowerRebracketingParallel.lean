import MonopoleEquations.ConnectionsAndCurvature.TensorPowerRebracketingEquivs
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace TensorPowerRebracketing
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem isParallel_const {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'} (κ : W →L[ℝ] W')
    (h : ∀ x i w, Γ' x i (κ w) = κ (Γ x i w)) : IsParallel e U Γ Γ' (fun _ => κ) :=
  ⟨contDiffOn_const, fun x _ i => by
    rw [Frame.directionalDeriv_const, zero_add]; exact ContinuousLinearMap.ext fun w => h x i w⟩

theorem cotangentTensor_apply_cotangentTensorPowCons (e : Frame) (Γ : Connection W) (k : ℕ) (x : RealFourSpace) (i : Fin 4) (w : CotangentTensorPow (k + 1) W) :
    (Γ.cotangentTensorPow e k).cotangentTensor e x i (cotangentTensorPowCons W k w) = cotangentTensorPowCons W k (Γ.cotangentTensorPow e (k + 1) x i w) := by
  refine PiLp.ext fun j => PiLp.ext fun I => ?_
  simp [Connection.cotangentTensor_apply, Connection.cotangentTensorPow_apply, cotangentTensorPowCons_apply, Fin.sum_univ_succ, Fin.cons_update,
    Fin.update_cons_zero]
  abel

theorem cotangentTensorPow_apply_cotangentTensorPowSnoc (e : Frame) (Γ : Connection W) (k : ℕ) (x : RealFourSpace) (i : Fin 4) (w : CotangentTensorPow (k + 1) W) :
    (Γ.cotangentTensor e).cotangentTensorPow e k x i (cotangentTensorPowSnoc W k w) = cotangentTensorPowSnoc W k (Γ.cotangentTensorPow e (k + 1) x i w) := by
  refine PiLp.ext fun I => PiLp.ext fun j => ?_
  simp [Connection.cotangentTensor_apply, Connection.cotangentTensorPow_apply, cotangentTensorPowSnoc_apply, Fin.sum_univ_castSucc, Fin.snoc_update,
    Fin.update_snoc_last]
  abel

theorem update_append_castAdd {k l : ℕ} (I : Fin k → Fin 4) (J : Fin l → Fin 4) (a : Fin k)
    (m : Fin 4) : Function.update (Fin.append I J) (Fin.castAdd l a) m =
      Fin.append (Function.update I a m) J := by
  funext c
  refine Fin.addCases (fun a' => ?_) (fun b => ?_) c
  · rw [Fin.append_left, Function.update_apply, Function.update_apply, Fin.append_left]
    simp only [Fin.ext_iff, Fin.val_castAdd]
  · rw [Fin.append_right, Function.update_apply, Fin.append_right]
    have : ¬ (Fin.natAdd k b = Fin.castAdd l a) := by
      simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]; omega
    simp [this]

theorem update_append_natAdd {k l : ℕ} (I : Fin k → Fin 4) (J : Fin l → Fin 4) (b : Fin l)
    (m : Fin 4) : Function.update (Fin.append I J) (Fin.natAdd k b) m =
      Fin.append I (Function.update J b m) := by
  funext c
  refine Fin.addCases (fun a => ?_) (fun b' => ?_) c
  · rw [Fin.append_left, Function.update_apply, Fin.append_left]
    have : ¬ (Fin.castAdd l a = Fin.natAdd k b) := by
      simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]; omega
    simp [this]
  · rw [Fin.append_right, Function.update_apply, Function.update_apply, Fin.append_right]
    simp only [Fin.ext_iff, Fin.val_natAdd, Nat.add_left_cancel_iff]

theorem cotangentTensorPow_apply_cotangentTensorPowAppend (e : Frame) (Γ : Connection W) (k l : ℕ) (x : RealFourSpace) (i : Fin 4) (w : CotangentTensorPow (k + l) W) :
    (Γ.cotangentTensorPow e l).cotangentTensorPow e k x i (cotangentTensorPowAppend W k l w) = cotangentTensorPowAppend W k l (Γ.cotangentTensorPow e (k + l) x i w) := by
  refine PiLp.ext fun I => PiLp.ext fun J => ?_
  simp [Connection.cotangentTensorPow_apply, cotangentTensorPowAppend_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    update_append_castAdd, update_append_natAdd]
  abel

theorem isParallel_rebracketing (e : Frame) (U : Set RealFourSpace) (Γ : Connection W) (k l : ℕ) :
    IsParallel e U (Γ.cotangentTensorPow e (k + 1)) ((Γ.cotangentTensorPow e k).cotangentTensor e) (fun _ => cotangentTensorPowCons W k) ∧
    IsParallel e U (Γ.cotangentTensorPow e (k + 1)) ((Γ.cotangentTensor e).cotangentTensorPow e k) (fun _ => cotangentTensorPowSnoc W k) ∧
    IsParallel e U (Γ.cotangentTensorPow e (k + l)) ((Γ.cotangentTensorPow e l).cotangentTensorPow e k) fun _ => cotangentTensorPowAppend W k l :=
  ⟨isParallel_const _ fun x i w => cotangentTensor_apply_cotangentTensorPowCons e Γ k x i w, isParallel_const _ fun x i w => cotangentTensorPow_apply_cotangentTensorPowSnoc e Γ k x i w,
   isParallel_const _ fun x i w => cotangentTensorPow_apply_cotangentTensorPowAppend e Γ k l x i w⟩

end TensorPowerRebracketing
end MonopoleEquations
