import MonopoleEquations.ConnectionsAndCurvature.ProductRuleIdentities
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace TensorPowerRebracketing
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem norm_piLp_curry_eq {ι κ γ : Type} [Fintype ι] [Fintype κ] [Fintype γ] (σ : ι × κ ≃ γ)
    (w : PiLp 2 (fun _ : γ => W)) (v : PiLp 2 (fun _ : ι => PiLp 2 (fun _ : κ => W)))
    (h : ∀ i j, v i j = w (σ (i, j))) : ‖v‖ = ‖w‖ := by
  have hsq : ‖v‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp_rw [PiLp.norm_sq_eq_of_L2, h]
    rw [← Fintype.sum_prod_type']
    exact σ.sum_comp (fun g => ‖w g‖ ^ 2)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

theorem surjective_piLp_curry {ι κ γ : Type} [Fintype ι] [Fintype κ] [Fintype γ] (σ : ι × κ ≃ γ)
    (T : PiLp 2 (fun _ : γ => W) → PiLp 2 (fun _ : ι => PiLp 2 (fun _ : κ => W)))
    (h : ∀ w i j, T w i j = w (σ (i, j))) : Function.Surjective T := by
  intro v
  refine ⟨WithLp.toLp 2 fun g => v (σ.symm g).1 (σ.symm g).2, ?_⟩
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  rw [h]
  simp

def finConsEquiv (k : ℕ) : Fin 4 × (Fin k → Fin 4) ≃ (Fin (k + 1) → Fin 4) where
  toFun p := Fin.cons p.1 p.2
  invFun J := (J 0, Fin.tail J)
  left_inv p := by simp
  right_inv J := Fin.cons_self_tail J

def finSnocEquiv (k : ℕ) : (Fin k → Fin 4) × Fin 4 ≃ (Fin (k + 1) → Fin 4) where
  toFun p := Fin.snoc (α := fun _ => Fin 4) p.1 p.2
  invFun J := (Fin.init J, J (Fin.last k))
  left_inv p := by simp [Fin.init_snoc, Fin.snoc_last]
  right_inv J := Fin.snoc_init_self J

def finAppendEquiv (k l : ℕ) : (Fin k → Fin 4) × (Fin l → Fin 4) ≃ (Fin (k + l) → Fin 4) where
  toFun p := Fin.append p.1 p.2
  invFun J := (fun a => J (Fin.castAdd l a), fun b => J (Fin.natAdd k b))
  left_inv p := by
    refine Prod.ext (funext fun a => ?_) (funext fun b => ?_) <;> simp [Fin.append_left, Fin.append_right]
  right_inv J := Fin.append_castAdd_natAdd

theorem cotangentTensorPowCons_apply (k : ℕ) (w : CotangentTensorPow (k + 1) W) (i : Fin 4) (I : Fin k → Fin 4) :
    cotangentTensorPowCons W k w i I = w (Fin.cons i I) := rfl
theorem cotangentTensorPowSnoc_apply (k : ℕ) (w : CotangentTensorPow (k + 1) W) (I : Fin k → Fin 4) (j : Fin 4) :
    cotangentTensorPowSnoc W k w I j = w (Fin.snoc (α := fun _ => Fin 4) I j) := rfl
theorem cotangentTensorPowAppend_apply (k l : ℕ) (w : CotangentTensorPow (k + l) W) (I : Fin k → Fin 4) (J : Fin l → Fin 4) :
    cotangentTensorPowAppend W k l w I J = w (Fin.append I J) := rfl

theorem norm_eq_and_surjective_rebracketing (k l : ℕ) :
    (∀ w, ‖cotangentTensorPowCons W k w‖ = ‖w‖) ∧ (∀ w, ‖cotangentTensorPowSnoc W k w‖ = ‖w‖) ∧ (∀ w, ‖cotangentTensorPowAppend W k l w‖ = ‖w‖) ∧
    Function.Surjective (cotangentTensorPowCons W k) ∧ Function.Surjective (cotangentTensorPowSnoc W k) ∧
    Function.Surjective (cotangentTensorPowAppend W k l) :=
  ⟨fun w => norm_piLp_curry_eq (finConsEquiv k) w _ fun _ _ => rfl,
   fun w => norm_piLp_curry_eq (finSnocEquiv k) w _ fun _ _ => rfl,
   fun w => norm_piLp_curry_eq (finAppendEquiv k l) w _ fun _ _ => rfl,
   surjective_piLp_curry (finConsEquiv k) _ fun _ _ _ => rfl,
   surjective_piLp_curry (finSnocEquiv k) _ fun _ _ _ => rfl,
   surjective_piLp_curry (finAppendEquiv k l) _ fun _ _ _ => rfl⟩

theorem cotangentTensorPowCons_iteratedCovariantDerivTensor (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (k : ℕ) (x : RealFourSpace) :
    cotangentTensorPowCons W k (iteratedCovariantDerivTensor e Γ (k + 1) u x) = covariantDeriv e (Γ.cotangentTensorPow e k) (iteratedCovariantDerivTensor e Γ k u) x := by
  refine PiLp.ext fun i => PiLp.ext fun I => ?_
  rw [cotangentTensorPowCons_apply, iteratedCovariantDeriv_succ_apply, Fin.cons_zero, Fin.tail_cons]
  rfl

end TensorPowerRebracketing
end MonopoleEquations
