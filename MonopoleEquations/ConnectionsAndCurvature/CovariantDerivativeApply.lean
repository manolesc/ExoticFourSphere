import MonopoleEquations.ConnectionsAndCurvature.FrameStructureCoefficients
import MonopoleEquations.ConnectionsAndCurvature.SelfDualTensorsAndGaugeFields
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] {e : Frame} {U U' : Set RealFourSpace} {x : RealFourSpace}
  {Γ : Connection W} {Γ' : Connection W'} {u v : RealFourSpace → W}

@[simp] theorem Connection.cotangentTensor_apply (Γ : Connection W) (e : Frame) (x : RealFourSpace) (i j : Fin 4) (w : CotangentTensor W) :
    Γ.cotangentTensor e x i w j = Γ x i (w j) - ∑ k, e.connectionCoeff i j k x • w k := by
  simp [Connection.cotangentTensor, piLpCLM_apply, piLpProj_apply]
@[simp] theorem Connection.cotangentTensorPow_apply (Γ : Connection W) (e : Frame) (k : ℕ) (x : RealFourSpace) (i : Fin 4) (w : MonopoleEquations.CotangentTensorPow k W)
    (I : Fin k → Fin 4) : Γ.cotangentTensorPow e k x i w I =
      Γ x i (w I) - ∑ a : Fin k, ∑ m, e.connectionCoeff i (I a) m x • w (Function.update I a m) := by
  simp [Connection.cotangentTensorPow, piLpCLM_apply, piLpProj_apply]
@[simp] theorem covariantDeriv_apply (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace) (i : Fin 4) :
    covariantDeriv e Γ u x i = covariantDerivAlong e Γ i u x := rfl
@[simp] theorem iteratedCovariantDerivTensor_zero_apply (e : Frame) (Γ : Connection W) (u : RealFourSpace → W) (x : RealFourSpace) (I : Fin 0 → Fin 4) :
    iteratedCovariantDerivTensor e Γ 0 u x I = u x := rfl
theorem iteratedCovariantDeriv_succ_apply (e : Frame) (Γ : Connection W) (k : ℕ) (u : RealFourSpace → W) (x : RealFourSpace)
    (I : Fin (k + 1) → Fin 4) :
    iteratedCovariantDerivTensor e Γ (k + 1) u x I = covariantDerivAlong e (Γ.cotangentTensorPow e k) (I 0) (iteratedCovariantDerivTensor e Γ k u) x (Fin.tail I) := rfl
@[simp] theorem cotangentTensorMap_apply (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') (w : CotangentTensor W) (i : Fin 4) :
    pullbackTensorMap O κ w i = ∑ j, O (EuclideanSpace.single i 1) j • κ (w j) := by
  simp [pullbackTensorMap, piLpCLM_apply, piLpProj_apply]
theorem cotangentTensorMap_one_apply (κ : W →L[ℝ] W') (w : CotangentTensor W) (i : Fin 4) : pullbackTensorMap 1 κ w i = κ (w i) := by
  simp [cotangentTensorMap_apply, ite_smul]
@[simp] theorem iteratedTensorMap_apply (k : ℕ) (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') (w : CotangentTensorPow k W)
    (I : Fin k → Fin 4) : iteratedTensorMap k O κ w I =
      ∑ J : Fin k → Fin 4, (∏ a, O (EuclideanSpace.single (I a) 1) (J a)) • κ (w J) := by
  simp [iteratedTensorMap, piLpCLM_apply, piLpProj_apply]
theorem iteratedTensorMap_one_apply (k : ℕ) (κ : W →L[ℝ] W') (w : CotangentTensorPow k W) (I : Fin k → Fin 4) :
    iteratedTensorMap k 1 κ w I = κ (w I) := by
  rw [iteratedTensorMap_apply, Finset.sum_eq_single I]
  · simp
  · intro J _ hJ
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hJ
    rw [Finset.prod_eq_zero (Finset.mem_univ a), zero_smul]
    simp [ha]
  · simp
@[simp] theorem principalSymbol_apply (γ : Fin 4 → (W →L[ℝ] W')) (w : CotangentTensor W) : principalSymbol γ w = ∑ i, γ i (w i) := by
  simp [principalSymbol, piLpProj_apply]
theorem firstOrderOperator_eq_principalSymbol (γ : Fin 4 → (W →L[ℝ] W')) : covariantFirstOrderOperator e Γ γ u x = principalSymbol γ (covariantDeriv e Γ u x) := by
  simp [covariantFirstOrderOperator, principalSymbol_apply]
@[simp] theorem cotangentTensorEntry_apply (i j : Fin 4) (B : CotangentTensor (CotangentTensor W)) : cotangentTensorEntry W i j B = B i j := rfl
@[simp] theorem antisymmetrize_apply (B : CotangentTensor (CotangentTensor W)) (i j : Fin 4) : antisymmetrize W B i j = B i j - B j i := rfl
@[simp] theorem orthogonalSumProd_fst {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : A →L[ℝ] W)
    (g : A →L[ℝ] W') (a : A) : (orthogonalSumProd f g a).fst = f a := rfl
@[simp] theorem orthogonalSumProd_snd {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : A →L[ℝ] W)
    (g : A →L[ℝ] W') (a : A) : (orthogonalSumProd f g a).snd = g a := rfl
@[simp] theorem orthogonalSumFst_apply (w : OrthogonalSum W W') : orthogonalSumFst W W' w = w.fst := rfl
@[simp] theorem orthogonalSumSnd_apply (w : OrthogonalSum W W') : orthogonalSumSnd W W' w = w.snd := rfl
theorem sq_norm_covariantDeriv_eq_sum : ‖covariantDeriv e Γ u x‖ ^ 2 = ∑ i, ‖covariantDerivAlong e Γ i u x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  rfl
theorem norm_iteratedCovariantDeriv_zero : ‖iteratedCovariantDerivTensor e Γ 0 u x‖ = ‖u x‖ := by
  rw [PiLp.norm_eq_of_L2]
  simp [Real.sqrt_sq (norm_nonneg _)]
theorem covariantDerivAlong_cotangentTensor_apply {w : RealFourSpace → CotangentTensor W} (hw : DifferentiableAt ℝ w x) (i j : Fin 4) :
    covariantDerivAlong e (Γ.cotangentTensor e) i w x j = covariantDerivAlong e Γ i (fun y => w y j) x - ∑ k, e.connectionCoeff i j k x • w x k := by
  have h : covariantDerivAlong e (Γ.cotangentTensor e) i w x j = e.directionalDeriv i w x j + Γ.cotangentTensor e x i (w x) j := rfl
  rw [h, Frame.directionalDeriv_piLp_apply hw, Connection.cotangentTensor_apply, ← add_sub_assoc]
  rfl
theorem secondCovariantDeriv_apply (hu : DifferentiableAt ℝ (covariantDeriv e Γ u) x) (i j : Fin 4) : iteratedCovariantDerivTwo e Γ u x i j =
    covariantDerivAlong e Γ i (covariantDerivAlong e Γ j u) x - ∑ k, e.connectionCoeff i j k x • covariantDerivAlong e Γ k u x :=
  covariantDerivAlong_cotangentTensor_apply hu i j
theorem traceSecondCovariantDeriv_eq_sum : divCovariantDeriv e Γ u x = ∑ i, iteratedCovariantDerivTwo e Γ u x i i := rfl

end MonopoleEquations
