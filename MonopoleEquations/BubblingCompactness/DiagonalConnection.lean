import MonopoleEquations.BubblingCompactness.CovariantDerivativeLinearIsometryChange
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BlowUpRescaling

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

def diagonalTensorMapCLM : (W →L[ℝ] W) →L[ℝ] (CotangentTensor (CotangentTensor W) →L[ℝ] CotangentTensor (CotangentTensor W)) :=
  LinearMap.toContinuousLinearMap
  { toFun := fun κ => pullbackTensorMap 1 (pullbackTensorMap 1 κ)
    map_add' := fun κ κ' => by
      refine ContinuousLinearMap.ext fun w => PiLp.ext fun i => PiLp.ext fun j => ?_
      simp only [ContinuousLinearMap.add_apply, PiLp.add_apply, cotangentTensorMap_one_apply]
    map_smul' := fun c κ => by
      refine ContinuousLinearMap.ext fun w => PiLp.ext fun i => PiLp.ext fun j => ?_
      simp only [ContinuousLinearMap.smul_apply, PiLp.smul_apply, cotangentTensorMap_one_apply, RingHom.id_apply] }

theorem diagonalTensorMapCLM_apply (κ : W →L[ℝ] W) (w : CotangentTensor (CotangentTensor W)) (i j : Fin 4) : diagonalTensorMapCLM κ w i j = κ (w i j) := by
  show pullbackTensorMap 1 (pullbackTensorMap 1 κ) w i j = κ (w i j)
  rw [cotangentTensorMap_one_apply, cotangentTensorMap_one_apply]

def diagonalConnection (Γ : Connection W) : Connection (CotangentTensor (CotangentTensor W)) := fun x i => diagonalTensorMapCLM (Γ x i)

theorem contDiffOn_diagonalConnection {Γ : Connection W} {U : Set RealFourSpace} (hΓ : ContDiffOn ℝ ∞ Γ U) : ContDiffOn ℝ ∞ (diagonalConnection Γ) U :=
  contDiffOn_pi.2 fun i => by
    show ContDiffOn ℝ ∞ (fun x => diagonalTensorMapCLM (Γ x i)) U
    exact diagonalTensorMapCLM.contDiff.comp_contDiffOn (contDiffOn_pi.1 hΓ i)

theorem iteratedCovariantDerivAlong_diagonalConnection_apply {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {G : RealFourSpace → CotangentTensor (CotangentTensor W)}
    (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hG : ContDiffOn ℝ ∞ G U) :
    ∀ (I : List (Fin 4)), ∀ x ∈ U, ∀ a b, iteratedCovariantDerivAlong e (diagonalConnection Γ) I G x a b = iteratedCovariantDerivAlong e Γ I (fun y => G y a b) x
  | [] => fun _ _ _ _ => rfl
  | i :: I => by
    intro x hx a b
    have ih := iteratedCovariantDerivAlong_diagonalConnection_apply he hΓ hG I
    have hH : DifferentiableAt ℝ (iteratedCovariantDerivAlong e (diagonalConnection Γ) I G) x :=
      ((BlowUpRescaling.contDiffOn_iteratedCovariantDerivAlong he (contDiffOn_diagonalConnection hΓ) hG I).contDiffAt (he.isOpen.mem_nhds hx)).differentiableAt
        (by simp)
    have hev : (fun y => iteratedCovariantDerivAlong e (diagonalConnection Γ) I G y a b) =ᶠ[𝓝 x] iteratedCovariantDerivAlong e Γ I (fun y => G y a b) :=
      Filter.eventually_of_mem (he.isOpen.mem_nhds hx) fun y hy => ih y hy a b
    have hπ : fderiv ℝ (fun y => iteratedCovariantDerivAlong e (diagonalConnection Γ) I G y a b) x =
        (cotangentTensorEntry W a b).comp (fderiv ℝ (iteratedCovariantDerivAlong e (diagonalConnection Γ) I G) x) :=
      ((cotangentTensorEntry W a b).hasFDerivAt.comp x hH.hasFDerivAt).fderiv
    show covariantDerivAlong e (diagonalConnection Γ) i (iteratedCovariantDerivAlong e (diagonalConnection Γ) I G) x a b = covariantDerivAlong e Γ i (iteratedCovariantDerivAlong e Γ I (fun y => G y a b)) x
    simp only [covariantDerivAlong, Frame.directionalDeriv]
    rw [← hev.fderiv_eq, hπ, ← ih x hx a b]
    simp [diagonalConnection, diagonalTensorMapCLM_apply, cotangentTensorEntry]

theorem iteratedCovariantDerivNormSq_diagonalConnection {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {G : RealFourSpace → CotangentTensor (CotangentTensor W)}
    (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hG : ContDiffOn ℝ ∞ G U) (k : ℕ) {x : RealFourSpace}
    (hx : x ∈ U) : iteratedCovariantDerivNormSq e (diagonalConnection Γ) k G x = ∑ a, ∑ b, iteratedCovariantDerivNormSq e Γ k (fun y => G y a b) x := by
  unfold iteratedCovariantDerivNormSq
  have h : ∀ I : Fin k → Fin 4, ‖iteratedCovariantDerivAlong e (diagonalConnection Γ) (List.ofFn I) G x‖ ^ 2 =
      ∑ a, ∑ b, ‖iteratedCovariantDerivAlong e Γ (List.ofFn I) (fun y => G y a b) x‖ ^ 2 := fun I => by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [iteratedCovariantDerivAlong_diagonalConnection_apply he hΓ hG _ x hx a b]
  simp only [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
end

end BlowUpRescaling
end MonopoleEquations
