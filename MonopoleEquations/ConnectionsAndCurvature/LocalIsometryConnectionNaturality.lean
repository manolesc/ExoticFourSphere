import MonopoleEquations.ConnectionsAndCurvature.LocalIsometryRotatedConnection
import MonopoleEquations.ConnectionsAndCurvature.LocalIsometryTensorNorm
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace LocalIsometryFrameChange

variable {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {x : RealFourSpace}

theorem continuousLinearMap_ext_of_basis {A B : RealFourSpace →L[ℝ] RealFourSpace}
    (h : ∀ j : Fin 4, A (EuclideanSpace.single j (1 : ℝ) : RealFourSpace)
      = B (EuclideanSpace.single j (1 : ℝ) : RealFourSpace)) : A = B :=
  continuousLinearMap_ext_of_basis_coord fun j m => by rw [h j]

def connectionCoeffDefect (e e' : Frame) (ψ : RealFourSpace → RealFourSpace) (O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) (x : RealFourSpace) (i j k : Fin 4) : ℝ :=
  e.connectionCoeff i j k x - ⟪covariantDerivRotatedBasis e e' ψ O x i j, O x (EuclideanSpace.single k (1 : ℝ) : RealFourSpace)⟫

theorem connectionCoeffDefect_antisymm (h : e.IsLocalIsometry U e' U' ψ O) (hx : x ∈ U) (i j k : Fin 4) :
    connectionCoeffDefect e e' ψ O x i k j = -connectionCoeffDefect e e' ψ O x i j k := by
  have hΓ := pullback_isMetricOn h h.target_smoothOn.isMetricOn_torsionFreeMetricConnection
  have hd : ∀ j, DifferentiableAt ℝ
      (fun y => O y (EuclideanSpace.single j (1 : ℝ) : RealFourSpace)) x := fun j =>
    h.source_smoothOn.differentiableAt ((contDiffOn_frameChange h).clm_apply contDiffOn_const) hx
  have h1 := directionalDeriv_inner_of_isMetricOn (e := e) hΓ hx (hd j) (hd k) i
  have hev : (fun y => ⟪O y (EuclideanSpace.single j (1 : ℝ) : RealFourSpace),
      O y (EuclideanSpace.single k (1 : ℝ) : RealFourSpace)⟫) =ᶠ[𝓝 x]
      fun _ => ⟪(EuclideanSpace.single j (1 : ℝ) : RealFourSpace),
        (EuclideanSpace.single k (1 : ℝ) : RealFourSpace)⟫ :=
    Filter.eventually_of_mem (h.source_smoothOn.isOpen.mem_nhds hx) fun y hy =>
      (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) (O y)).1 (h.norm_frameChange_apply y hy) _ _
  rw [Frame.directionalDeriv_congr hev, Frame.directionalDeriv_const] at h1
  have h2 : ⟪covariantDerivRotatedBasis e e' ψ O x i k, O x (EuclideanSpace.single j (1 : ℝ) : RealFourSpace)⟫
      = -⟪covariantDerivRotatedBasis e e' ψ O x i j, O x (EuclideanSpace.single k (1 : ℝ) : RealFourSpace)⟫ := by
    rw [real_inner_comm]
    unfold covariantDerivRotatedBasis
    linarith
  simp only [connectionCoeffDefect, h2, e.connectionCoeff_swap_right i j k x]
  ring

theorem connectionCoeffDefect_symm (h : e.IsLocalIsometry U e' U' ψ O) (hx : x ∈ U) (i j k : Fin 4) :
    connectionCoeffDefect e e' ψ O x j i k = connectionCoeffDefect e e' ψ O x i j k := by
  have h1 : ⟪covariantDerivRotatedBasis e e' ψ O x i j, O x (EuclideanSpace.single k (1 : ℝ) : RealFourSpace)⟫
      - ⟪covariantDerivRotatedBasis e e' ψ O x j i, O x (EuclideanSpace.single k (1 : ℝ) : RealFourSpace)⟫ = e.structureCoeff i j k x := by
    rw [← inner_sub_left, inner_eq_sum_mul]
    simp only [PiLp.sub_apply, covariantDerivRotatedBasis_sub_swap_eq_sum h hx, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, columns_orthonormal_of_norm_map (h.norm_frameChange_apply x hx)]
    simp
  have h2 := e.connectionCoeff_sub_swap i j k x
  simp only [connectionCoeffDefect]
  linarith

theorem connectionCoeffDefect_eq_zero (h : e.IsLocalIsometry U e' U' ψ O) (hx : x ∈ U) (i j k : Fin 4) :
    connectionCoeffDefect e e' ψ O x i j k = 0 :=
  eq_zero_of_symm_of_antisymm (connectionCoeffDefect e e' ψ O x) (connectionCoeffDefect_antisymm h hx) (connectionCoeffDefect_symm h hx) i j k

theorem torsionFreeMetricConnection_isParallel_pullback (h : e.IsLocalIsometry U e' U' ψ O) : IsParallel e U e.torsionFreeMetricConnection (e'.torsionFreeMetricConnection.pullback ψ O) O := by
  refine ⟨contDiffOn_frameChange h, fun x hx i => continuousLinearMap_ext_of_basis fun j => ?_⟩
  have hd : DifferentiableAt ℝ O x := h.source_smoothOn.differentiableAt (contDiffOn_frameChange h) hx
  have hL := Frame.directionalDeriv_continuousLinearMap (e := e)
    (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single j (1 : ℝ) : RealFourSpace)) hd i
  simp only [ContinuousLinearMap.apply_apply] at hL
  have hX : (e.directionalDeriv i O x + e'.torsionFreeMetricConnection.pullback ψ O x i ∘L O x) (EuclideanSpace.single j (1 : ℝ) : RealFourSpace)
      = covariantDerivRotatedBasis e e' ψ O x i j := by
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ← hL]
    rfl
  rw [hX]
  ext m
  rw [apply_eq_sum_inner_mul_of_isometry (h.norm_frameChange_apply x hx), ContinuousLinearMap.comp_apply, continuousLinearMap_apply_eq_sum_basis]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [torsionFreeMetricConnection_apply]
  have := connectionCoeffDefect_eq_zero h hx i j k
  simp only [connectionCoeffDefect] at this
  rw [show ⟪covariantDerivRotatedBasis e e' ψ O x i j, O x (EuclideanSpace.single k (1 : ℝ) : RealFourSpace)⟫
    = e.connectionCoeff i j k x by linarith]

end LocalIsometryFrameChange

open LocalIsometryFrameChange in
theorem localIsometryNaturality_holds : LocalIsometryNaturality where
  contDiffOn_frameChange := fun h => contDiffOn_frameChange h
  directionalDeriv_comp := fun h _ hx hf i => directionalDeriv_comp h hx hf i
  isParallel_pullback_torsionFreeMetricConnection := fun h => torsionFreeMetricConnection_isParallel_pullback h
  volumeDensity_eq := fun h _ hx => volumeDensity_eq_abs_det_mul h hx
  isMetricOn_pullback := fun h => ⟨fun hΓ => contDiffOn_pullback h hΓ, fun hΓ => pullback_isMetricOn h hΓ⟩
  norm_cotangentTensorMap := fun hO hκ => norm_cotangentTensorMap_apply_and_iterated hO hκ
  cotangentTensorMap_comp := fun O O' κ κ' => cotangentTensorMap_comp_and_iteratedTensorMap_comp O O' κ κ'
  isLocalIsometry_comp := fun h h' => isLocalIsometry_comp h h'

instance instFactLocalIsometryNaturality : Fact LocalIsometryNaturality := ⟨localIsometryNaturality_holds⟩

end MonopoleEquations
