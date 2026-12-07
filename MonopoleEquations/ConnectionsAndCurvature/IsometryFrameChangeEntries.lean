import MonopoleEquations.ConnectionsAndCurvature.CurvatureIdentities
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace IsometryCovariantPullback

theorem apply_apply_eq_sum_mul (L : RealFourSpace →L[ℝ] RealFourSpace) (v : RealFourSpace) (n : Fin 4) :
    L v n = ∑ p, v p * L (EuclideanSpace.single p (1 : ℝ)) n := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v]
  simp [map_sum, map_smul]

theorem sum_apply_mul_apply_eq_ite_of_isometry {L : RealFourSpace →L[ℝ] RealFourSpace} (h : ∀ v, ‖L v‖ = ‖v‖) (i l : Fin 4) :
    ∑ j, L (EuclideanSpace.single i (1 : ℝ)) j * L (EuclideanSpace.single l (1 : ℝ)) j
      = if i = l then 1 else 0 := by
  let Li : RealFourSpace →ₗᵢ[ℝ] RealFourSpace := ⟨L.toLinearMap, h⟩
  have := Li.inner_map_map (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ))
  simp only [Li] at this
  have e1 : ∑ j, L (EuclideanSpace.single i (1 : ℝ)) j * L (EuclideanSpace.single l (1 : ℝ)) j
      = ⟪L (EuclideanSpace.single i (1 : ℝ)), L (EuclideanSpace.single l (1 : ℝ))⟫ := by
    simp [PiLp.inner_apply, mul_comm]
  rw [e1]
  exact (congrArg id this).trans (by simp [EuclideanSpace.inner_single_left])

theorem sum_apply_mul_apply_eq_ite_of_isometry_transpose {L : RealFourSpace →L[ℝ] RealFourSpace} (h : ∀ v, ‖L v‖ = ‖v‖) (j l : Fin 4) :
    ∑ i, L (EuclideanSpace.single i (1 : ℝ)) j * L (EuclideanSpace.single i (1 : ℝ)) l
      = if j = l then 1 else 0 := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := fun a b => L (EuclideanSpace.single b (1 : ℝ)) a
  have h1 : A.transpose * A = 1 := by
    ext i l; simp only [Matrix.mul_apply, A, Matrix.one_apply]
    exact sum_apply_mul_apply_eq_ite_of_isometry h i l
  have h2 : A * A.transpose = 1 := mul_eq_one_comm.mp h1
  have := congrFun (congrFun h2 j) l
  rw [Matrix.mul_apply] at this
  simp only [Matrix.transpose_apply] at this
  simpa [A, Matrix.one_apply] using this

section
variable {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {x : RealFourSpace}

theorem directionalDeriv_apply_of_differentiableAt {B C : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C]
    [NormedSpace ℝ C] {F : RealFourSpace → (B →L[ℝ] C)} (hF : DifferentiableAt ℝ F x) (i : Fin 4) (b : B) :
    e.directionalDeriv i F x b = e.directionalDeriv i (fun y => F y b) x :=
  (Frame.directionalDeriv_continuousLinearMap (ContinuousLinearMap.apply ℝ C b) hF i).symm

theorem differentiableAt_frameChange [Fact LocalIsometryNaturality] (hI : e.IsLocalIsometry U e' U' ψ O) (hx : x ∈ U) : DifferentiableAt ℝ O x :=
  hI.source_smoothOn.differentiableAt ((Fact.out : LocalIsometryNaturality).contDiffOn_frameChange hI) hx

theorem differentiableAt_frameChange_entry [Fact LocalIsometryNaturality] (hI : e.IsLocalIsometry U e' U' ψ O) (hx : x ∈ U) (m n : Fin 4) :
    DifferentiableAt ℝ (fun y => O y (EuclideanSpace.single m (1 : ℝ)) n) x :=
  ((piLpProj ℝ n).comp (ContinuousLinearMap.apply ℝ RealFourSpace (EuclideanSpace.single m (1 : ℝ)))).differentiableAt.comp
    x (differentiableAt_frameChange hI hx)

theorem directionalDeriv_frameChange_entry [Fact LocalIsometryNaturality] (hI : e.IsLocalIsometry U e' U' ψ O) (hx : x ∈ U) (i m n : Fin 4) :
    e.directionalDeriv i O x (EuclideanSpace.single m (1 : ℝ)) n
      = e.directionalDeriv i (fun y => O y (EuclideanSpace.single m (1 : ℝ)) n) x := by
  rw [directionalDeriv_apply_of_differentiableAt (differentiableAt_frameChange hI hx)]
  exact Frame.directionalDeriv_piLp_apply ((differentiableAt_frameChange hI hx).clm_apply (differentiableAt_const _)) i n

theorem directionalDeriv_frameChange_entry_eq_connectionCoeff [Fact LocalIsometryNaturality] (hI : e.IsLocalIsometry U e' U' ψ O) (hx : x ∈ U) (i n m : Fin 4) :
    e.directionalDeriv i (fun y => O y (EuclideanSpace.single m (1 : ℝ)) n) x
      = ∑ k, e.connectionCoeff i m k x * O x (EuclideanSpace.single k (1 : ℝ)) n -
      ∑ l, ∑ j, O x (EuclideanSpace.single i (1 : ℝ)) l * e'.connectionCoeff l j n (ψ x)
        * O x (EuclideanSpace.single m (1 : ℝ)) j := by
  have h := congrArg (fun L => L (EuclideanSpace.single m (1 : ℝ)) n)
    (((Fact.out : LocalIsometryNaturality).isParallel_pullback_torsionFreeMetricConnection hI).frameDeriv_add_comp_eq_comp x hx i)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, PiLp.add_apply] at h
  rw [directionalDeriv_frameChange_entry hI hx, apply_apply_eq_sum_mul (O x) (e.torsionFreeMetricConnection x i (EuclideanSpace.single m (1 : ℝ)))] at h
  simp [Frame.torsionFreeMetricConnection, Connection.pullback, Connection.cotangentTensor_apply] at h
  have s1 : ∀ k, e.connectionCoeff i k m x = -e.connectionCoeff i m k x := fun k => Frame.connectionCoeff_swap_right e i m k x
  have s2 : ∀ l k, e'.connectionCoeff l n k (ψ x) = -e'.connectionCoeff l k n (ψ x) :=
    fun l k => Frame.connectionCoeff_swap_right e' l k n (ψ x)
  simp only [s1, s2, neg_mul, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum, mul_neg,
    mul_assoc] at h
  simp only [Finset.mul_sum, mul_assoc]
  linarith
end

end IsometryCovariantPullback
end MonopoleEquations
