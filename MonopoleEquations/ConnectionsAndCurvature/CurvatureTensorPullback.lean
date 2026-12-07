import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativePullback
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace IsometryCovariantPullback

variable {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {x : RealFourSpace}

theorem apply_eq_sum_basis_mul_apply_of_isometry {L : RealFourSpace →L[ℝ] RealFourSpace} (h : ∀ v, ‖L v‖ = ‖v‖) (v : RealFourSpace) (l : Fin 4) :
    v l = ∑ q, L (EuclideanSpace.single l (1 : ℝ)) q * L v q := by
  simp only [apply_apply_eq_sum_mul L v, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ p, ∑ q, L (EuclideanSpace.single l (1 : ℝ)) q *
      (v p * L (EuclideanSpace.single p (1 : ℝ)) q) = v p * (if l = p then 1 else 0) := by
    intro p; rw [← sum_apply_mul_apply_eq_ite_of_isometry h l p, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem sum_comm_past_three {M : Type} [AddCommMonoid M] (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → M) :
    ∑ q, ∑ a, ∑ b, ∑ c, f q a b c = ∑ a, ∑ b, ∑ c, ∑ q, f q a b c :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm))

theorem sum_comm_past_four {M : Type} [AddCommMonoid M] (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → M) :
    ∑ q, ∑ a, ∑ b, ∑ c, ∑ d, f q a b c d = ∑ a, ∑ b, ∑ c, ∑ d, ∑ q, f q a b c d :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => sum_comm_past_three _)

theorem curvatureTensor_pullback [Fact LocalIsometryNaturality] [Fact ParallelMapProperties] [Fact CurvatureIdentities] (hI : e.IsLocalIsometry U e' U' ψ O)
    (hx : x ∈ U) (i j k l : Fin 4) :
    e.curvatureTensor x i j k l = ∑ a, ∑ b, ∑ c, ∑ d,
      O x (EuclideanSpace.single i (1 : ℝ)) a * O x (EuclideanSpace.single j (1 : ℝ)) b *
        O x (EuclideanSpace.single k (1 : ℝ)) c * O x (EuclideanSpace.single l (1 : ℝ)) d *
          e'.curvatureTensor (ψ x) a b c d := by
  have hlc : ContDiffOn ℝ ∞ e.torsionFreeMetricConnection U := contDiffOn_cotangentTensor hI.source_smoothOn contDiffOn_const
  have hlc' : ContDiffOn ℝ ∞ e'.torsionFreeMetricConnection U' := contDiffOn_cotangentTensor hI.target_smoothOn contDiffOn_const
  have hpl := ((Fact.out : LocalIsometryNaturality).isMetricOn_pullback hI).1 hlc'
  have hc := (Fact.out : ParallelMapProperties).curvature_comp_eq_comp_curvature hI.source_smoothOn hlc hpl ((Fact.out : LocalIsometryNaturality).isParallel_pullback_torsionFreeMetricConnection hI) x hx i j
  rw [curvature_pullback hI hlc' hx i j] at hc
  have key : ∀ q, O x (curvature e e.torsionFreeMetricConnection x i j (EuclideanSpace.single k (1 : ℝ))) q =
      ∑ a, ∑ b, (O x (EuclideanSpace.single i (1 : ℝ)) a *
        O x (EuclideanSpace.single j (1 : ℝ)) b) *
      ∑ c, O x (EuclideanSpace.single k (1 : ℝ)) c * e'.curvatureTensor (ψ x) a b c q := by
    intro q
    have := congrArg (fun L => L (EuclideanSpace.single k (1 : ℝ)) q) hc
    simp only [ContinuousLinearMap.comp_apply] at this
    rw [← this]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, WithLp.ofLp_sum,
      WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    rw [apply_apply_eq_sum_mul]
    simp only [Frame.curvatureTensor]
  unfold Frame.curvatureTensor
  rw [apply_eq_sum_basis_mul_apply_of_isometry (hI.norm_frameChange_apply x hx) _ l]
  simp only [key, Finset.mul_sum]
  rw [sum_comm_past_three]
  simp only [Frame.curvatureTensor]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun d _ => by ring

end IsometryCovariantPullback
end MonopoleEquations
