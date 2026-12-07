import MonopoleEquations.ConnectionsAndCurvature.LocalIsometryFrameChangeDerivative
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace LocalIsometryFrameChange

variable {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {x : RealFourSpace}

theorem eq_zero_of_symm_of_antisymm (B : Fin 4 → Fin 4 → Fin 4 → ℝ) (hs : ∀ i j k, B i k j = -B i j k)
    (hy : ∀ i j k, B j i k = B i j k) (i j k : Fin 4) : B i j k = 0 := by
  linarith [hy i j k, hs j i k, hy j k i, hs k j i, hy k i j, hs i j k]

theorem apply_eq_sum_inner_mul_of_isometry {O0 : RealFourSpace →L[ℝ] RealFourSpace} (hO : ∀ v, ‖O0 v‖ = ‖v‖) (u : RealFourSpace) (m : Fin 4) :
    u m = ∑ k, ⟪u, O0 (EuclideanSpace.single k (1 : ℝ) : RealFourSpace)⟫ *
      O0 (EuclideanSpace.single k (1 : ℝ) : RealFourSpace) m := by
  simp only [inner_eq_sum_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, rows_orthonormal_of_norm_map hO]
  simp

theorem torsionFreeMetricConnection_apply (x : RealFourSpace) (i j l : Fin 4) :
    e.torsionFreeMetricConnection x i (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) l = e.connectionCoeff i j l x := by
  have := Connection.cotangentTensor_apply (0 : Connection ℝ) e x i l (EuclideanSpace.single j (1 : ℝ) : RealFourSpace)
  simp only [Frame.torsionFreeMetricConnection] at this ⊢
  rw [this]
  simp [PiLp.single_apply, e.connectionCoeff_swap_right i j l x]

def covariantDerivRotatedBasis (e e' : Frame) (ψ : RealFourSpace → RealFourSpace) (O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) (x : RealFourSpace) (i j : Fin 4) : RealFourSpace :=
  covariantDerivAlong e (e'.torsionFreeMetricConnection.pullback ψ O) i (fun y => O y (EuclideanSpace.single j (1 : ℝ) : RealFourSpace)) x

theorem covariantDerivRotatedBasis_apply (h : e.IsLocalIsometry U e' U' ψ O) (hx : x ∈ U) (i j m : Fin 4) :
    covariantDerivRotatedBasis e e' ψ O x i j m = e.directionalDeriv i (fun y => O y (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) m) x -
      ∑ p, O x (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) p *
        ∑ q, e'.connectionCoeff p m q (ψ x) * O x (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) q := by
  have hd : DifferentiableAt ℝ (fun y => O y (EuclideanSpace.single j (1 : ℝ) : RealFourSpace)) x :=
    h.source_smoothOn.differentiableAt ((contDiffOn_frameChange h).clm_apply contDiffOn_const) hx
  show (e.directionalDeriv i (fun y => O y (EuclideanSpace.single j (1 : ℝ) : RealFourSpace)) x +
    e'.torsionFreeMetricConnection.pullback ψ O x i (O x (EuclideanSpace.single j (1 : ℝ) : RealFourSpace))) m = _
  rw [PiLp.add_apply, Frame.directionalDeriv_piLp_apply hd, pullback_apply]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
    Pi.smul_apply, PiLp.smul_apply, Frame.torsionFreeMetricConnection, Connection.cotangentTensor_apply, smul_eq_mul]
  simp [Finset.sum_neg_distrib, sub_eq_add_neg]

theorem covariantDerivRotatedBasis_sub_swap_eq_sum (h : e.IsLocalIsometry U e' U' ψ O) (hx : x ∈ U) (i j m : Fin 4) :
    covariantDerivRotatedBasis e e' ψ O x i j m - covariantDerivRotatedBasis e e' ψ O x j i m =
      ∑ k, e.structureCoeff i j k x * O x (EuclideanSpace.single k (1 : ℝ) : RealFourSpace) m := by
  rw [covariantDerivRotatedBasis_apply h hx, covariantDerivRotatedBasis_apply h hx, sum_structureCoeff_mul_frameChange_eq h hx]
  have s1 : ∑ p, O x (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) p *
        ∑ q, e'.connectionCoeff p m q (ψ x) * O x (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) q =
      -∑ p, ∑ q, O x (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) p *
        O x (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) q * e'.connectionCoeff p q m (ψ x) := by
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [e'.connectionCoeff_swap_right p q m]
    ring
  have s2 : ∑ p, O x (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) p *
        ∑ q, e'.connectionCoeff p m q (ψ x) * O x (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) q =
      -∑ p, ∑ q, O x (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) p *
        O x (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) q * e'.connectionCoeff q p m (ψ x) := by
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [e'.connectionCoeff_swap_right p q m]
    ring
  have s3 : ∑ p, ∑ q, O x (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) p *
        O x (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) q * e'.structureCoeff p q m (ψ x) =
      ∑ p, ∑ q, O x (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) p *
        O x (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) q * e'.connectionCoeff p q m (ψ x) -
      ∑ p, ∑ q, O x (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) p *
        O x (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) q * e'.connectionCoeff q p m (ψ x) := by
    simp only [← e'.connectionCoeff_sub_swap, mul_sub, Finset.sum_sub_distrib]
  rw [s1, s2, s3]
  ring

end LocalIsometryFrameChange
end MonopoleEquations
