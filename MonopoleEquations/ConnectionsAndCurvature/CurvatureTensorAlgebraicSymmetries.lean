import MonopoleEquations.ConnectionsAndCurvature.CurvatureIdentities
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace CurvatureTensorSymmetry

theorem curvatureTensor_antisymm_left [Fact CurvatureIdentities] (e : Frame) (x : RealFourSpace) (i j k l : Fin 4) :
    e.curvatureTensor x j i k l = -e.curvatureTensor x i j k l := by
  have h := (Fact.out : CurvatureIdentities).curvature_swap e e.torsionFreeMetricConnection x i j
  simp only [Frame.curvatureTensor, h, ContinuousLinearMap.neg_apply, PiLp.neg_apply]

theorem apply_eq_inner_single (v : RealFourSpace) (l : Fin 4) : v l = ⟪v, EuclideanSpace.single l (1:ℝ)⟫ := by
  simp [EuclideanSpace.inner_single_right]

theorem curvatureTensor_antisymm_right [Fact CurvatureIdentities] {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (x : RealFourSpace) (hx : x ∈ U)
    (i j k l : Fin 4) : e.curvatureTensor x i j l k = -e.curvatureTensor x i j k l := by
  have h := (Fact.out : CurvatureIdentities).inner_curvature_apply_eq_neg he (Frame.IsSmoothOn.isMetricOn_torsionFreeMetricConnection he) x hx i j
    (EuclideanSpace.single k (1:ℝ)) (EuclideanSpace.single l (1:ℝ))
  simp only [Frame.curvatureTensor]
  rw [apply_eq_inner_single _ k, apply_eq_inner_single _ l, h, real_inner_comm, neg_neg]

theorem directionalDeriv_connectionCoeff_sub_swap {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) (a b c p : Fin 4) :
    e.directionalDeriv p (e.connectionCoeff a b c) x - e.directionalDeriv p (e.connectionCoeff b a c) x = e.directionalDeriv p (e.structureCoeff a b c) x := by
  have : e.structureCoeff a b c = fun y => e.connectionCoeff a b c y - e.connectionCoeff b a c y :=
    funext fun y => (Frame.connectionCoeff_sub_swap e a b c y).symm
  rw [this, Frame.directionalDeriv_sub (he.differentiableAt (he.contDiffOn_connectionCoeff a b c) hx) (he.differentiableAt (he.contDiffOn_connectionCoeff b a c) hx)]

theorem curvatureTensor_cyclic_sum_eq_zero [Fact CurvatureOfInducedConnections] {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (x : RealFourSpace) (hx : x ∈ U)
    (i j k l : Fin 4) : e.curvatureTensor x i j k l + e.curvatureTensor x j k i l + e.curvatureTensor x k i j l = 0 := by
  have r1 := (Fact.out : CurvatureOfInducedConnections).curvatureTensor_eq_connectionCoeff he x hx i j k l
  have r2 := (Fact.out : CurvatureOfInducedConnections).curvatureTensor_eq_connectionCoeff he x hx j k i l
  have r3 := (Fact.out : CurvatureOfInducedConnections).curvatureTensor_eq_connectionCoeff he x hx k i j l
  have jac := he.cyclic_sum_structureCoeff_eq_zero hx i j k l
  have hs : (∑ m, (e.connectionCoeff j k m x * e.connectionCoeff i m l x - e.connectionCoeff i k m x * e.connectionCoeff j m l x)) +
      (∑ m, (e.connectionCoeff k i m x * e.connectionCoeff j m l x - e.connectionCoeff j i m x * e.connectionCoeff k m l x)) +
      (∑ m, (e.connectionCoeff i j m x * e.connectionCoeff k m l x - e.connectionCoeff k j m x * e.connectionCoeff i m l x)) -
      (∑ m, e.structureCoeff i j m x * e.connectionCoeff m k l x) - (∑ m, e.structureCoeff j k m x * e.connectionCoeff m i l x) -
      (∑ m, e.structureCoeff k i m x * e.connectionCoeff m j l x) =
      (∑ m, e.structureCoeff j k m x * e.structureCoeff i m l x) + (∑ m, e.structureCoeff k i m x * e.structureCoeff j m l x) +
      (∑ m, e.structureCoeff i j m x * e.structureCoeff k m l x) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    linear_combination e.connectionCoeff i m l x * Frame.connectionCoeff_sub_swap e j k m x + e.connectionCoeff j m l x * Frame.connectionCoeff_sub_swap e k i m x +
      e.connectionCoeff k m l x * Frame.connectionCoeff_sub_swap e i j m x + e.structureCoeff j k m x * Frame.connectionCoeff_sub_swap e i m l x +
      e.structureCoeff k i m x * Frame.connectionCoeff_sub_swap e j m l x + e.structureCoeff i j m x * Frame.connectionCoeff_sub_swap e k m l x
  linear_combination r1 + r2 + r3 + directionalDeriv_connectionCoeff_sub_swap he hx j k l i + directionalDeriv_connectionCoeff_sub_swap he hx k i l j + directionalDeriv_connectionCoeff_sub_swap he hx i j l k + hs + jac

theorem curvatureTensor_pair_symm [Fact CurvatureOfInducedConnections] [Fact CurvatureIdentities] {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (x : RealFourSpace)
    (hx : x ∈ U) (i j k l : Fin 4) : e.curvatureTensor x i j k l = e.curvatureTensor x k l i j := by
  have b1 := curvatureTensor_cyclic_sum_eq_zero he x hx i j k l
  have b2 := curvatureTensor_cyclic_sum_eq_zero he x hx j k l i
  have b3 := curvatureTensor_cyclic_sum_eq_zero he x hx k l i j
  have b4 := curvatureTensor_cyclic_sum_eq_zero he x hx l i j k
  have := curvatureTensor_antisymm_left e x; have := curvatureTensor_antisymm_right he x hx
  linarith [curvatureTensor_antisymm_left e x j k i l, curvatureTensor_antisymm_left e x k i j l, curvatureTensor_antisymm_left e x k l j i, curvatureTensor_antisymm_left e x l j k i,
    curvatureTensor_antisymm_left e x l i k j, curvatureTensor_antisymm_left e x i k l j, curvatureTensor_antisymm_left e x i j l k, curvatureTensor_antisymm_left e x j l i k,
    curvatureTensor_antisymm_right he x hx i j k l, curvatureTensor_antisymm_right he x hx j k i l, curvatureTensor_antisymm_right he x hx k i j l, curvatureTensor_antisymm_right he x hx j k l i,
    curvatureTensor_antisymm_right he x hx k l j i, curvatureTensor_antisymm_right he x hx l j k i, curvatureTensor_antisymm_right he x hx k l i j, curvatureTensor_antisymm_right he x hx l i k j,
    curvatureTensor_antisymm_right he x hx i k l j, curvatureTensor_antisymm_right he x hx l i j k, curvatureTensor_antisymm_right he x hx i j l k, curvatureTensor_antisymm_right he x hx j l i k,
    curvatureTensor_antisymm_left e x i j k l, curvatureTensor_antisymm_left e x k l i j, curvatureTensor_antisymm_left e x j i k l]

theorem contractedCurvature_symm [Fact CurvatureOfInducedConnections] [Fact CurvatureIdentities] {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (x : RealFourSpace)
    (hx : x ∈ U) (j k : Fin 4) : e.contractedCurvature x j k = e.contractedCurvature x k j := by
  unfold Frame.contractedCurvature
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [curvatureTensor_pair_symm he x hx i j k i, curvatureTensor_antisymm_left e x i k, curvatureTensor_antisymm_right he x hx i k i j]

end CurvatureTensorSymmetry
end MonopoleEquations
