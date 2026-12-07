import MonopoleEquations.ConnectionsAndCurvature.CotangentTensorPowerCurvature
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace TensorConnectionCurvature

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {e : Frame} {U : Set RealFourSpace}
  {x : RealFourSpace}

theorem curvature_zero (i j : Fin 4) : curvature e (0 : Connection W) x i j = 0 := by
  simp [curvature]

theorem curvatureOfConnectionCoeff_swap_last (i j k l : Fin 4) : curvatureOfConnectionCoeff e x i j l k = -curvatureOfConnectionCoeff e x i j k l := by
  have h1 : ∀ a b c, e.connectionCoeff a c b = fun y => -e.connectionCoeff a b c y :=
    fun a b c => funext fun y => Frame.connectionCoeff_swap_right e a b c y
  have hq : ∑ m, (e.connectionCoeff j l m x * e.connectionCoeff i m k x - e.connectionCoeff i l m x * e.connectionCoeff j m k x) =
      -∑ m, (e.connectionCoeff j k m x * e.connectionCoeff i m l x - e.connectionCoeff i k m x * e.connectionCoeff j m l x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Frame.connectionCoeff_swap_right e j m l x, Frame.connectionCoeff_swap_right e i k m x, Frame.connectionCoeff_swap_right e i m l x,
      Frame.connectionCoeff_swap_right e j k m x]
    ring
  have hc : ∑ n, e.structureCoeff i j n x * e.connectionCoeff n l k x = -∑ n, e.structureCoeff i j n x * e.connectionCoeff n k l x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Frame.connectionCoeff_swap_right e n k l x]
    ring
  simp only [curvatureOfConnectionCoeff]
  rw [h1 j k l, h1 i k l, Frame.directionalDeriv_neg, Frame.directionalDeriv_neg, hq, hc]
  ring

theorem curvatureTensor_eq_curvatureOfConnectionCoeff (he : e.IsSmoothOn U) (hx : x ∈ U) (i j k l : Fin 4) :
    e.curvatureTensor x i j k l = curvatureOfConnectionCoeff e x i j k l := by
  unfold Frame.curvatureTensor Frame.torsionFreeMetricConnection
  rw [curvature_cotangentTensor_apply (Γ := (0 : Connection ℝ)) he contDiffOn_const hx, curvature_zero]
  simp only [zero_apply, zero_sub, PiLp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [curvatureOfConnectionCoeff_swap_last]
  ring
end

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W'] {e : Frame} {U : Set RealFourSpace} {x : RealFourSpace} {Γ : Connection W} {Γ' : Connection W'}

theorem orthogonalSum_ext {a b : OrthogonalSum W W'} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

def inlCLM (W W' : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] : W →L[ℝ] OrthogonalSum W W' :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ W W').symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℝ W W'
def inrCLM (W W' : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] : W' →L[ℝ] OrthogonalSum W W' :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ W W').symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inr ℝ W W'

theorem connection_orthogonalSum_apply (y : RealFourSpace) (j : Fin 4) : (Γ.orthogonalSum Γ') y j =
    inlCLM W W' ∘L (Γ y j ∘L orthogonalSumFst W W') + inrCLM W W' ∘L (Γ' y j ∘L orthogonalSumSnd W W') := by
  refine ContinuousLinearMap.ext fun v => orthogonalSum_ext ?_ ?_ <;> simp [Connection.orthogonalSum, inlCLM, inrCLM]

theorem differentiableAt_orthogonalSum (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hΓ' : ContDiffOn ℝ ∞ Γ' U)
    (hx : x ∈ U) (j : Fin 4) : DifferentiableAt ℝ (fun y => Γ.orthogonalSum Γ' y j) x := by
  simp_rw [connection_orthogonalSum_apply]
  exact ((differentiableAt_const _).clm_comp ((differentiableAt_connection_apply he hΓ hx j).clm_comp
    (differentiableAt_const _))).add ((differentiableAt_const _).clm_comp
    ((differentiableAt_connection_apply he hΓ' hx j).clm_comp (differentiableAt_const _)))

theorem orthogonalSumFst_directionalDeriv_orthogonalSum (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hΓ' : ContDiffOn ℝ ∞ Γ' U)
    (hx : x ∈ U) (i j : Fin 4) (v : OrthogonalSum W W') :
    orthogonalSumFst W W' (e.directionalDeriv i (fun y => Γ.orthogonalSum Γ' y j) x v) = e.directionalDeriv i (fun y => Γ y j) x v.fst := by
  rw [directionalDeriv_apply (differentiableAt_orthogonalSum he hΓ hΓ' hx j) i v,
    ← Frame.directionalDeriv_continuousLinearMap (orthogonalSumFst W W') ((differentiableAt_orthogonalSum he hΓ hΓ' hx j).clm_apply (differentiableAt_const v)) i]
  simp only [orthogonalSumFst_apply, Connection.orthogonalSum, orthogonalSumProd_fst, ContinuousLinearMap.comp_apply]
  rw [← directionalDeriv_apply (differentiableAt_connection_apply he hΓ hx j)]

theorem orthogonalSumSnd_directionalDeriv_orthogonalSum (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hΓ' : ContDiffOn ℝ ∞ Γ' U)
    (hx : x ∈ U) (i j : Fin 4) (v : OrthogonalSum W W') :
    orthogonalSumSnd W W' (e.directionalDeriv i (fun y => Γ.orthogonalSum Γ' y j) x v) = e.directionalDeriv i (fun y => Γ' y j) x v.snd := by
  rw [directionalDeriv_apply (differentiableAt_orthogonalSum he hΓ hΓ' hx j) i v,
    ← Frame.directionalDeriv_continuousLinearMap (orthogonalSumSnd W W') ((differentiableAt_orthogonalSum he hΓ hΓ' hx j).clm_apply (differentiableAt_const v)) i]
  simp only [orthogonalSumSnd_apply, Connection.orthogonalSum, orthogonalSumProd_snd, ContinuousLinearMap.comp_apply]
  rw [← directionalDeriv_apply (differentiableAt_connection_apply he hΓ' hx j)]

theorem curvature_orthogonalSum (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U) (hΓ' : ContDiffOn ℝ ∞ Γ' U)
    (hx : x ∈ U) (i j : Fin 4) :
    curvature e (Γ.orthogonalSum Γ') x i j = orthogonalSumProd (curvature e Γ x i j ∘L orthogonalSumFst W W') (curvature e Γ' x i j ∘L orthogonalSumSnd W W') := by
  refine ContinuousLinearMap.ext fun v => orthogonalSum_ext ?_ ?_
  · rw [curvature_apply, orthogonalSumProd_fst, ContinuousLinearMap.comp_apply, curvature_apply, ← orthogonalSumFst_apply]
    simp only [map_sub, map_add, map_sum, map_smul]
    rw [orthogonalSumFst_directionalDeriv_orthogonalSum he hΓ hΓ' hx, orthogonalSumFst_directionalDeriv_orthogonalSum he hΓ hΓ' hx]
    simp [Connection.orthogonalSum]
  · rw [curvature_apply, orthogonalSumProd_snd, ContinuousLinearMap.comp_apply, curvature_apply, ← orthogonalSumSnd_apply]
    simp only [map_sub, map_add, map_sum, map_smul]
    rw [orthogonalSumSnd_directionalDeriv_orthogonalSum he hΓ hΓ' hx, orthogonalSumSnd_directionalDeriv_orthogonalSum he hΓ hΓ' hx]
    simp [Connection.orthogonalSum]
end

end TensorConnectionCurvature

theorem curvatureOfInducedConnections : CurvatureOfInducedConnections where
  curvature_cotangentTensor_apply := fun he hΓ x hx i j w k => by
    rw [TensorConnectionCurvature.curvature_cotangentTensor_apply he hΓ hx]
    congr 1
    exact Finset.sum_congr rfl fun m _ => by rw [TensorConnectionCurvature.curvatureTensor_eq_curvatureOfConnectionCoeff he hx]
  curvature_cotangentTensorPow := fun he hΓ x hx i j k w I => by
    rw [TensorConnectionCurvature.curvature_cotangentTensorPow_apply he hΓ hx]
    congr 1
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => by
      rw [TensorConnectionCurvature.curvatureTensor_eq_curvatureOfConnectionCoeff he hx]
  curvature_orthogonalSum := fun he hΓ hΓ' x hx i j => TensorConnectionCurvature.curvature_orthogonalSum he hΓ hΓ' hx i j
  curvatureTensor_eq_connectionCoeff := fun he x hx i j k l => TensorConnectionCurvature.curvatureTensor_eq_curvatureOfConnectionCoeff he hx i j k l

instance instFactCurvatureOfInducedConnections : Fact CurvatureOfInducedConnections := ⟨curvatureOfInducedConnections⟩

end MonopoleEquations
