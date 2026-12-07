import MonopoleEquations.BubbleTreeModels.JointDistBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.CoordinateDistControl
open MonopoleEquations.MomentDistControlledDependence

theorem norm_le_sum_norm {ι : Type} [Fintype ι] {W : Type} [NormedAddCommGroup W] (v : PiLp 2 fun _ : ι => W) :
    ‖v‖ ≤ ∑ i, ‖v i‖ := by
  rw [PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun i _ => norm_nonneg _, ?_⟩
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _

theorem cotangentTensorMap_id_apply {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (O : RealFourSpace →L[ℝ] RealFourSpace) (w : CotangentTensor W)
    (i : Fin 4) : pullbackTensorMap O (ContinuousLinearMap.id ℝ W) w i = ∑ j, O (EuclideanSpace.single i 1) j • w j := by
  simp [pullbackTensorMap]

theorem norm_cotangentTensorMap_id_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (O : RealFourSpace →L[ℝ] RealFourSpace) (w : CotangentTensor W) :
    ‖pullbackTensorMap O (ContinuousLinearMap.id ℝ W) w‖ ≤ 16 * (‖O‖ * ‖w‖) := by
  refine (norm_le_sum_norm _).trans ?_
  have : ∀ i, ‖pullbackTensorMap O (ContinuousLinearMap.id ℝ W) w i‖ ≤ 4 * (‖O‖ * ‖w‖) := fun i => by
    rw [cotangentTensorMap_id_apply]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j, ‖O (EuclideanSpace.single i 1) j • w j‖ ≤ ∑ _j : Fin 4, ‖O‖ * ‖w‖ :=
          Finset.sum_le_sum fun j _ => by
            rw [norm_smul]
            refine mul_le_mul ?_ (PiLp.norm_apply_le w j) (norm_nonneg _) (norm_nonneg _)
            refine (PiLp.norm_apply_le _ j).trans ((O.le_opNorm _).trans ?_)
            simp
      _ = 4 * (‖O‖ * ‖w‖) := by simp
  calc ∑ i, ‖pullbackTensorMap O (ContinuousLinearMap.id ℝ W) w i‖ ≤ ∑ _i : Fin 4, 4 * (‖O‖ * ‖w‖) :=
        Finset.sum_le_sum fun i _ => this i
    _ = 16 * (‖O‖ * ‖w‖) := by simp; ring

theorem cotangentTensorMap_sub_left_id_apply {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (O O' : RealFourSpace →L[ℝ] RealFourSpace) (w : CotangentTensor W) :
    pullbackTensorMap O (ContinuousLinearMap.id ℝ W) w - pullbackTensorMap O' (ContinuousLinearMap.id ℝ W) w =
      pullbackTensorMap (O - O') (ContinuousLinearMap.id ℝ W) w := by
  refine PiLp.ext fun i => ?_
  simp only [PiLp.sub_apply, cotangentTensorMap_id_apply, ContinuousLinearMap.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem norm_cotangentTensorMap_id_sub_le {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (O O' : RealFourSpace →L[ℝ] RealFourSpace)
    (w w' : CotangentTensor W) : ‖pullbackTensorMap O (ContinuousLinearMap.id ℝ W) w - pullbackTensorMap O' (ContinuousLinearMap.id ℝ W) w'‖ ≤
      16 * (‖O - O'‖ * ‖w‖) + 16 * (‖O'‖ * ‖w - w'‖) := by
  have e : pullbackTensorMap O (ContinuousLinearMap.id ℝ W) w - pullbackTensorMap O' (ContinuousLinearMap.id ℝ W) w' =
      pullbackTensorMap (O - O') (ContinuousLinearMap.id ℝ W) w + pullbackTensorMap O' (ContinuousLinearMap.id ℝ W) (w - w') := by
    rw [← cotangentTensorMap_sub_left_id_apply, map_sub]; abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (norm_cotangentTensorMap_id_le _ _) (norm_cotangentTensorMap_id_le _ _))

end MonopoleEquations.CoordinateDistControl
