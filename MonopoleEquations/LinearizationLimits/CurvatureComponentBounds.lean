import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped ContDiff Topology RealInnerProductSpace Quaternion
noncomputable section
namespace MonopoleEquations
namespace CurvatureIdentityBounds

variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W']

theorem norm_orthogonalSum_le (z : OrthogonalSum W W') : ‖z‖ ≤ ‖z.fst‖ + ‖z.snd‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [norm_nonneg z.fst, norm_nonneg z.snd]

theorem norm_piLp_two_le_sum {ι : Type} [Fintype ι] (x : PiLp 2 (fun _ : ι => W)) : ‖x‖ ≤ ∑ i, ‖x i‖ := by
  rw [PiLp.norm_eq_of_L2, Real.sqrt_le_left (Finset.sum_nonneg fun i _ => norm_nonneg _)]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _

theorem abs_curvatureTensor_le (e : Frame) (x : RealFourSpace) (i j k l : Fin 4) : |e.curvatureTensor x i j k l| ≤ ‖e.curvatureAsTensor x‖ := by
  have h : e.curvatureTensor x i j k l = e.curvatureAsTensor x i j k l := by simp [Frame.curvatureAsTensor]
  rw [h, ← Real.norm_eq_abs]
  exact ((((PiLp.norm_apply_le _ l).trans (PiLp.norm_apply_le _ k)).trans
    (PiLp.norm_apply_le _ j)).trans (PiLp.norm_apply_le _ i))

theorem abs_scalarCurvature_le (e : Frame) (x : RealFourSpace) : |e.scalarCurvature x| ≤ 16 * ‖e.curvatureAsTensor x‖ := by
  have h1 : |e.scalarCurvature x| ≤ ∑ j : Fin 4, ∑ i : Fin 4, ‖e.curvatureAsTensor x‖ := by
    unfold Frame.scalarCurvature Frame.contractedCurvature
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => abs_curvatureTensor_le _ _ _ _ _ _)
  simpa [Finset.sum_const] using h1.trans (le_of_eq (by simp; ring))

theorem abs_curvatureSelfDualBlock_le (e : Frame) (x : RealFourSpace) (a b : Fin 3) :
    |e.curvatureSelfDualBlock x a b| ≤ ‖selfDualComponents ℝ‖ * ‖selfDualComponents (CotangentTensor RealFourSpace)‖ * ‖e.curvatureAsTensor x‖ := by
  unfold Frame.curvatureSelfDualBlock
  rw [← Real.norm_eq_abs]
  calc ‖selfDualComponents ℝ (selfDualComponents (CotangentTensor RealFourSpace) (e.curvatureAsTensor x) a) b‖ ≤ ‖selfDualComponents ℝ (selfDualComponents (CotangentTensor RealFourSpace) (e.curvatureAsTensor x) a)‖ :=
        PiLp.norm_apply_le _ b
    _ ≤ ‖selfDualComponents ℝ‖ * ‖selfDualComponents (CotangentTensor RealFourSpace) (e.curvatureAsTensor x) a‖ := (selfDualComponents ℝ).le_opNorm _
    _ ≤ ‖selfDualComponents ℝ‖ * ‖selfDualComponents (CotangentTensor RealFourSpace) (e.curvatureAsTensor x)‖ :=
        mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ a) (norm_nonneg _)
    _ ≤ ‖selfDualComponents ℝ‖ * (‖selfDualComponents (CotangentTensor RealFourSpace)‖ * ‖e.curvatureAsTensor x‖) :=
        mul_le_mul_of_nonneg_left ((selfDualComponents (CotangentTensor RealFourSpace)).le_opNorm _) (norm_nonneg _)
    _ = _ := by ring

def quaternionBasisProductBound : ℝ := ∑ k : Fin 4, ∑ l : Fin 4, ‖quaternionBasis l * star (quaternionBasis k)‖ / 4

theorem quaternionBasisProductBound_nonneg : 0 ≤ quaternionBasisProductBound := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

theorem norm_selfDualCurvatureQuaternion_le (e : Frame) (x : RealFourSpace) (i j : Fin 4) : ‖e.selfDualCurvatureQuaternion x i j‖ ≤ quaternionBasisProductBound * ‖e.curvatureAsTensor x‖ := by
  unfold Frame.selfDualCurvatureQuaternion quaternionBasisProductBound
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_div]
  have := abs_curvatureTensor_le e x i j k l
  have h4 : |(4 : ℝ)| = 4 := by norm_num
  rw [h4]
  have := norm_nonneg (quaternionBasis l * star (quaternionBasis k))
  calc |e.curvatureTensor x i j k l| / 4 * ‖quaternionBasis l * star (quaternionBasis k)‖ ≤ ‖e.curvatureAsTensor x‖ / 4 * ‖quaternionBasis l * star (quaternionBasis k)‖ := by
        gcongr
    _ = _ := by ring

theorem abs_imCoords_le (p : ℍ) (a : Fin 3) : |imCoords p a| ≤ ‖imaginaryUnits a‖ * ‖p‖ := by
  rw [QuaternionicConnectionTensor.imCoords_eq_inner]
  exact abs_real_inner_le_norm _ _

theorem divCovariantDeriv_comp_parallel (hPA : ParallelMapProperties) {e : Frame} {U : Set RealFourSpace} {Γ : Connection W} {Γ' : Connection W'}
    {κ : W →L[ℝ] W'} {u : RealFourSpace → W} (he : e.IsSmoothOn U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hP : IsParallel e U Γ Γ' (fun _ => κ)) (hu : ContDiffOn ℝ ∞ u U) {x : RealFourSpace} (hx : x ∈ U) :
    divCovariantDeriv e Γ' (fun y => κ (u y)) x = κ (divCovariantDeriv e Γ u x) := by
  have hO := he.isOpen
  have h1 : covariantDeriv e Γ' (fun y => κ (u y)) =ᶠ[𝓝 x] fun y => pullbackTensorMap 1 κ (covariantDeriv e Γ u y) := by
    filter_upwards [hO.mem_nhds hx] with y hy
    ext i
    simp only [covariantDeriv, PiLp.toLp_apply, cotangentTensorMap_one_apply]
    exact hPA.covariantDerivAlong_map_eq hO hP y hy ((hu.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hy)) i
  have hT := (hPA.isParallel_cotangentTensorMap hO hP).1
  have hcd : DifferentiableAt ℝ (covariantDeriv e Γ u) x :=
    ((contDiffOn_covariantDeriv he hΓ hu).differentiableOn (by simp)).differentiableAt (hO.mem_nhds hx)
  have h2 := (divergence_congr (e := e) (Γ := Γ') h1).eq_of_nhds
  unfold divCovariantDeriv
  rw [h2]
  unfold divergence
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (covariantDerivAlong e (Γ'.cotangentTensor e) i (fun y => pullbackTensorMap 1 κ (covariantDeriv e Γ u y)) x) i =
    κ (covariantDerivAlong e (Γ.cotangentTensor e) i (covariantDeriv e Γ u) x i)
  rw [hPA.covariantDerivAlong_map_eq hO hT x hx hcd i, cotangentTensorMap_one_apply]

end CurvatureIdentityBounds
end MonopoleEquations
