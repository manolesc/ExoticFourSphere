import MonopoleEquations.BubblingCompactness.FrameDistanceSquared
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusBarrier

theorem norm_coframe_frame_fderiv_le_max {e : Frame} {S : Set RealFourSpace} {K : ℝ} (hB : FrameBoundedOn e S 1 K) {x : RealFourSpace} (hx : x ∈ S) :
    ‖e.coframe x‖ ≤ max K 1 ∧ ‖e x‖ ≤ max K 1 ∧ ‖fderiv ℝ e x‖ ≤ max K 1 := by
  obtain ⟨h0, h1⟩ := hB x hx
  have a0 := h1 0 (by norm_num)
  have a1 := h1 1 le_rfl
  rw [norm_iteratedFDeriv_zero] at a0
  rw [norm_iteratedFDeriv_one] at a1
  exact ⟨h0.trans (le_max_left _ _), a0.trans (le_max_left _ _), a1.trans (le_max_left _ _)⟩

theorem differentiableAt_of_isSmoothOn {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) :
    DifferentiableAt ℝ e x :=
  (he.contDiffOn.contDiffAt (he.isOpen.mem_nhds hx)).differentiableAt (by simp)

theorem norm_frame_sub_le_of_frameBoundedOn {e : Frame} {z : RealFourSpace} {R K : ℝ} (hR : 0 < R) (he : e.IsSmoothOn (ball z R))
    (hB : FrameBoundedOn e (ball z R) 1 K) {y : RealFourSpace} (hy : y ∈ ball z R) :
    ‖e y - e z‖ ≤ max K 1 * ‖y - z‖ :=
  (convex_ball z R).norm_image_sub_le_of_norm_fderiv_le (fun x hx => differentiableAt_of_isSmoothOn he hx)
    (fun x hx => (norm_coframe_frame_fderiv_le_max hB hx).2.2) (mem_ball_self hR) hy

theorem norm_single_one_eq_one (i : Fin 4) : ‖(EuclideanSpace.single i (1 : ℝ) : RealFourSpace)‖ = 1 := by simp

theorem norm_frameInverse_basisVector_sub_single_le {e : Frame} {z : RealFourSpace} {R K : ℝ} (hR : 0 < R) (he : e.IsSmoothOn (ball z R))
    (hB : FrameBoundedOn e (ball z R) 1 K) {y : RealFourSpace} (hy : y ∈ ball z R) (i : Fin 4) :
    ‖frameInverse e z (e.basisVector i y) - EuclideanSpace.single i 1‖ ≤ max K 1 * (max K 1 * ‖y - z‖) := by
  have hz := mem_ball_self (x := z) hR
  have hT := he.isInvertible z hz
  have hs : (EuclideanSpace.single i (1 : ℝ) : RealFourSpace) = frameInverse e z (e.basisVector i z) :=
    (hT.inverse_apply_self _).symm
  rw [hs, ← map_sub]
  have h1 : ‖frameInverse e z‖ ≤ max K 1 := (norm_coframe_frame_fderiv_le_max hB hz).1
  have h2 : e.basisVector i y - e.basisVector i z = (e y - e z) (EuclideanSpace.single i 1) := by
    simp [Frame.basisVector]
  rw [h2]
  calc ‖frameInverse e z ((e y - e z) (EuclideanSpace.single i 1))‖
      ≤ ‖frameInverse e z‖ * (‖e y - e z‖ * ‖(EuclideanSpace.single i (1 : ℝ) : RealFourSpace)‖) :=
        ((frameInverse e z).le_opNorm _).trans (by gcongr; exact (e y - e z).le_opNorm _)
    _ ≤ max K 1 * (max K 1 * ‖y - z‖) := by
        rw [norm_single_one_eq_one, mul_one]
        exact mul_le_mul h1 (norm_frame_sub_le_of_frameBoundedOn hR he hB hy) (norm_nonneg _)
          (le_trans zero_le_one (le_max_right _ _))

theorem norm_basisVector_le_max_one {e : Frame} {S : Set RealFourSpace} {K : ℝ} (hB : FrameBoundedOn e S 1 K) {y : RealFourSpace} (hy : y ∈ S)
    (i : Fin 4) : ‖e.basisVector i y‖ ≤ max K 1 := by
  unfold Frame.basisVector
  calc ‖e y (EuclideanSpace.single i 1)‖ ≤ ‖e y‖ * ‖(EuclideanSpace.single i (1 : ℝ) : RealFourSpace)‖ :=
        (e y).le_opNorm _
    _ ≤ max K 1 := by rw [norm_single_one_eq_one, mul_one]; exact (norm_coframe_frame_fderiv_le_max hB hy).2.1

theorem norm_fderiv_basisVector_apply_le {e : Frame} {U : Set RealFourSpace} {K : ℝ} (he : e.IsSmoothOn U) (hB : FrameBoundedOn e U 1 K)
    {y : RealFourSpace} (hy : y ∈ U) (i : Fin 4) :
    ‖fderiv ℝ (e.basisVector i) y (e.basisVector i y)‖ ≤ max K 1 * max K 1 := by
  have hv : e.basisVector i = fun x => e x (EuclideanSpace.single i 1) := rfl
  have hd := differentiableAt_of_isSmoothOn he hy
  have hK : 0 ≤ max K 1 := le_trans zero_le_one (le_max_right _ _)
  rw [hv, fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  calc ‖fderiv ℝ e y (e.basisVector i y) (EuclideanSpace.single i 1)‖
      ≤ ‖fderiv ℝ e y (e.basisVector i y)‖ * ‖(EuclideanSpace.single i (1 : ℝ) : RealFourSpace)‖ :=
        (fderiv ℝ e y (e.basisVector i y)).le_opNorm _
    _ ≤ (‖fderiv ℝ e y‖ * ‖e.basisVector i y‖) * 1 := by
        rw [norm_single_one_eq_one]; gcongr; exact (fderiv ℝ e y).le_opNorm _
    _ ≤ max K 1 * max K 1 := by
        rw [mul_one]
        exact mul_le_mul (norm_coframe_frame_fderiv_le_max hB hy).2.2 (norm_basisVector_le_max_one hB hy i) (norm_nonneg _) hK

end AnnulusBarrier
end MonopoleEquations
