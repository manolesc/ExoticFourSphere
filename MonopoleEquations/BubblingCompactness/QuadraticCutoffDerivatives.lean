import MonopoleEquations.BubblingCompactness.EllipticRegularityStatements
open scoped ContDiff RealInnerProductSpace
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace QuadraticCutoffEstimate

theorem directionalDeriv_mul_of_differentiableAt (e : Frame) (i : Fin 4) (u v : RealFourSpace → ℝ) (y : RealFourSpace) (hu : DifferentiableAt ℝ u y)
    (hv : DifferentiableAt ℝ v y) :
    e.directionalDeriv i (fun z => u z * v z) y = u y * e.directionalDeriv i v y + v y * e.directionalDeriv i u y := by
  unfold Frame.directionalDeriv
  have h := hu.hasFDerivAt.mul hv.hasFDerivAt
  rw [show (fun z => u z * v z) = u * v from rfl, h.fderiv]
  simp [inner_sub_left]

theorem norm_basisVector_le (e : Frame) (i : Fin 4) (y : RealFourSpace) : ‖e.basisVector i y‖ ≤ ‖e y‖ := by
  unfold Frame.basisVector
  calc ‖e y (EuclideanSpace.single i 1)‖ ≤ ‖e y‖ * ‖(EuclideanSpace.single i (1:ℝ) : RealFourSpace)‖ :=
        (e y).le_opNorm _
    _ = ‖e y‖ := by simp

def quadraticCutoff (x : RealFourSpace) (r : ℝ) (y : RealFourSpace) : ℝ := (r / 2) ^ 2 - ‖y - x‖ ^ 2

theorem contDiff_quadraticCutoff (x : RealFourSpace) (r : ℝ) : ContDiff ℝ ∞ (quadraticCutoff x r) := by
  unfold quadraticCutoff
  exact contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)

def frameDerivQuadraticCutoff (e : Frame) (x : RealFourSpace) (i : Fin 4) (y : RealFourSpace) : ℝ := -(2 * ⟪y - x, e.basisVector i y⟫)

theorem directionalDeriv_quadraticCutoff (e : Frame) (x : RealFourSpace) (r : ℝ) (i : Fin 4) : e.directionalDeriv i (quadraticCutoff x r) = frameDerivQuadraticCutoff e x i := by
  funext y
  unfold Frame.directionalDeriv quadraticCutoff frameDerivQuadraticCutoff
  have h : HasFDerivAt (fun y : RealFourSpace => (r / 2) ^ 2 - ‖y - x‖ ^ 2)
      (0 - 2 • (innerSL ℝ (y - x)).comp (ContinuousLinearMap.id ℝ RealFourSpace)) y :=
    (hasFDerivAt_const _ _).sub (((hasFDerivAt_id y).sub_const x).norm_sq)
  rw [h.fderiv]
  simp
  rw [inner_sub_left]

theorem sq_frameDerivQuadraticCutoff_le (e : Frame) (x : RealFourSpace) (r K : ℝ) (i : Fin 4) (y : RealFourSpace) (hy : ‖y - x‖ ≤ r / 2)
    (hK : ‖e y‖ ≤ K) : (frameDerivQuadraticCutoff e x i y) ^ 2 ≤ r ^ 2 * K ^ 2 := by
  unfold frameDerivQuadraticCutoff
  have h1 := abs_real_inner_le_norm (y - x) (e.basisVector i y)
  have h2 := norm_basisVector_le e i y
  have h3 : |2 * ⟪y - x, e.basisVector i y⟫| ≤ r * K := by
    rw [abs_mul]
    have := norm_nonneg (y - x); have := norm_nonneg (e.basisVector i y)
    have : ‖y - x‖ * ‖e.basisVector i y‖ ≤ (r / 2) * K :=
      mul_le_mul hy (h2.trans hK) (norm_nonneg _) (by linarith)
    norm_num; nlinarith
  have : (-(2 * ⟪y - x, e.basisVector i y⟫)) ^ 2 = |2 * ⟪y - x, e.basisVector i y⟫| ^ 2 := by
    rw [sq_abs, neg_sq]
  rw [this, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h3 2

theorem abs_directionalDeriv_frameDerivQuadraticCutoff_le (e : Frame) (x : RealFourSpace) (r K : ℝ) (i : Fin 4) (y : RealFourSpace) (hr : r ≤ 1)
    (hy : ‖y - x‖ ≤ r / 2) (he : DifferentiableAt ℝ e y) (hK0 : ‖e y‖ ≤ K)
    (hK1 : ‖fderiv ℝ e y‖ ≤ K) : |e.directionalDeriv i (frameDerivQuadraticCutoff e x i) y| ≤ 3 * K ^ 2 := by
  have hv : HasFDerivAt (fun z => e z (EuclideanSpace.single i (1:ℝ)))
      ((e y).comp (0 : RealFourSpace →L[ℝ] RealFourSpace) + (fderiv ℝ e y).flip (EuclideanSpace.single i 1)) y :=
    he.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)
  have hin := ((hasFDerivAt_id y).sub_const x).inner ℝ hv
  have hg := (hin.const_mul 2).neg
  have hfun : frameDerivQuadraticCutoff e x i = fun z => -(2 * ⟪id z - x, e z (EuclideanSpace.single i (1:ℝ))⟫) := by
    funext z; rfl
  unfold Frame.directionalDeriv
  rw [hfun, show (fun z => -(2 * ⟪id z - x, e z (EuclideanSpace.single i (1:ℝ))⟫)) =
    -(fun z => 2 * ⟪id z - x, e z (EuclideanSpace.single i (1:ℝ))⟫) from rfl, hg.fderiv]
  simp
  have hs : (e y) (EuclideanSpace.single i (1:ℝ)) = e.basisVector i y := rfl
  rw [hs]
  set v := e.basisVector i y
  have hK : 0 ≤ K := (norm_nonneg _).trans hK0
  have hvK : ‖v‖ ≤ K := (norm_basisVector_le e i y).trans hK0
  have hD : ‖(fderiv ℝ e y v) (EuclideanSpace.single i (1:ℝ))‖ ≤ K * K := by
    calc ‖(fderiv ℝ e y v) (EuclideanSpace.single i (1:ℝ))‖
        ≤ ‖fderiv ℝ e y v‖ * ‖(EuclideanSpace.single i (1:ℝ) : RealFourSpace)‖ := (fderiv ℝ e y v).le_opNorm _
      _ = ‖fderiv ℝ e y v‖ := by simp
      _ ≤ ‖fderiv ℝ e y‖ * ‖v‖ := (fderiv ℝ e y).le_opNorm _
      _ ≤ K * K := mul_le_mul hK1 hvK (norm_nonneg _) hK
  have h1 := abs_real_inner_le_norm (y - x) ((fderiv ℝ e y v) (EuclideanSpace.single i (1:ℝ)))
  have h2 := abs_real_inner_le_norm v v
  have h3 : ‖y - x‖ * ‖(fderiv ℝ e y v) (EuclideanSpace.single i (1:ℝ))‖ ≤ (1 / 2) * (K * K) :=
    mul_le_mul (by linarith) hD (norm_nonneg _) (by norm_num)
  have h4 : ‖v‖ * ‖v‖ ≤ K * K := mul_le_mul hvK hvK (norm_nonneg _) hK
  have h5 := abs_add_le (⟪y - x, (fderiv ℝ e y v) (EuclideanSpace.single i (1:ℝ))⟫) ⟪v, v⟫
  nlinarith

end QuadraticCutoffEstimate
end MonopoleEquations
