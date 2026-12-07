import MonopoleEquations.BubblingCompactness.JetDensityInequalities
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusBarrier

def frameInverse (e : Frame) (z : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace := (e z).inverse

def frameDistSq (e : Frame) (z y : RealFourSpace) : ℝ := ⟪frameInverse e z (y - z), frameInverse e z (y - z)⟫

def twiceFrameInner (e : Frame) (z : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] ℝ :=
  (2 : ℝ) • (((ContinuousLinearMap.compL ℝ RealFourSpace RealFourSpace ℝ).flip (frameInverse e z)).comp ((innerSL ℝ).comp (frameInverse e z)))

theorem twiceFrameInner_apply (e : Frame) (z a b : RealFourSpace) : twiceFrameInner e z a b = 2 * ⟪frameInverse e z a, frameInverse e z b⟫ := by
  simp [twiceFrameInner]

theorem hasFDerivAt_frameInverse_sub (e : Frame) (z y : RealFourSpace) :
    HasFDerivAt (fun y : RealFourSpace => frameInverse e z (y - z)) (frameInverse e z) y := by
  have := ((frameInverse e z).hasFDerivAt (x := y - z)).comp y ((hasFDerivAt_id y).sub_const z)
  simpa [Function.comp_def] using this

theorem hasFDerivAt_frameDistSq (e : Frame) (z y : RealFourSpace) : HasFDerivAt (frameDistSq e z) (twiceFrameInner e z (y - z)) y := by
  have hs := hasFDerivAt_frameInverse_sub e z y
  have h := hs.inner ℝ hs
  refine HasFDerivAt.congr_fderiv (f := frameDistSq e z) h ?_
  ext v
  rw [twiceFrameInner_apply]
  simp [fderivInnerCLM_apply, real_inner_comm]
  ring

theorem fderiv_frameDistSq (e : Frame) (z : RealFourSpace) : fderiv ℝ (frameDistSq e z) = fun y => twiceFrameInner e z (y - z) :=
  funext fun y => (hasFDerivAt_frameDistSq e z y).fderiv

theorem fderiv_fderiv_frameDistSq (e : Frame) (z y : RealFourSpace) : fderiv ℝ (fderiv ℝ (frameDistSq e z)) y = twiceFrameInner e z := by
  rw [fderiv_frameDistSq]
  have := ((twiceFrameInner e z).hasFDerivAt (x := y - z)).comp y ((hasFDerivAt_id y).sub_const z)
  simpa [Function.comp_def] using this.fderiv

theorem contDiff_frameDistSq (e : Frame) (z : RealFourSpace) : ContDiff ℝ ∞ (frameDistSq e z) := by
  have h : ContDiff ℝ ∞ (fun y : RealFourSpace => frameInverse e z (y - z)) :=
    (frameInverse e z).contDiff.comp (contDiff_id.sub contDiff_const)
  exact h.inner ℝ h

theorem frameDistSq_eq_norm_sq (e : Frame) (z y : RealFourSpace) : frameDistSq e z y = ‖frameInverse e z (y - z)‖ ^ 2 := by
  unfold frameDistSq; rw [real_inner_self_eq_norm_sq]

theorem frameDistSq_pos {e : Frame} {z : RealFourSpace} (hT : (e z).IsInvertible) {y : RealFourSpace} (hy : y ≠ z) :
    0 < frameDistSq e z y := by
  rw [frameDistSq_eq_norm_sq]
  have : frameInverse e z (y - z) ≠ 0 := by
    intro h0
    apply hy
    have := hT.self_apply_inverse (y - z)
    have h0' : (e z).inverse (y - z) = 0 := h0
    rw [h0', map_zero] at this
    exact (sub_eq_zero.mp this.symm)
  positivity

theorem norm_sub_sq_le_and_frameDistSq_le_mul {e : Frame} {z : RealFourSpace} (hT : (e z).IsInvertible) {K1 : ℝ}
    (h1 : ‖frameInverse e z‖ ≤ K1) (h2 : ‖e z‖ ≤ K1) (y : RealFourSpace) :
    ‖y - z‖ ^ 2 ≤ K1 ^ 2 * frameDistSq e z y ∧ frameDistSq e z y ≤ K1 ^ 2 * ‖y - z‖ ^ 2 := by
  rw [frameDistSq_eq_norm_sq]
  have hK : 0 ≤ K1 := (norm_nonneg _).trans h1
  constructor
  · have hw : e z (frameInverse e z (y - z)) = y - z := hT.self_apply_inverse (y - z)
    have : ‖y - z‖ ≤ K1 * ‖frameInverse e z (y - z)‖ := by
      calc ‖y - z‖ = ‖e z (frameInverse e z (y - z))‖ := by rw [hw]
        _ ≤ ‖e z‖ * ‖frameInverse e z (y - z)‖ := (e z).le_opNorm _
        _ ≤ K1 * ‖frameInverse e z (y - z)‖ := by gcongr
    have h0 : 0 ≤ ‖y - z‖ := norm_nonneg _
    nlinarith
  · have : ‖frameInverse e z (y - z)‖ ≤ K1 * ‖y - z‖ :=
      ((frameInverse e z).le_opNorm _).trans (by gcongr)
    have h0 : 0 ≤ ‖frameInverse e z (y - z)‖ := norm_nonneg _
    nlinarith

theorem directionalDeriv_frameDistSq (e : Frame) (z : RealFourSpace) (i : Fin 4) (y : RealFourSpace) :
    e.directionalDeriv i (frameDistSq e z) y = 2 * ⟪frameInverse e z (y - z), frameInverse e z (e.basisVector i y)⟫ := by
  simp only [Frame.directionalDeriv, fderiv_frameDistSq, twiceFrameInner_apply]

theorem frameSumSecondDeriv_frameDistSq (hL : FrameSumSecondDerivRules) {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (z : RealFourSpace) {y : RealFourSpace}
    (hy : y ∈ U) :
    frameSumSecondDeriv e (frameDistSq e z) y = ∑ i, (2 * ⟪frameInverse e z (e.basisVector i y), frameInverse e z (e.basisVector i y)⟫ +
      2 * ⟪frameInverse e z (y - z), frameInverse e z (fderiv ℝ (e.basisVector i) y (e.basisVector i y))⟫) := by
  rw [(hL e U he).2.2.2 (frameDistSq e z) (contDiff_frameDistSq e z).contDiffOn y hy]
  rw [fderiv_fderiv_frameDistSq]
  simp only [fderiv_frameDistSq, twiceFrameInner_apply]

end AnnulusBarrier
end MonopoleEquations
