import MonopoleEquations.BubblingCompactness.FrameFormalAdjointBounds
open scoped ContDiff Topology
open MeasureTheory Filter Set
noncomputable section
namespace MonopoleEquations
namespace FrameIntegrationByParts

theorem norm_fderiv_formalAdjointFrameDeriv_le {e : Frame} {U : Set RealFourSpace} {K : ℝ} (he : e.IsSmoothOn U) (hK : FrameBoundedOn e U 2 K)
    (i : Fin 4) {f : RealFourSpace → ℝ} (hf : ContDiff ℝ ∞ f) {y : RealFourSpace} (hy : y ∈ U) :
    ‖fderiv ℝ (formalAdjointFrameDeriv e i f) y‖ ≤
      4 * K * (|f y| + 2 * ‖fderiv ℝ f y‖ + ‖fderiv ℝ (fderiv ℝ f) y‖) := by
  have hU := he.isOpen
  have hc : ∀ a, ContDiffAt ℝ ∞ (mulFrameCoord e i a f) y := fun a =>
    (hf.contDiffOn.mul (contDiffOn_frameCoord he i a)).contDiffAt (hU.mem_nhds hy)
  have hc1 : ∀ a, ContDiffAt ℝ 1 (fderiv ℝ (mulFrameCoord e i a f)) y := fun a =>
    (hc a).fderiv_right (WithTop.coe_le_coe.2 le_top)
  set g : Fin 4 → RealFourSpace → ℝ := fun a => ContinuousLinearMap.apply ℝ ℝ (stdBasisVector a) ∘ fderiv ℝ (mulFrameCoord e i a f)
    with hg
  have hgd : ∀ a, DifferentiableAt ℝ (g a) y := fun a =>
    (ContinuousLinearMap.apply ℝ ℝ (stdBasisVector a)).differentiableAt.comp y
      ((hc1 a).differentiableAt one_ne_zero)
  have hadj : formalAdjointFrameDeriv e i f = fun z => -∑ a, g a z := rfl
  have hD : HasFDerivAt (formalAdjointFrameDeriv e i f) (-∑ a, fderiv ℝ (g a) y) y := by
    rw [hadj]
    have h := (HasFDerivAt.sum (u := Finset.univ) fun a _ => (hgd a).hasFDerivAt).neg
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [Finset.sum_apply])
  rw [hD.fderiv, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ a ∈ (Finset.univ : Finset (Fin 4)), ‖fderiv ℝ (g a) y‖ ≤
      K * (|f y| + 2 * ‖fderiv ℝ f y‖ + ‖fderiv ℝ (fderiv ℝ f) y‖) := fun a _ => by
    have hA : ‖ContinuousLinearMap.apply ℝ ℝ (stdBasisVector a)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
      calc ‖ContinuousLinearMap.apply ℝ ℝ (stdBasisVector a) T‖ = ‖T (stdBasisVector a)‖ := rfl
        _ ≤ ‖T‖ * ‖stdBasisVector a‖ := T.le_opNorm _
        _ = 1 * ‖T‖ := by simp [stdBasisVector]
    rw [← norm_iteratedFDeriv_one]
    calc ‖iteratedFDeriv ℝ 1 (g a) y‖
        ≤ ‖ContinuousLinearMap.apply ℝ ℝ (stdBasisVector a)‖ *
            ‖iteratedFDeriv ℝ 1 (fderiv ℝ (mulFrameCoord e i a f)) y‖ :=
          (ContinuousLinearMap.apply ℝ ℝ (stdBasisVector a)).norm_iteratedFDeriv_comp_left (hc1 a) le_rfl
      _ ≤ 1 * ‖iteratedFDeriv ℝ 1 (fderiv ℝ (mulFrameCoord e i a f)) y‖ := by gcongr
      _ = ‖iteratedFDeriv ℝ 2 (mulFrameCoord e i a f) y‖ := by rw [one_mul, norm_iteratedFDeriv_fderiv]
      _ ≤ _ := norm_iteratedFDeriv_two_mulFrameCoord_le he hK i a hf hy
  refine (Finset.sum_le_sum hb).trans (le_of_eq ?_)
  simp; ring

end FrameIntegrationByParts
end MonopoleEquations
