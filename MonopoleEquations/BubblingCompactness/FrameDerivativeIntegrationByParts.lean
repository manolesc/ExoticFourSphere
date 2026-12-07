import MonopoleEquations.BubblingCompactness.FrameFormalAdjointDerivative
open scoped ContDiff Topology
open MeasureTheory Filter Set
noncomputable section
namespace MonopoleEquations
namespace FrameIntegrationByParts

theorem integral_mul_directionalDeriv_eq_integral_formalAdjoint_mul {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (i : Fin 4) {φ v : RealFourSpace → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U)
    (hv : ContDiffOn ℝ ∞ v U) :
    ∫ y, φ y * e.directionalDeriv i v y = ∫ y, formalAdjointFrameDeriv e i φ y * v y := by
  have hU := he.isOpen
  have hp : ∀ a, ContDiff ℝ ∞ (mulFrameCoord e i a φ) := fun a => contDiff_mulFrameCoord he hφ hφU i a
  have hpz : ∀ a y, y ∉ tsupport φ → mulFrameCoord e i a φ y = 0 := fun a y hy => by
    simp [mulFrameCoord, image_eq_zero_of_notMem_tsupport hy]
  have hvc : ContinuousOn v U := hv.continuousOn
  have hdvc : ∀ a, ContinuousOn (fun y => fderiv ℝ v y (stdBasisVector a)) U := fun a =>
    (hv.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  have hdp : ∀ a, Continuous (fun y => fderiv ℝ (mulFrameCoord e i a φ) y (stdBasisVector a)) := fun a =>
    ((hp a).continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 : ∀ y, φ y * e.directionalDeriv i v y = ∑ a, mulFrameCoord e i a φ y * fderiv ℝ v y (stdBasisVector a) := fun y => by
    simp only [Frame.directionalDeriv]
    conv_lhs => rw [eq_sum_smul_stdBasisVector (e.basisVector i y)]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_smul, smul_eq_mul, mulFrameCoord, frameCoord]
    ring
  have h2 : ∀ y, formalAdjointFrameDeriv e i φ y * v y = ∑ a, -(fderiv ℝ (mulFrameCoord e i a φ) y (stdBasisVector a) * v y) := fun y => by
    simp [formalAdjointFrameDeriv, Finset.sum_mul]
  simp_rw [h1, h2]
  have i1 : ∀ a, Integrable (fun y => fderiv ℝ (mulFrameCoord e i a φ) y (stdBasisVector a) * v y) := fun a =>
    integrable_of_continuousOn_of_tsupport_subset hU hφc hφU ((hdp a).continuousOn.mul hvc) fun y hy => by simp [fderiv_mulFrameCoord_eq_zero_of_not_mem_tsupport e i a hy]
  have i2 : ∀ a, Integrable (fun y => mulFrameCoord e i a φ y * fderiv ℝ v y (stdBasisVector a)) := fun a =>
    integrable_of_continuousOn_of_tsupport_subset hU hφc hφU ((hp a).continuous.continuousOn.mul (hdvc a)) fun y hy => by simp [hpz a y hy]
  have i3 : ∀ a, Integrable (fun y => mulFrameCoord e i a φ y * v y) := fun a =>
    integrable_of_continuousOn_of_tsupport_subset hU hφc hφU ((hp a).continuous.continuousOn.mul hvc) fun y hy => by simp [hpz a y hy]
  rw [integral_finsetSum _ (fun a _ => i2 a), integral_finsetSum _ (fun a _ =>
    show Integrable (fun y => -(fderiv ℝ (mulFrameCoord e i a φ) y (stdBasisVector a) * v y)) from (i1 a).neg)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_neg]
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (i1 a) (i2 a) (i3 a)
    (fun x _ => (hp a).differentiable (by simp) x) fun x hx => ?_
  have hxU : x ∈ U := hφU (tsupport_mulFrameCoord_subset e i a φ hx)
  exact (hv.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)

end FrameIntegrationByParts
end MonopoleEquations
