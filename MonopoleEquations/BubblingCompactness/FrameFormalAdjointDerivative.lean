import MonopoleEquations.BubblingCompactness.LocalConfigurationEnergy
open scoped ContDiff Topology
open MeasureTheory Filter Set
noncomputable section
namespace MonopoleEquations
namespace FrameIntegrationByParts

abbrev stdBasisVector (a : Fin 4) : RealFourSpace := EuclideanSpace.single a 1

def frameCoord (e : Frame) (i a : Fin 4) (y : RealFourSpace) : ℝ := e.basisVector i y a

def mulFrameCoord (e : Frame) (i a : Fin 4) (f : RealFourSpace → ℝ) (z : RealFourSpace) : ℝ := f z * frameCoord e i a z

def formalAdjointFrameDeriv (e : Frame) (i : Fin 4) (f : RealFourSpace → ℝ) (y : RealFourSpace) : ℝ :=
  -∑ a, fderiv ℝ (mulFrameCoord e i a f) y (stdBasisVector a)

def applyBasisCoordCLM (i a : Fin 4) : (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] ℝ :=
  (EuclideanSpace.proj a : RealFourSpace →L[ℝ] ℝ).comp (ContinuousLinearMap.apply ℝ RealFourSpace (stdBasisVector i))

theorem frameCoord_eq (e : Frame) (i a : Fin 4) : frameCoord e i a = applyBasisCoordCLM i a ∘ e := by
  funext y; rfl

theorem norm_applyBasisCoordCLM_le (i a : Fin 4) : ‖applyBasisCoordCLM i a‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
  calc ‖applyBasisCoordCLM i a T‖ = ‖(T (stdBasisVector i)) a‖ := rfl
    _ ≤ ‖T (stdBasisVector i)‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖T‖ * ‖stdBasisVector i‖ := T.le_opNorm _
    _ = 1 * ‖T‖ := by simp [stdBasisVector]

theorem contDiffOn_frameCoord {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (i a : Fin 4) :
    ContDiffOn ℝ ∞ (frameCoord e i a) U := by
  rw [frameCoord_eq]; exact (applyBasisCoordCLM i a).contDiff.comp_contDiffOn he.contDiffOn

theorem contDiffOn_directionalDeriv {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (i : Fin 4) {f : RealFourSpace → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (e.directionalDeriv i f) U :=
  (hf.fderiv_of_isOpen he.isOpen (by simp)).clm_apply (he.contDiffOn.clm_apply contDiffOn_const)

theorem contDiff_of_contDiffOn_of_tsupport_subset {U : Set RealFourSpace} {f : RealFourSpace → ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hs : tsupport f ⊆ U) : ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ U
  · exact hf.contDiffAt (hU.mem_nhds hy)
  · have h : y ∉ tsupport f := fun h => hy (hs h)
    rw [notMem_tsupport_iff_eventuallyEq] at h
    exact contDiffAt_const.congr_of_eventuallyEq h

theorem continuous_of_continuousOn_of_tsupport_subset {U : Set RealFourSpace} {f : RealFourSpace → ℝ} (hU : IsOpen U)
    (hf : ContinuousOn f U) (hs : tsupport f ⊆ U) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ U
  · exact hf.continuousAt (hU.mem_nhds hy)
  · have h : y ∉ tsupport f := fun h => hy (hs h)
    rw [notMem_tsupport_iff_eventuallyEq] at h
    exact continuousAt_const.congr h.symm

theorem integrable_of_continuousOn_of_tsupport_subset {U : Set RealFourSpace} {φ F : RealFourSpace → ℝ} (hU : IsOpen U) (hφ : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) (hF : ContinuousOn F U) (hsF : ∀ y, y ∉ tsupport φ → F y = 0) :
    Integrable F := by
  have hs : tsupport F ⊆ tsupport φ :=
    closure_minimal (fun y hy => by by_contra h; exact hy (hsF y h)) (isClosed_tsupport _)
  exact (continuous_of_continuousOn_of_tsupport_subset hU hF (hs.trans hφU)).integrable_of_hasCompactSupport
    (hφ.mono' ((subset_tsupport F).trans hs))

theorem eq_sum_smul_stdBasisVector (x : RealFourSpace) : x = ∑ a, x a • stdBasisVector a := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr x]
  simp [stdBasisVector]

theorem tsupport_mulFrameCoord_subset (e : Frame) (i a : Fin 4) (f : RealFourSpace → ℝ) : tsupport (mulFrameCoord e i a f) ⊆ tsupport f :=
  tsupport_mul_subset_left

theorem contDiff_mulFrameCoord {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {f : RealFourSpace → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfU : tsupport f ⊆ U) (i a : Fin 4) : ContDiff ℝ ∞ (mulFrameCoord e i a f) :=
  contDiff_of_contDiffOn_of_tsupport_subset he.isOpen (hf.contDiffOn.mul (contDiffOn_frameCoord he i a))
    ((tsupport_mulFrameCoord_subset e i a f).trans hfU)

theorem fderiv_mulFrameCoord_eq_zero_of_not_mem_tsupport (e : Frame) (i a : Fin 4) {f : RealFourSpace → ℝ} {y : RealFourSpace} (hy : y ∉ tsupport f) :
    fderiv ℝ (mulFrameCoord e i a f) y = 0 :=
  fderiv_of_notMem_tsupport ℝ fun h => hy (tsupport_mulFrameCoord_subset e i a f h)

theorem formalAdjointFrameDeriv_eq_zero_of_not_mem_tsupport (e : Frame) (i : Fin 4) {f : RealFourSpace → ℝ} {y : RealFourSpace} (hy : y ∉ tsupport f) :
    formalAdjointFrameDeriv e i f y = 0 := by
  simp [formalAdjointFrameDeriv, fderiv_mulFrameCoord_eq_zero_of_not_mem_tsupport e i _ hy]

theorem tsupport_formalAdjointFrameDeriv_subset (e : Frame) (i : Fin 4) (f : RealFourSpace → ℝ) : tsupport (formalAdjointFrameDeriv e i f) ⊆ tsupport f :=
  closure_minimal (fun y hy => by by_contra h; exact hy (formalAdjointFrameDeriv_eq_zero_of_not_mem_tsupport e i h)) (isClosed_tsupport _)

theorem contDiff_formalAdjointFrameDeriv {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) (i : Fin 4) {f : RealFourSpace → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfU : tsupport f ⊆ U) : ContDiff ℝ ∞ (formalAdjointFrameDeriv e i f) := by
  unfold formalAdjointFrameDeriv
  refine ContDiff.neg (ContDiff.sum fun a _ => ?_)
  exact (contDiff_infty_iff_fderiv.1 (contDiff_mulFrameCoord he hf hfU i a)).2.clm_apply contDiff_const

end FrameIntegrationByParts
end MonopoleEquations
