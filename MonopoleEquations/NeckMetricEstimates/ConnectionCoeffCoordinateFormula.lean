import MonopoleEquations.NeckMetricEstimates.ComplexSecondDerivative
import MonopoleEquations.ConnectionsAndCurvature.FrameStructureCoefficients
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace FrameStructureFunctions
open _root_.MonopoleEquations.Frame

theorem fderiv_inner_coframe_add_coframe_fderiv_eq_zero {e : Frame} {U : Set RealFourSpace} (h : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) (i j k : Fin 4) :
    fderiv ℝ (fun y => ⟪e.coframe y (e.basisVector j x), e.coframe y (e.basisVector k x)⟫) x (e.basisVector i x) +
      e.coframe x (fderiv ℝ (e.basisVector j) x (e.basisVector i x)) k + e.coframe x (fderiv ℝ (e.basisVector k) x (e.basisVector i x)) j = 0 := by
  have hco : DifferentiableAt ℝ e.coframe x := h.differentiableAt h.contDiffOn_coframe hx
  have hj : DifferentiableAt ℝ (e.basisVector j) x := h.differentiableAt (h.contDiffOn_basisVector j) hx
  have hk : DifferentiableAt ℝ (e.basisVector k) x := h.differentiableAt (h.contDiffOn_basisVector k) hx
  have hF : (fun y => ⟪e.coframe y (e.basisVector j y), e.coframe y (e.basisVector k y)⟫) =ᶠ[𝓝 x]
      fun _ => ⟪(EuclideanSpace.single j (1 : ℝ) : RealFourSpace), EuclideanSpace.single k 1⟫ := by
    filter_upwards [h.isOpen.mem_nhds hx] with y hy
    simp only [Frame.basisVector, h.coframe_apply_frame hy]
  have h0 := directionalDeriv_congr (e := e) hF i
  rw [directionalDeriv_const, directionalDeriv_inner ((hco.clm_apply hj)) (hco.clm_apply hk), directionalDeriv_clm_apply hco hj,
    directionalDeriv_clm_apply hco hk] at h0
  have hG : e.directionalDeriv i (fun y => ⟪e.coframe y (e.basisVector j x), e.coframe y (e.basisVector k x)⟫) x =
      ⟪e.directionalDeriv i e.coframe x (e.basisVector j x), e.coframe x (e.basisVector k x)⟫ + ⟪e.coframe x (e.basisVector j x), e.directionalDeriv i e.coframe x (e.basisVector k x)⟫ := by
    rw [directionalDeriv_inner (hco.clm_apply (differentiableAt_const _)) (hco.clm_apply (differentiableAt_const _)),
      directionalDeriv_clm_apply hco (differentiableAt_const _), directionalDeriv_clm_apply hco (differentiableAt_const _)]
    simp
  change e.directionalDeriv i (fun y => ⟪e.coframe y (e.basisVector j x), e.coframe y (e.basisVector k x)⟫) x + e.coframe x (e.directionalDeriv i (e.basisVector j) x) k +
    e.coframe x (e.directionalDeriv i (e.basisVector k) x) j = 0
  rw [hG]
  have cj : e.coframe x (e.basisVector j x) = EuclideanSpace.single j 1 := h.coframe_apply_frame hx _
  have ck : e.coframe x (e.basisVector k x) = EuclideanSpace.single k 1 := h.coframe_apply_frame hx _
  rw [cj, ck] at h0 ⊢
  simp only [inner_add_left, inner_add_right, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_left] at h0 ⊢
  simp only [one_mul, conj_trivial, map_one] at h0 ⊢
  linarith

theorem structureCoeff_eq_coframe_fderiv_sub (e : Frame) (i j k : Fin 4) (x : RealFourSpace) :
    e.structureCoeff i j k x = e.coframe x (fderiv ℝ (e.basisVector j) x (e.basisVector i x)) k - e.coframe x (fderiv ℝ (e.basisVector i) x (e.basisVector j x)) k := by
  simp only [Frame.structureCoeff, VectorField.lieBracket_eq, map_sub, PiLp.sub_apply]

end FrameStructureFunctions

open FrameStructureFunctions in
theorem connectionCoeffCoordinateFormula_holds : ConnectionCoeffCoordinateFormula := by
  intro e U h x hx i j k
  dsimp only
  have h1 := fderiv_inner_coframe_add_coframe_fderiv_eq_zero h hx i j k
  have h2 := fderiv_inner_coframe_add_coframe_fderiv_eq_zero h hx j i k
  have h3 := fderiv_inner_coframe_add_coframe_fderiv_eq_zero h hx k i j
  simp only [Frame.connectionCoeff, structureCoeff_eq_coframe_fderiv_sub]
  linarith

instance instFactConnectionCoeffCoordinateFormula : Fact ConnectionCoeffCoordinateFormula := ⟨connectionCoeffCoordinateFormula_holds⟩

end MonopoleEquations
