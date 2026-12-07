import MonopoleEquations.PhaseTransitionEnergy.UniformContDiffFrameBounds
import MonopoleEquations.PhaseTransitionEnergy.QuaternionTransitionSign
open scoped Quaternion RealInnerProductSpace ContDiff Topology Manifold
open Set Metric
noncomputable section
namespace MonopoleEquations
namespace QuaternionTransitionSign

open UniformChartBounds

theorem covariantDeriv_cotangentTensor_zero_apply (e : Frame) (u : RealFourSpace → RealFourSpace) (x : RealFourSpace) (i j : Fin 4) :
    covariantDeriv e (Connection.cotangentTensor 0 e) u x i j = fderiv ℝ u x (e.basisVector i x) j - ∑ k, e.connectionCoeff i j k x * u x k := by
  simp [covariantDeriv_apply, covariantDerivAlong, Frame.directionalDeriv, Connection.cotangentTensor_apply]
  ring

section
variable {C : ℝ} (hU : UniformContDiffBoundClosure)
include hU

theorem uniformContDiffBound_selfDualConnectionForm (i : Fin 4) : UniformContDiffBound ⊤ (domain (C := C)) 1 fun n x => (frame n).selfDualConnectionForm x i := by
  have h := uniformContDiffBound_sum hU Finset.univ (fun j n x => ∑ k, ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (quaternionBasis k * star (quaternionBasis j))) ((1 / 4 : ℝ) • (frame n).connectionCoeff i j k x)) isOpen_domain fun j _ =>
    uniformContDiffBound_sum hU Finset.univ _ isOpen_domain fun k _ =>
      uniformContDiffBound_clm_apply hU _ (uniformContDiffBound_smul hU (1 / 4) (uniformContDiffBound_connectionCoeff (C := C) hU i j k))
  refine uniformContDiffBound_congr hU h fun n x _ => ?_
  simp only [Frame.selfDualConnectionForm, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  congr 1; funext j; congr 1; funext k; congr 1; ring

theorem uniformContDiffBound_connectionFormJKPart : UniformContDiffBound ⊤ (domain (C := C)) 0 fun n => (frame n).connectionFormJKPart := by
  refine uniformContDiffBound_piLp hU _ isOpen_domain fun i => ?_
  have h := uniformContDiffBound_sub hU (uniformContDiffBound_selfDualConnectionForm (C := C) hU i)
    (uniformContDiffBound_clm_apply hU ((innerSL ℝ (imaginaryUnits 0)).smulRight (imaginaryUnits 0)) (uniformContDiffBound_selfDualConnectionForm (C := C) hU i))
  refine uniformContDiffBound_congr hU (uniformContDiffBound_mono hU h (Nat.zero_le 1)) fun n x _ => ?_
  simp [Frame.connectionFormJKPart, Frame.connectionFormICoeff, imI_eq_inner_imaginaryUnits_zero]

theorem uniformContDiffBound_connectionFormICoeff_add_gradient : UniformContDiffBound ⊤ (domain (C := C)) 1 fun n y => (frame n).connectionFormICoeff y + (frame n).scaledComplexGradient (1 / 4) (scalarFunction n) y := by
  have hs : UniformContDiffBound ⊤ (domain (C := C)) 1 fun n => (frame n).connectionFormICoeff :=
    uniformContDiffBound_piLp hU _ isOpen_domain fun i => uniformContDiffBound_congr hU (uniformContDiffBound_clm_apply hU (innerSL ℝ (imaginaryUnits 0)) (uniformContDiffBound_selfDualConnectionForm (C := C) hU i))
      fun n x _ => by simp [Frame.connectionFormICoeff, imI_eq_inner_imaginaryUnits_zero]
  have ht : UniformContDiffBound ⊤ (domain (C := C)) 1 fun n => (frame n).scaledComplexGradient (1 / 4) (scalarFunction n) :=
    uniformContDiffBound_congr hU (uniformContDiffBound_smul hU (-(1 / 4)) (uniformContDiffBound_clm_apply hU (leftRightMulCLM (imaginaryUnits 0) 1) (uniformContDiffBound_covariantDeriv (C := C) hU)))
      fun n x _ => rfl
  exact uniformContDiffBound_add hU hs ht

theorem uniformContDiffBound_covariantDeriv_connectionForm_add_gradient : UniformContDiffBound ⊤ (domain (C := C)) 0 fun n => covariantDeriv (frame n) (Connection.cotangentTensor 0 (frame n))
    (fun y => (frame n).connectionFormICoeff y + (frame n).scaledComplexGradient (1 / 4) (scalarFunction n) y) := by
  have hu := uniformContDiffBound_connectionFormICoeff_add_gradient (C := C) hU
  have du := ((uniformContDiffBound_succ_iff hU).1 hu).2
  have u0 := uniformContDiffBound_mono hU hu (Nat.zero_le 1)
  refine uniformContDiffBound_piLp hU _ isOpen_domain fun i => uniformContDiffBound_piLp hU _ isOpen_domain fun j => ?_
  have h := uniformContDiffBound_sub hU (uniformContDiffBound_clm_apply hU (piLpProj ℝ j) (uniformContDiffBound_bilinear hU (ContinuousLinearMap.id ℝ (RealFourSpace →L[ℝ] RealFourSpace)) du
      (uniformContDiffBound_mono hU (uniformContDiffBound_basisVector (C := C) hU i) (Nat.zero_le 1))))
    (uniformContDiffBound_sum hU Finset.univ (fun k n x => (frame n).connectionCoeff i j k x *
        piLpProj ℝ k ((frame n).connectionFormICoeff x + (frame n).scaledComplexGradient (1 / 4) (scalarFunction n) x)) isOpen_domain fun k _ =>
      uniformContDiffBound_mul hU (uniformContDiffBound_mono hU (uniformContDiffBound_connectionCoeff (C := C) hU i j k) (Nat.zero_le 1)) (uniformContDiffBound_clm_apply hU (piLpProj ℝ k) u0))
  refine uniformContDiffBound_congr hU h fun n x _ => ?_
  rw [covariantDeriv_cotangentTensor_zero_apply]; rfl
end

theorem exists_bound_curvature_of_frameBoundedOn [Fact CurvatureOfInducedConnections] (C : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ {e : Frame} {g : RealFourSpace → ℝ} {W : Set RealFourSpace} {x : RealFourSpace},
    IsOpen W → W ⊆ ball 0 1 → x ∈ W → e.IsSmoothOn W → FrameBoundedOn e (ball 0 1) 12 C →
    ContDiffOn ℝ ∞ g W → IteratedFDerivBoundedOn g (ball 0 1) 12 C →
    (∀ i j k l, |e.curvatureTensor x i j k l| ≤ K) ∧ ‖covariantDeriv e (0 : Connection ℝ) g x‖ ≤ K ∧ ‖e.connectionFormJKPart x‖ ≤ K ∧
      ‖e.twistSelfDualCurvature (e.scaledComplexGradient (1 / 4) g) x‖ ≤ K ∧ ‖e.twistAntiSelfDualCurvature (e.scaledComplexGradient (1 / 4) g) x‖ ≤ K := by
  have hU := uniformContDiffBoundClosure_holds
  obtain ⟨C1, -, h1⟩ := exists_curvature_deriv_bound_of_frameBoundedOn C
  obtain ⟨C2, h2⟩ := exists_bound_of_uniformContDiffBound_zero (uniformContDiffBound_connectionFormJKPart (C := C) hU)
  obtain ⟨C3, h3⟩ := exists_bound_of_uniformContDiffBound_zero (uniformContDiffBound_clm_apply hU (selfDualComponents ℝ ∘L antisymmetrize ℝ) (uniformContDiffBound_covariantDeriv_connectionForm_add_gradient (C := C) hU))
  obtain ⟨C4, h4⟩ := exists_bound_of_uniformContDiffBound_zero (uniformContDiffBound_clm_apply hU (antiSelfDualComponents ℝ ∘L antisymmetrize ℝ) (uniformContDiffBound_covariantDeriv_connectionForm_add_gradient (C := C) hU))
  refine ⟨max (max C1 C2) (max (max C3 C4) 1), by positivity,
    fun {e g W x} hW hWb hx he hFe hg hFg => ?_⟩
  let n : BoundedFrameData C := ⟨(e, g, W), hW, hWb, he, hFe, hg, hFg⟩
  obtain ⟨hr, hc, -⟩ := h1 e g W hW hWb he hFe hg hFg x hx
  have m1 : C1 ≤ max (max C1 C2) (max (max C3 C4) 1) := (le_max_left _ _).trans (le_max_left _ _)
  have m2 : C2 ≤ max (max C1 C2) (max (max C3 C4) 1) := (le_max_right _ _).trans (le_max_left _ _)
  have m3 : C3 ≤ max (max C1 C2) (max (max C3 C4) 1) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have m4 : C4 ≤ max (max C1 C2) (max (max C3 C4) 1) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  refine ⟨fun i j k l => ?_, hc.trans m1, (h2 n x hx).trans m2, (h3 n x hx).trans m3,
    (h4 n x hx).trans m4⟩
  have : |e.curvatureTensor x i j k l| = ‖e.curvatureAsTensor x i j k l‖ := by simp [Frame.curvatureAsTensor]
  rw [this]
  exact (((PiLp.norm_apply_le _ l).trans (PiLp.norm_apply_le _ k)).trans
    ((PiLp.norm_apply_le _ j).trans (PiLp.norm_apply_le _ i))).trans (hr.trans m1)

end QuaternionTransitionSign
end MonopoleEquations
