import MonopoleEquations.NeckMetricEstimates.ChartAndCurvatureHypotheses
import FourManifoldQuotient.EtaleQuotientGluing.LocalDiffeomorphCriterion
open scoped ContDiff Manifold Topology
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace FrameChangeLocalDiffeomorph

theorem frame_apply_coframe_apply {e : Frame} {x : RealFourSpace} (h : (e x).IsInvertible) (w : RealFourSpace) : e x (e.coframe x w) = w :=
  h.self_apply_inverse w
theorem coframe_apply_frame_apply {e : Frame} {x : RealFourSpace} (h : (e x).IsInvertible) (w : RealFourSpace) : e.coframe x (e x w) = w :=
  h.inverse_apply_self w

theorem bijective_of_isInvertible {L : RealFourSpace →L[ℝ] RealFourSpace} (h : L.IsInvertible) : Function.Bijective L := by
  obtain ⟨M, rfl⟩ := h; exact M.bijective

theorem fderiv_isInvertible_of_frameChangeDerivative {e e' : Frame} {φ : RealFourSpace → RealFourSpace} {u : RealFourSpace} (hu : (e u).IsInvertible)
    (hv : (e' (φ u)).IsInvertible) (hc : (frameChangeDerivative e e' φ u).IsInvertible) :
    (fderiv ℝ φ u).IsInvertible := by
  have : fderiv ℝ φ u = e' (φ u) ∘L frameChangeDerivative e e' φ u ∘L e.coframe u := by
    ext1 w; simp [frameChangeDerivative, frame_apply_coframe_apply hu, frame_apply_coframe_apply hv]
  rw [this]
  refine hv.comp (hc.comp ?_)
  obtain ⟨M, hM⟩ := hu
  show (e u).inverse.IsInvertible
  rw [← hM, ContinuousLinearMap.inverse_equiv]; exact ⟨M.symm, rfl⟩

theorem frameChangeDerivative_comp {e e' e'' : Frame} {φ φ' : RealFourSpace → RealFourSpace} {u : RealFourSpace} (hφ : DifferentiableAt ℝ φ u)
    (hφ' : DifferentiableAt ℝ φ' (φ u)) (hv : (e' (φ u)).IsInvertible) :
    frameChangeDerivative e e'' (φ' ∘ φ) u = frameChangeDerivative e' e'' φ' (φ u) ∘L frameChangeDerivative e e' φ u := by
  ext1 w
  simp only [frameChangeDerivative, ContinuousLinearMap.comp_apply, Function.comp_apply]
  rw [fderiv_comp u hφ' hφ, ContinuousLinearMap.comp_apply, frame_apply_coframe_apply hv]

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

theorem apply_eq_of_frameRelatedGerms {Ω : Set X} {π π' : RealFourSpace → X} {e e' : ℝ → Frame} {u v : RealFourSpace}
    (h : FrameRelatedGerms Ω π π' e e' u v) : π' v = π u := by
  obtain ⟨φ, rfl, -, hπ, -⟩ := h; exact hπ.self_of_nhds

theorem frameRelatedGerms_const {Ω : Set X} {π π' : RealFourSpace → X} {e e' : ℝ → Frame} {u v : RealFourSpace}
    (h : FrameRelatedGerms Ω π π' e e' u v) (s : ℝ) : FrameRelatedGerms Ω π π' (fun _ => e s) (fun _ => e' s) u v := by
  obtain ⟨φ, a, b, c, d⟩ := h; exact ⟨φ, a, b, c, fun _ => d s⟩

theorem frameRelatedGerms_refl (LO : OrthogonalComplexStructureFacts) {Ω : Set X} {π : RealFourSpace → X} {e : ℝ → Frame} {u : RealFourSpace}
    (hu : ∀ s, (e s u).IsInvertible) : FrameRelatedGerms Ω π π e e u u := by
  refine ⟨fun x => x, rfl, Eventually.of_forall fun y => contDiffAt_id, EventuallyEq.rfl, fun s => ?_⟩
  have : frameChangeDerivative (e s) (e s) (fun x => x) u = 1 := by
    ext1 w; simp [frameChangeDerivative, coframe_apply_frame_apply (hu s)]
  rw [this]; exact LO.isOrientedOrthogonalNormalizingIf_one _

theorem frameRelatedGerms_trans (LO : OrthogonalComplexStructureFacts) {Ω : Set X} {π π' π'' : RealFourSpace → X} {e e' e'' : ℝ → Frame}
    {u v w : RealFourSpace} (h1 : FrameRelatedGerms Ω π π' e e' u v) (h2 : FrameRelatedGerms Ω π' π'' e' e'' v w)
    (hv : ∀ s, (e' s v).IsInvertible) : FrameRelatedGerms Ω π π'' e e'' u w := by
  obtain ⟨φ, rfl, hφs, hφπ, hφL⟩ := h1
  obtain ⟨φ', rfl, hφ's, hφ'π, hφ'L⟩ := h2
  have hc : ContinuousAt φ u := hφs.self_of_nhds.continuousAt
  have ht := hc.tendsto
  refine ⟨φ' ∘ φ, rfl, ?_, ?_, fun s => ?_⟩
  · filter_upwards [hφs, ht.eventually hφ's] with y h1 h2 using h2.comp y h1
  · filter_upwards [hφπ, ht.eventually hφ'π] with y h1 h2 using h2.trans h1
  · rw [frameChangeDerivative_comp (hφs.self_of_nhds.differentiableAt (by simp))
      (hφ's.self_of_nhds.differentiableAt (by simp)) (hv s)]
    have hpt : π' (φ u) = π u := hφπ.self_of_nhds
    have := hφ'L s; rw [hpt] at this
    exact LO.isOrientedOrthogonalNormalizingIf_comp this (hφL s)

end
end FrameChangeLocalDiffeomorph
end MonopoleEquations
