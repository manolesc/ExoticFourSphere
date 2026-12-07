import MonopoleEquations.NeckMetricEstimates.FrameRelatedGerms
open scoped ContDiff Manifold Topology
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace FrameChangeLocalDiffeomorph

theorem isLocalDiffeomorphAt_congr {M N : Type} [TopologicalSpace M] [ChartedSpace RealFourSpace M] [TopologicalSpace N]
    [ChartedSpace RealFourSpace N] {f g : M → N} {x : M}
    (h : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ g x) (he : f =ᶠ[𝓝 x] g) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ f x := by
  obtain ⟨Φ, hx, heq⟩ := h
  obtain ⟨O, hOs, hO, hxO⟩ := mem_nhds_iff.1 he
  let Φ' : PartialDiffeomorph (𝓡 4) (𝓡 4) M N ∞ :=
    { toPartialEquiv := Φ.toPartialEquiv.restr O
      open_source := Φ.open_source.inter hO
      open_target := Φ.toOpenPartialHomeomorph.continuousOn_symm.isOpen_inter_preimage
        Φ.open_target hO
      contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono inter_subset_left
      contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left }
  refine ⟨Φ', ⟨hx, hxO⟩, fun y hy => ?_⟩
  rw [hOs hy.2]; exact heq hy.1

theorem isLocalDiffeomorphAt_of_fderiv_isInvertible {φ : RealFourSpace → RealFourSpace} {u : RealFourSpace} (hφ : IsSmoothNear φ u) (hd : (fderiv ℝ φ u).IsInvertible) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ φ u :=
  FourManifoldQuotient.LocalDiffeomorphCriterion.isLocalDiffeomorphAt_of_bijective_fderiv φ u hφ (bijective_of_isInvertible hd)

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

theorem frameRelatedGerms_symm (LO : OrthogonalComplexStructureFacts) {Ω : Set X} {π π' : RealFourSpace → X} {e e' : ℝ → Frame} {u v : RealFourSpace}
    (h : FrameRelatedGerms Ω π π' e e' u v) (hu : ∀ s, (e s u).IsInvertible) (hv : ∀ s, (e' s v).IsInvertible) :
    FrameRelatedGerms Ω π' π e' e v u := by
  obtain ⟨φ, rfl, hφs, hφπ, hφL⟩ := h
  have hd : (fderiv ℝ φ u).IsInvertible := fderiv_isInvertible_of_frameChangeDerivative (hu 0) (hv 0) (LO.isOrientedOrthogonalNormalizingIf_inverse (hφL 0)).1
  have hld := isLocalDiffeomorphAt_of_fderiv_isInvertible hφs hd
  set Ψ := hld.localInverse with hΨ
  have hsrc : φ u ∈ Ψ.source := hld.localInverse_mem_source
  have hleft : Ψ (φ u) = u := hld.localInverse_left_inv hld.localInverse_mem_target
  have hcd : ContDiffOn ℝ ∞ Ψ Ψ.source := contMDiffOn_iff_contDiffOn.1 hld.localInverse_contMDiffOn
  have hsm : IsSmoothNear (fun y => Ψ y) (φ u) := by
    filter_upwards [Ψ.open_source.mem_nhds hsrc] with y hy using
      hcd.contDiffAt (Ψ.open_source.mem_nhds hy)
  have hψd : DifferentiableAt ℝ (fun y => Ψ y) (φ u) :=
    hsm.self_of_nhds.differentiableAt (by simp)
  have hφd : DifferentiableAt ℝ φ u := hφs.self_of_nhds.differentiableAt (by simp)
  have ht : Tendsto (fun y => Ψ y) (𝓝 (φ u)) (𝓝 u) := by
    have := hψd.continuousAt.tendsto; rwa [hleft] at this
  have h1 : fderiv ℝ (fun y => Ψ y) (φ u) ∘L fderiv ℝ φ u = .id ℝ RealFourSpace := by
    have hcomp : ((fun y => Ψ y) ∘ φ) =ᶠ[𝓝 u] id := hld.localInverse_eventuallyEq_left
    have := hcomp.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp u hψd hφd, fderiv_id] at this
    exact this
  have h2 : fderiv ℝ φ u ∘L fderiv ℝ (fun y => Ψ y) (φ u) = .id ℝ RealFourSpace := by
    have hcomp : (φ ∘ fun y => Ψ y) =ᶠ[𝓝 (φ u)] id := hld.localInverse_eventuallyEq_right
    have := hcomp.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp (φ u) (by rw [hleft]; exact hφd) hψd, fderiv_id, hleft] at this
    exact this
  have h1' : ∀ w, fderiv ℝ (fun y => Ψ y) (φ u) (fderiv ℝ φ u w) = w := fun w =>
    congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L w) h1
  have h2' : ∀ w, fderiv ℝ φ u (fderiv ℝ (fun y => Ψ y) (φ u) w) = w := fun w =>
    congrArg (fun L : RealFourSpace →L[ℝ] RealFourSpace => L w) h2
  refine ⟨fun y => Ψ y, hleft, hsm, ?_, fun s => ?_⟩
  · filter_upwards [Ψ.open_source.mem_nhds hsrc, ht.eventually hφπ] with y hy h
    show π (Ψ y) = π' y
    rw [← h]; show π' (φ (Ψ y)) = π' y; rw [hld.localInverse_right_inv hy]
  · have hinv : (frameChangeDerivative (e s) (e' s) φ u).inverse = frameChangeDerivative (e' s) (e s) (fun y => Ψ y) (φ u) := by
      apply ContinuousLinearMap.inverse_eq
      · ext1 w; simp [frameChangeDerivative, hleft, frame_apply_coframe_apply (hu s), coframe_apply_frame_apply (hv s), h2']
      · ext1 w; simp [frameChangeDerivative, hleft, coframe_apply_frame_apply (hu s), frame_apply_coframe_apply (hv s), h1']
    have hpt : π' (φ u) = π u := hφπ.self_of_nhds
    rw [← hinv, hpt]
    exact (LO.isOrientedOrthogonalNormalizingIf_inverse (hφL s)).2

theorem isLocalDiffeomorphAt_of_frameRelatedGerms [IsManifold (𝓡 4) ∞ X] (LO : OrthogonalComplexStructureFacts) {Ω : Set X} {π π' : RealFourSpace → X}
    {e e' : ℝ → Frame} {u v : RealFourSpace}
    (h : FrameRelatedGerms Ω π π' e e' u v) (hu : (e 0 u).IsInvertible) (hv : (e' 0 v).IsInvertible)
    (hπ' : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ π' v) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ π u := by
  obtain ⟨φ, rfl, hφs, hφπ, hφL⟩ := h
  have hd : (fderiv ℝ φ u).IsInvertible := fderiv_isInvertible_of_frameChangeDerivative hu hv (LO.isOrientedOrthogonalNormalizingIf_inverse (hφL 0)).1
  exact isLocalDiffeomorphAt_congr ((isLocalDiffeomorphAt_of_fderiv_isInvertible hφs hd).comp (K := 𝓡 4) (P := X) hπ') hφπ.symm

end
end FrameChangeLocalDiffeomorph
end MonopoleEquations
