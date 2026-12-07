import MonopoleEquations.NeckMetricEstimates.FrameRelatedGermsLocalDiffeomorph
open scoped ContDiff Manifold Topology
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace FrameChangeLocalDiffeomorph

theorem frame_isSmoothOn {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {ι : Type} (F : LocalFrameSystem X ι)
    (i : ι) (s : ℝ) : (F.frame i s).IsSmoothOn (F.domain i) where
  isOpen := F.isOpen_domain i
  contDiffOn := by
    have := (F.contDiffOn_frame i).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x hx => (⟨mem_univ _, hx⟩ : ((s, x) : ℝ × RealFourSpace) ∈ univ ×ˢ F.domain i))
    exact this
  isInvertible := fun x hx => F.frame_isInvertible i s x hx

theorem pullbackFrame_isSmoothOn {e : Frame} {W W' : Set RealFourSpace} {φ : RealFourSpace → RealFourSpace} (he : e.IsSmoothOn W) (hW' : IsOpen W')
    (hφ : ContDiffOn ℝ ∞ φ W') (hm : MapsTo φ W' W) (hi : ∀ x ∈ W', (fderiv ℝ φ x).IsInvertible) :
    (pullbackFrame e φ).IsSmoothOn W' where
  isOpen := hW'
  contDiffOn := by
    have hd : ContDiffOn ℝ ∞ (fun y => fderiv ℝ φ y) W' := hφ.fderiv_of_isOpen hW' (by simp)
    have hinv : ContDiffOn ℝ ∞ (fun y => (fderiv ℝ φ y).inverse) W' := by
      intro x hx
      obtain ⟨L, hL⟩ := hi x hx
      have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (fderiv ℝ φ x) := by
        rw [← hL]; exact contDiffAt_map_inverse L
      exact h1.comp_contDiffWithinAt x (hd x hx)
    exact hinv.clm_comp (he.contDiffOn.comp hφ hm)
  isInvertible := fun x hx => by
    obtain ⟨L, hL⟩ := hi x hx
    show ((fderiv ℝ φ x).inverse ∘L e (φ x)).IsInvertible
    rw [← hL, ContinuousLinearMap.inverse_equiv]
    exact ContinuousLinearMap.IsInvertible.comp (⟨L.symm, rfl⟩ : (L.symm : RealFourSpace →L[ℝ] RealFourSpace).IsInvertible)
      (he.isInvertible _ (hm hx))

end FrameChangeLocalDiffeomorph

open FrameChangeLocalDiffeomorph in
theorem linkEquivalenceAdaptedLocalIsometryProperties_of_facts [Fact OrthogonalComplexStructureFacts] : LinkEquivalenceAdaptedLocalIsometryProperties := by
  have LO : OrthogonalComplexStructureFacts := Fact.out
  intro X _ _ _ ι F Ω
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i u hu; exact ⟨hu, hu, frameRelatedGerms_refl LO (fun s => F.frame_isInvertible i s u hu)⟩
  · rintro ⟨i, u⟩ ⟨j, v⟩ ⟨hu, hv, h⟩
    exact ⟨hv, hu, frameRelatedGerms_symm LO h (fun s => F.frame_isInvertible i s u hu) (fun s => F.frame_isInvertible j s v hv)⟩
  · rintro ⟨i, u⟩ ⟨j, v⟩ ⟨k, w⟩ ⟨hu, hv, h1⟩ ⟨-, hw, h2⟩
    exact ⟨hu, hw, frameRelatedGerms_trans LO h1 h2 (fun s => F.frame_isInvertible j s v hv)⟩
  · rintro ⟨i, u⟩ ⟨j, v⟩ ⟨-, -, h⟩; exact (apply_eq_of_frameRelatedGerms h).symm
  · intro s i
    exact ⟨frame_isSmoothOn F i s, fun u hu => ⟨i, u, hu, frameRelatedGerms_refl LO (fun _ => F.frame_isInvertible i s u hu)⟩⟩
  · intro s W ψ e W' h hW' hsub
    exact ⟨⟨hW', h.1.contDiffOn.mono hsub, fun x hx => h.1.isInvertible x (hsub hx)⟩, fun u hu => h.2 u (hsub hu)⟩
  · intro s W ψ e h u hu
    obtain ⟨i, v, hv, hl⟩ := h.2 u hu
    exact isLocalDiffeomorphAt_of_frameRelatedGerms LO hl (h.1.isInvertible u hu) (F.frame_isInvertible i s v hv) (F.isLocalDiffeomorphAt i v hv)
  · intro s W ψ e W' φ h hW' hφ hm hi
    refine ⟨pullbackFrame_isSmoothOn h.1 hW' hφ hm hi, fun u hu => ?_⟩
    obtain ⟨i, v, hv, hl⟩ := h.2 (φ u) (hm hu)
    refine ⟨i, v, hv, frameRelatedGerms_trans LO ?_ hl (fun _ => h.1.isInvertible _ (hm hu))⟩
    refine ⟨φ, rfl, ?_, EventuallyEq.rfl, fun _ => ?_⟩
    · filter_upwards [hW'.mem_nhds hu] with y hy using hφ.contDiffAt (hW'.mem_nhds hy)
    · have h1 := hi u hu
      have h2 := h.1.isInvertible _ (hm hu)
      have : frameChangeDerivative (pullbackFrame e φ) e φ u = 1 := by
        ext1 w; simp [frameChangeDerivative, pullbackFrame, h1.self_apply_inverse, coframe_apply_frame_apply h2]
      rw [this]; exact LO.isOrientedOrthogonalNormalizingIf_one _
  · intro s W ψ e e' h he' hO
    refine ⟨he', fun u hu => ?_⟩
    obtain ⟨i, v, hv, hl⟩ := h.2 u hu
    refine ⟨i, v, hv, frameRelatedGerms_trans LO ?_ hl (fun _ => h.1.isInvertible u hu)⟩
    refine ⟨fun x => x, rfl, Eventually.of_forall fun y => contDiffAt_id, EventuallyEq.rfl,
      fun _ => ?_⟩
    have : frameChangeDerivative e' e (fun x => x) u = e.coframe u ∘L e' u := by ext1 w; simp [frameChangeDerivative]
    rw [this]; exact hO u hu
  · intro s W ψ e he hl
    refine ⟨he, fun u hu => ?_⟩
    obtain ⟨W', ψ', e', v, hA, hv, hlk⟩ := hl u hu
    obtain ⟨i, w, hw, hl2⟩ := hA.2 v hv
    exact ⟨i, w, hw, frameRelatedGerms_trans LO hlk hl2 (fun _ => hA.1.isInvertible v hv)⟩
  · intro hC s W ψ e W' ψ' e' hA hA' u hu v hv hψ
    obtain ⟨i, x, hx, l1⟩ := hA.2 u hu
    obtain ⟨j, y, hy, l2⟩ := hA'.2 v hv
    have hxy : F.parametrization i x = F.parametrization j y := by rw [apply_eq_of_frameRelatedGerms l1, apply_eq_of_frameRelatedGerms l2, hψ]
    obtain ⟨-, -, l3⟩ := hC i j x hx y hy hxy
    have l2' := frameRelatedGerms_symm LO l2 (fun _ => hA'.1.isInvertible v hv) (fun _ => F.frame_isInvertible j s y hy)
    exact frameRelatedGerms_trans LO (frameRelatedGerms_trans LO l1 (frameRelatedGerms_const l3 s) (fun _ => F.frame_isInvertible i s x hx)) l2'
      (fun _ => F.frame_isInvertible j s y hy)

instance instFactLinkEquivalenceAdaptedLocalIsometryProperties [Fact OrthogonalComplexStructureFacts] : Fact LinkEquivalenceAdaptedLocalIsometryProperties := ⟨linkEquivalenceAdaptedLocalIsometryProperties_of_facts⟩

end MonopoleEquations
