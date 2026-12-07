import MonopoleEquations.ThinTubeGluing.TubeCoveringRadius
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions

namespace TubeCoveringTopology

theorem exists_continuousLinearEquiv_of_injective (D : RealFourSpace →L[ℝ] RealFourSpace) (h : Function.Injective D) :
    ∃ D' : RealFourSpace ≃L[ℝ] RealFourSpace, (D' : RealFourSpace →L[ℝ] RealFourSpace) = D :=
  ⟨(LinearEquiv.ofInjectiveEndo D.toLinearMap h).toContinuousLinearEquiv, by ext; rfl⟩

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {M : CompatibleMetric B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)

theorem isOpen_tube_inter_preimage_chartSource [Fact CoverCoordinateDeckProperties] (b : Fin 𝒜.numCharts) : IsOpen (tube ρ ∩ T.coveringMap ⁻¹' (𝒜.chart b).source) :=
  T.continuousOn_coveringMap.isOpen_inter_preimage (isOpen_tube ρ) (𝒜.chart b).open_source

theorem contDiffAt_and_hasFDerivAt_equiv_chart_comp [Fact CoverCoordinateDeckProperties] (b : Fin 𝒜.numCharts) {z : RealFourSpace} (hz : z ∈ tube ρ ∩ T.coveringMap ⁻¹' (𝒜.chart b).source) :
    ContDiffAt ℝ ∞ (𝒜.chart b ∘ T.coveringMap) z ∧ ∃ D : RealFourSpace ≃L[ℝ] RealFourSpace, HasFDerivAt (𝒜.chart b ∘ T.coveringMap) (D : RealFourSpace →L[ℝ] RealFourSpace) z := by
  have hI := T.isLocalIsometry b
  have hc : ContDiffAt ℝ ∞ (𝒜.chart b ∘ T.coveringMap) z := hI.contDiffOn.contDiffAt ((isOpen_tube_inter_preimage_chartSource T b).mem_nhds hz)
  refine ⟨hc, ?_⟩
  have hd : DifferentiableAt ℝ (𝒜.chart b ∘ T.coveringMap) z := hc.differentiableAt (by simp)
  have heq := hI.fderiv_comp_frame_eq z hz
  have hinv := hI.source_smoothOn.isInvertible z hz
  have hinv' := hI.target_smoothOn.isInvertible _ (hI.mapsTo hz)
  have hinj : Function.Injective (fderiv ℝ (𝒜.chart b ∘ T.coveringMap) z) := by
    intro v w hvw
    obtain ⟨v', rfl⟩ := hinv.surjective v
    obtain ⟨w', rfl⟩ := hinv.surjective w
    have h1 : (fderiv ℝ (𝒜.chart b ∘ T.coveringMap) z ∘L branchedCoverMetric.orthonormalFrame z) v' = (fderiv ℝ (𝒜.chart b ∘ T.coveringMap) z ∘L branchedCoverMetric.orthonormalFrame z) w' := hvw
    rw [heq] at h1
    simp only [ContinuousLinearMap.comp_apply] at h1
    have h3 := hinv'.injective h1
    have h4 : ‖T.frameChange b z (v' - w')‖ = ‖v' - w'‖ := hI.norm_frameChange_apply z hz _
    rw [map_sub, h3, sub_self, norm_zero] at h4
    rw [eq_of_sub_eq_zero (norm_eq_zero.1 h4.symm)]
  obtain ⟨D, hD⟩ := exists_continuousLinearEquiv_of_injective _ hinj
  exact ⟨D, hD ▸ hd.hasFDerivAt⟩

theorem exists_openPartialHomeomorph_chart_comp [Fact CoverCoordinateDeckProperties] (b : Fin 𝒜.numCharts) {x : RealFourSpace} (hx : x ∈ tube ρ) (hb : T.coveringMap x ∈ (𝒜.chart b).source) :
    ∃ h : OpenPartialHomeomorph RealFourSpace RealFourSpace, x ∈ h.source ∧ h.source ⊆ tube ρ ∩ T.coveringMap ⁻¹' (𝒜.chart b).source ∧
      (∀ z ∈ h.source, h z = 𝒜.chart b (T.coveringMap z)) ∧ ∀ y ∈ h.target, ContDiffAt ℝ ∞ h.symm y := by
  have hS := isOpen_tube_inter_preimage_chartSource T b
  have hxS : x ∈ tube ρ ∩ T.coveringMap ⁻¹' (𝒜.chart b).source := ⟨hx, hb⟩
  obtain ⟨hc, D, hD⟩ := contDiffAt_and_hasFDerivAt_equiv_chart_comp T b hxS
  let h0 := hc.toOpenPartialHomeomorph (𝒜.chart b ∘ T.coveringMap) hD (by simp)
  let h := h0.restrOpen _ hS
  have hsrc : h.source = h0.source ∩ (tube ρ ∩ T.coveringMap ⁻¹' (𝒜.chart b).source) := h0.restrOpen_source _ hS
  have hc' : (h : RealFourSpace → RealFourSpace) = 𝒜.chart b ∘ T.coveringMap := rfl
  refine ⟨h, ?_, ?_, fun z _ => by rw [hc']; rfl, ?_⟩
  · rw [hsrc]; exact ⟨hc.mem_toOpenPartialHomeomorph_source hD (by simp), hxS⟩
  · rw [hsrc]; exact inter_subset_right
  · intro y hy
    have hzs : h.symm y ∈ h.source := h.map_target hy
    have hzS : h.symm y ∈ tube ρ ∩ T.coveringMap ⁻¹' (𝒜.chart b).source := by rw [hsrc] at hzs; exact hzs.2
    obtain ⟨hc2, D2, hD2⟩ := contDiffAt_and_hasFDerivAt_equiv_chart_comp T b hzS
    rw [← hc'] at hc2 hD2
    exact h.contDiffAt_symm hy hD2 hc2

theorem isOpen_coveringMap_image [Fact CoverCoordinateDeckProperties] {W : Set RealFourSpace} (hW : W ⊆ tube ρ) (ho : IsOpen W) : IsOpen (T.coveringMap '' W) := by
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨x, hxW, rfl⟩
  obtain ⟨b, hb⟩ := 𝒜.exists_mem_chart_source (T.coveringMap x)
  obtain ⟨h, hxs, hsub, hh, -⟩ := exists_openPartialHomeomorph_chart_comp T b (hW hxW) hb
  let h' := h.restrOpen W ho
  have hsrc : h'.source = h.source ∩ W := h.restrOpen_source W ho
  have hc : ∀ z, h' z = h z := fun z => rfl
  refine ⟨(𝒜.chart b).source ∩ 𝒜.chart b ⁻¹' h'.target, ?_, (𝒜.chart b).isOpen_inter_preimage h'.open_target, ?_⟩
  · rintro q ⟨hq, hqt⟩
    have hzs : h'.symm (𝒜.chart b q) ∈ h'.source := h'.map_target hqt
    rw [hsrc] at hzs
    refine ⟨h'.symm (𝒜.chart b q), hzs.2, ?_⟩
    have h1 : h' (h'.symm (𝒜.chart b q)) = 𝒜.chart b q := h'.right_inv hqt
    rw [hc, hh _ hzs.1] at h1
    exact (𝒜.chart b).injOn (hsub hzs.1).2 hq h1
  · refine ⟨hb, ?_⟩
    show 𝒜.chart b (T.coveringMap x) ∈ h'.target
    rw [← hh x hxs, ← hc]
    exact h'.map_source (by rw [hsrc]; exact ⟨hxs, hxW⟩)

theorem exists_smooth_local_section [Fact CoverCoordinateDeckProperties] [Fact AtlasPropertiesHold] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]
    {x : RealFourSpace} (hx : x ∈ tube ρ) :
    ∃ (W : Set RealFourSpace) (σ : X → RealFourSpace), IsOpen W ∧ x ∈ W ∧ W ⊆ tube ρ ∧ InjOn T.coveringMap W ∧ (∀ y ∈ W, σ (T.coveringMap y) = y) ∧
      ∀ a, ContDiffOn ℝ ∞ (σ ∘ (𝒜.chart a).symm) (𝒜.chartTargetOver (T.coveringMap '' W) a) := by
  obtain ⟨b, hb⟩ := 𝒜.exists_mem_chart_source (T.coveringMap x)
  obtain ⟨h, hxs, hsub, hh, hsm⟩ := exists_openPartialHomeomorph_chart_comp T b hx hb
  have hA : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  refine ⟨h.source, fun p => h.symm (𝒜.chart b p), h.open_source, hxs, fun z hz => (hsub hz).1, ?_, ?_, ?_⟩
  · intro z hz z' hz' he
    have := congrArg (𝒜.chart b) he
    rw [← hh z hz, ← hh z' hz'] at this
    exact h.injOn hz hz' this
  · intro z hz
    show h.symm (𝒜.chart b (T.coveringMap z)) = z
    rw [← hh z hz]
    exact h.left_inv hz
  · intro a y hy
    obtain ⟨hyU, z, hz, hzy⟩ := hy
    have hov : y ∈ 𝒜.overlap a b := ⟨hyU, show (𝒜.chart a).symm y ∈ (𝒜.chart b).source by rw [← hzy]; exact (hsub hz).2⟩
    have h1 : ContDiffAt ℝ ∞ (𝒜.transition a b) y := (hA.contDiffOn_transition a b).contDiffAt ((hA.isOpen_overlap a b).mem_nhds hov)
    have h2 : 𝒜.transition a b y ∈ h.target := by
      show 𝒜.chart b ((𝒜.chart a).symm y) ∈ _
      rw [← hzy, ← hh z hz]
      exact h.map_source hz
    exact ((hsm _ h2).comp y h1).contDiffWithinAt

end
end TubeCoveringTopology
end MonopoleEquations
