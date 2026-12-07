import MonopoleEquations.ThinTubeGluing.TubeCoveringCovariantDeriv
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions

namespace TubeCoveringTopology

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {M : CompatibleMetric B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)

theorem radius_lt_two_nhds_or_lt_nhds_or_exists [Fact CoverCoordinateDeckProperties] [T2Space X] (ρ' : ℝ) (hρ' : ρ' < ρ) (p : X) :
    ({q | T.radius q < 2} ∈ 𝓝 p) ∨ ({q | ρ' < T.radius q} ∈ 𝓝 p) ∨ ∃ z ∈ tube ρ, T.coveringMap z = p ∧ 2 ≤ threeHalvesRadius z := by
  by_cases h : ∃ z ∈ tube ρ, T.coveringMap z = p
  · obtain ⟨z, hz, rfl⟩ := h
    by_cases h2 : threeHalvesRadius z < 2
    · left
      exact (isOpen_lt (continuous_radius T) continuous_const).mem_nhds (show T.radius _ < 2 by rw [radius_coveringMap T hz]; exact h2)
    · right; right
      exact ⟨z, hz, rfl, not_lt.1 h2⟩
  · push Not at h
    right; left
    exact (isOpen_lt continuous_const (continuous_radius T)).mem_nhds (show ρ' < T.radius p by rw [radius_eq_of_forall_coveringMap_ne T h]; exact hρ')

theorem localize_comp_radius_eventuallyEq_const (a : Fin 𝒜.numCharts) {y : RealFourSpace} (hy : y ∈ 𝒜.chartTarget a) (F : ℝ → ℝ) {P : ℝ → Prop} (c : ℝ)
    (hP : ∀ t, P t → F t = c) (hn : {q | P (T.radius q)} ∈ 𝓝 ((𝒜.chart a).symm y)) :
    𝒜.localize (F ∘ T.radius) a =ᶠ[𝓝 y] fun _ => c := by
  have := ((𝒜.chart a).continuousAt_symm hy).preimage_mem_nhds hn
  filter_upwards [this] with y' hy'
  show F (T.radius ((𝒜.chart a).symm y')) = c
  exact hP _ hy'

theorem exists_localize_comp_radius_eventuallyEq [Fact CoverCoordinateDeckProperties] (a : Fin 𝒜.numCharts) {y : RealFourSpace} (hy : y ∈ 𝒜.chartTarget a) {z : RealFourSpace} (hz : z ∈ tube ρ)
    (hzp : T.coveringMap z = (𝒜.chart a).symm y) (F : ℝ → ℝ) :
    ∃ h : OpenPartialHomeomorph RealFourSpace RealFourSpace, y ∈ h.target ∧ h.symm y = z ∧
      (∀ y' ∈ h.target, ContDiffAt ℝ ∞ h.symm y') ∧ 𝒜.localize (F ∘ T.radius) a =ᶠ[𝓝 y] F ∘ threeHalvesRadius ∘ h.symm := by
  have hb : T.coveringMap z ∈ (𝒜.chart a).source := by rw [hzp]; exact (𝒜.chart a).map_target hy
  obtain ⟨h, hzs, hsub, hh, hsm⟩ := exists_openPartialHomeomorph_chart_comp T a hz hb
  have hyz : h z = y := by rw [hh z hzs, hzp]; exact (𝒜.chart a).right_inv hy
  have hyt : y ∈ h.target := hyz ▸ h.map_source hzs
  refine ⟨h, hyt, by rw [← hyz]; exact h.left_inv hzs, hsm, ?_⟩
  filter_upwards [h.open_target.mem_nhds hyt] with y' hy'
  have hz's : h.symm y' ∈ h.source := h.map_target hy'
  have h1 : 𝒜.chart a (T.coveringMap (h.symm y')) = y' := by rw [← hh _ hz's]; exact h.right_inv hy'
  have h2 : (𝒜.chart a).symm y' = T.coveringMap (h.symm y') := by
    have := (𝒜.chart a).left_inv (hsub hz's).2
    rw [h1] at this
    exact this
  show F (T.radius ((𝒜.chart a).symm y')) = F (threeHalvesRadius (h.symm y'))
  rw [h2, radius_coveringMap T (hsub hz's).1]

theorem contDiffOn_localize_comp_radius [Fact CoverCoordinateDeckProperties] [T2Space X] {F : ℝ → ℝ} {ρ' : ℝ} (hF : ContDiff ℝ ∞ F) (hρ' : ρ' < ρ)
    (h2 : ∀ t ≤ 2, F t = F 0) (h3 : ∀ t ≥ ρ', F t = F ρ') (a : Fin 𝒜.numCharts) :
    ContDiffOn ℝ ∞ (𝒜.localize (F ∘ T.radius) a) (𝒜.chartTarget a) := by
  intro y hy
  refine ContDiffAt.contDiffWithinAt ?_
  rcases radius_lt_two_nhds_or_lt_nhds_or_exists T ρ' hρ' ((𝒜.chart a).symm y) with hn | hn | ⟨z, hz, hzp, hz2⟩
  · exact contDiffAt_const.congr_of_eventuallyEq
      (localize_comp_radius_eventuallyEq_const T a hy F (P := fun t => t < 2) (F 0) (fun t ht => h2 t ht.le) hn)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (localize_comp_radius_eventuallyEq_const T a hy F (P := fun t => ρ' < t) (F ρ') (fun t ht => h3 t ht.le) hn)
  · obtain ⟨h, hyt, hyz, hsm, hev⟩ := exists_localize_comp_radius_eventuallyEq T a hy hz hzp F
    have hpz : planeComplexCoord (h.symm y) ≠ 0 := by rw [hyz]; exact complexCoord_ne_zero_of_threeHalvesRadius_pos z (by linarith)
    have hs : ContDiffAt ℝ ∞ threeHalvesRadius (h.symm y) := contDiffOn_threeHalvesRadius.contDiffAt (isOpen_complexCoord_ne_zero.mem_nhds hpz)
    exact (hF.contDiffAt.comp y (hs.comp y (hsm y hyt))).congr_of_eventuallyEq hev

theorem norm_covariantDeriv_localize_comp_radius_le [Fact CoverCoordinateDeckProperties] [Fact OrthonormalFrameIsTubeBackground] [Fact LocalIsometryNaturality] [T2Space X] {F : ℝ → ℝ} {ρ' : ℝ}
    (hF : ContDiff ℝ ∞ F) (hρ' : ρ' < ρ) (h2 : ∀ t ≤ 2, F t = F 0) (h3 : ∀ t ≥ ρ', F t = F ρ')
    (a : Fin 𝒜.numCharts) {y : RealFourSpace} (hy : y ∈ 𝒜.chartTarget a) :
    ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize (F ∘ T.radius) a) y‖ ≤ |deriv F (T.radius ((𝒜.chart a).symm y))| := by
  rcases radius_lt_two_nhds_or_lt_nhds_or_exists T ρ' hρ' ((𝒜.chart a).symm y) with hn | hn | ⟨z, hz, hzp, hz2⟩
  · rw [covariantDeriv_eq_zero_of_eventuallyEq_const _ _ (localize_comp_radius_eventuallyEq_const T a hy F (P := fun t => t < 2) (F 0) (fun t ht => h2 t ht.le) hn)]
    simp
  · rw [covariantDeriv_eq_zero_of_eventuallyEq_const _ _ (localize_comp_radius_eventuallyEq_const T a hy F (P := fun t => ρ' < t) (F ρ') (fun t ht => h3 t ht.le) hn)]
    simp
  · have hb : T.coveringMap z ∈ (𝒜.chart a).source := by rw [hzp]; exact (𝒜.chart a).map_target hy
    have hzS : z ∈ tube ρ ∩ T.coveringMap ⁻¹' (𝒜.chart a).source := ⟨hz, hb⟩
    have hfz : (𝒜.chart a ∘ T.coveringMap) z = y := by
      show 𝒜.chart a (T.coveringMap z) = y
      rw [hzp]; exact (𝒜.chart a).right_inv hy
    have hdiff : DifferentiableAt ℝ (𝒜.localize (F ∘ T.radius) a) ((𝒜.chart a ∘ T.coveringMap) z) := by
      rw [hfz]
      exact ((contDiffOn_localize_comp_radius T hF hρ' h2 h3 a).contDiffAt ((𝒜.chart a).open_target.mem_nhds hy)).differentiableAt (by simp)
    have hI := T.isLocalIsometry a
    have hdc := (Fact.out : LocalIsometryNaturality).directionalDeriv_comp hI z hzS hdiff
    have hev : (fun w => 𝒜.localize (F ∘ T.radius) a ((𝒜.chart a ∘ T.coveringMap) w)) =ᶠ[𝓝 z] F ∘ threeHalvesRadius := by
      filter_upwards [(isOpen_tube_inter_preimage_chartSource T a).mem_nhds hzS] with w hw
      show F (T.radius ((𝒜.chart a).symm (𝒜.chart a (T.coveringMap w)))) = F (threeHalvesRadius w)
      rw [(𝒜.chart a).left_inv hw.2, radius_coveringMap T hw.1]
    have hpz : planeComplexCoord z ≠ 0 := complexCoord_ne_zero_of_threeHalvesRadius_pos z (by linarith)
    have hsd : DifferentiableAt ℝ threeHalvesRadius z :=
      (contDiffOn_threeHalvesRadius.contDiffAt (isOpen_complexCoord_ne_zero.mem_nhds hpz)).differentiableAt (by simp)
    have hkey : covariantDeriv branchedCoverMetric.orthonormalFrame (0 : Connection ℝ) (fun w => 𝒜.localize (F ∘ T.radius) a ((𝒜.chart a ∘ T.coveringMap) w)) z =
        pullbackTensorMap (T.frameChange a z) (1 : ℝ →L[ℝ] ℝ)
          (covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize (F ∘ T.radius) a) ((𝒜.chart a ∘ T.coveringMap) z)) := by
      ext i
      simpa [covariantDeriv, covariantDerivAlong, pullbackTensorMap] using hdc i
    have hnorm := ((Fact.out : LocalIsometryNaturality).norm_cotangentTensorMap (κ := (1 : ℝ →L[ℝ] ℝ)) (hI.norm_frameChange_apply z hzS) (fun v => by simp)).1
      (covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize (F ∘ T.radius) a) ((𝒜.chart a ∘ T.coveringMap) z))
    rw [← hkey, covariantDeriv_congr_of_eventuallyEq _ hev, covariantDeriv_comp _ F (hF.differentiable (by simp) _) hsd, norm_smul, hfz] at hnorm
    rw [← hnorm, ← hzp, radius_coveringMap T hz, Real.norm_eq_abs]
    have hds := ((Fact.out (p := OrthonormalFrameIsTubeBackground)) L ρ).norm_covariantDeriv_radius_le_one z hz (by linarith)
    exact mul_le_of_le_one_right (abs_nonneg _) hds

end
end TubeCoveringTopology
end MonopoleEquations
