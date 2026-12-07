import MonopoleEquations.LinearizationLimits.GaugeActionConvergence
import MonopoleEquations.LinearizationLimits.ScaledBumpIntegralBound
open scoped ContDiff Topology Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ScaledBumpFunction
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}
  [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]

theorem isContinuous_norm_covariantDeriv_sq [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] (hA : 𝒜.IsAdmissible) (M : CompatibleMetric B) {h : X → ℝ}
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h) :
    𝒜.IsContinuous (fun a x => ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize h a) x‖ ^ 2) := by
  have hC := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)
  have hN := (@Fact.out HasMetricConnectionCalculus _) M.frameGeometry
  have capi := hN.2.2 (TransitionCocycle.trivial 𝒜 ℝ) 0 (TransitionCocycle.trivial 𝒜 ℝ) 0 hC.trivial_isOrthogonalCocycle hN.2.1
  have hs : (TransitionCocycle.trivial 𝒜 ℝ).IsSmoothSection (𝒜.localize h) := hC.trivial_isSmoothSection_iff.2 ⟨hA.isSmooth_localize hh, hA.isCompatible_localize h⟩
  have hcs := capi.isSmoothSection_covariantDeriv hs
  have hT := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry) ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry)
  exact (hT.isSmooth_norm_sq (hC.cotangentTensor_isOrthogonalCocycle hC.trivial_isOrthogonalCocycle) hcs).2.1

theorem exists_smooth_cutoff_integral_le [MeasurableSpace X] [BorelSpace X] [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus]
    [Fact IntegralPropertiesHold] (M : CompatibleMetric B) (p : X) {O : Set X} (hO : IsOpen O) (hpO : p ∈ O) {η : ℝ} (hη : 0 < η) :
    ∃ (h : X → ℝ) (N Z : Set X), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h ∧ (∀ q, 0 ≤ h q ∧ h q ≤ 1) ∧
      IsOpen N ∧ p ∈ N ∧ (∀ q ∈ N, h q = 1) ∧ N ⊆ Z ∧ Z ⊆ O ∧ (∀ q ∉ Z, h q = 0) ∧
      M.frameGeometry.integral (𝒜.localize h) ≤ η ∧
      M.frameGeometry.integral (fun a x => ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize h a) x‖ ^ 2) ≤ η := by
  have hA : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hG : M.frameGeometry.IntegralProperties := (@Fact.out IntegralPropertiesHold _) M.frameGeometry
  have hC := (@Fact.out HasSmoothSectionCalculus _) M.frameGeometry (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)
  set a := 𝒜.chartIndex p
  have hpa : p ∈ (𝒜.chart a).source := hA.mem_chart_chartIndex_source p
  set x := 𝒜.chart a p
  have hO' : IsOpen (𝒜.chart a '' (O ∩ (𝒜.chart a).source)) :=
    (𝒜.chart a).isOpen_image_of_subset_source (hO.inter (𝒜.chart a).open_source) inter_subset_right
  have hx : x ∈ 𝒜.chart a '' (O ∩ (𝒜.chart a).source) := ⟨p, ⟨hpO, hpa⟩, rfl⟩
  obtain ⟨R0, hR0, hball⟩ := Metric.isOpen_iff.1 hO' x hx
  have hR : 0 < R0 / 2 := by linarith
  have hcb : closedBall x (R0 / 2) ⊆ 𝒜.chart a '' (O ∩ (𝒜.chart a).source) :=
    (closedBall_subset_ball (by linarith)).trans hball
  have himU : 𝒜.chart a '' (O ∩ (𝒜.chart a).source) ⊆ 𝒜.chartTarget a := by
    rintro _ ⟨z, hz, rfl⟩; exact (𝒜.chart a).map_source hz.2
  obtain ⟨ρ, hρ, hρR, hI1, hI2⟩ := exists_radius_integral_scaledBump_le (M.frame a) (M.frame_isSmoothOn a) hR (hcb.trans himU) hη
  set K := closedBall x (2 * ρ)
  have hKR : K ⊆ closedBall x (R0 / 2) := closedBall_subset_closedBall hρR
  have hKU : K ⊆ 𝒜.chartTarget a := hKR.trans (hcb.trans himU)
  have hKc : IsCompact K := isCompact_closedBall x _
  obtain ⟨sf, hs, hsa, hs0⟩ := hC.exists_isSmoothSection_extend_zero hC.trivial_isOrthogonalCocycle a (u := scaledBump ρ x) (K := K)
    (contDiff_scaledBump ρ x).contDiffOn hKc hKU
    (fun y _ hy => scaledBump_eq_zero_of_two_mul_le_dist hρ (by rw [mem_closedBall, not_le] at hy; exact hy.le))
  obtain ⟨hsm, hsf⟩ := hC.trivial_isSmoothSection_iff.1 hs
  set h := 𝒜.globalize sf
  set Z := (𝒜.chart a).symm '' K
  have hZc : IsCompact Z := hKc.image_of_continuousOn ((𝒜.chart a).continuousOn_symm.mono hKU)
  have hsrc : ∀ q ∈ (𝒜.chart a).source, h q = scaledBump ρ x (𝒜.chart a q) := fun q hq => by
    show 𝒜.globalize sf q = _
    rw [hA.globalize_eq_apply_chart hsf a q hq]; exact hsa ((𝒜.chart a).map_source hq)
  have hzero : ∀ q ∉ Z, h q = 0 := fun q hq => by
    show sf (𝒜.chartIndex q) (𝒜.chart (𝒜.chartIndex q) q) = 0
    refine hs0 _ _ ((𝒜.chart _).map_source (hA.mem_chart_chartIndex_source q)) ?_
    rwa [(𝒜.chart _).left_inv (hA.mem_chart_chartIndex_source q)]
  have hZsrc : Z ⊆ (𝒜.chart a).source := by
    rintro _ ⟨y, hy, rfl⟩; exact (𝒜.chart a).map_target (hKU hy)
  have hZO : Z ⊆ O := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hcb (hKR hy)
    rw [(𝒜.chart a).left_inv hz.2]; exact hz.1
  have hsmooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h := hA.contMDiff_globalize hsf hsm
  have hlocU : ∀ y ∈ 𝒜.chartTarget a, 𝒜.localize h a y = scaledBump ρ x y := fun y hy => by
    show h ((𝒜.chart a).symm y) = _
    rw [hsrc _ ((𝒜.chart a).map_target hy), (𝒜.chart a).right_inv hy]
  refine ⟨h, (𝒜.chart a).source ∩ 𝒜.chart a ⁻¹' ball x ρ, Z, hsmooth, ?_,
    (𝒜.chart a).isOpen_inter_preimage isOpen_ball, ⟨hpa, mem_ball_self hρ⟩, ?_, ?_, hZO, hzero, ?_, ?_⟩
  · intro q
    by_cases hq : q ∈ Z
    · rw [hsrc q (hZsrc hq)]; exact ⟨scaledBump_nonneg _ _ _, scaledBump_le_one _ _ _⟩
    · rw [hzero q hq]; exact ⟨le_rfl, zero_le_one⟩
  · rintro q ⟨hq, hqb⟩
    rw [hsrc q hq]; exact scaledBump_eq_one_of_dist_le hρ (mem_ball.1 hqb).le
  · rintro q ⟨hq, hqb⟩
    refine ⟨𝒜.chart a q, ?_, (𝒜.chart a).left_inv hq⟩
    exact closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hqb)
  · have hcf : 𝒜.IsContinuous (𝒜.localize h) := hA.continuous_localize hsmooth.continuous
    rw [hG.int_eq_setIntegral_chart_of_isCompact a hcf hKc hKU (fun q hq => by rw [hA.globalize_localize]; exact hzero q hq)]
    refine le_trans (le_of_eq ?_) hI1
    refine setIntegral_congr_fun (hA.isOpen_chartTarget a).measurableSet fun y hy => ?_
    show 𝒜.localize h a y * (M.frame a).volumeDensity y = scaledBump ρ x y * (M.frame a).volumeDensity y
    rw [hlocU y hy]
  · have hcf := isContinuous_norm_covariantDeriv_sq hA M hsmooth
    have hZcl : IsOpen Zᶜ := hZc.isClosed.isOpen_compl
    rw [hG.int_eq_setIntegral_chart_of_isCompact a hcf hKc hKU ?_]
    · refine le_trans (le_of_eq ?_) hI2
      refine setIntegral_congr_fun (hA.isOpen_chartTarget a).measurableSet fun y hy => ?_
      have hev : 𝒜.localize h a =ᶠ[𝓝 y] scaledBump ρ x := by
        filter_upwards [(hA.isOpen_chartTarget a).mem_nhds hy] with z hz using hlocU z hz
      show ‖covariantDeriv (M.frame a) 0 (𝒜.localize h a) y‖ ^ 2 * (M.frame a).volumeDensity y = _
      rw [covariantDeriv_zero_congr_of_eventuallyEq _ hev]
    · intro q hq
      show ‖covariantDeriv (M.frame (𝒜.chartIndex q)) 0 (𝒜.localize h (𝒜.chartIndex q)) (𝒜.chart (𝒜.chartIndex q) q)‖ ^ 2 = 0
      have hmem := hA.mem_chart_chartIndex_source q
      have hev : 𝒜.localize h (𝒜.chartIndex q) =ᶠ[𝓝 (𝒜.chart (𝒜.chartIndex q) q)] fun _ => 0 := by
        have hct := (𝒜.chart (𝒜.chartIndex q)).continuousAt_symm ((𝒜.chart _).map_source hmem)
        have h1 : (𝒜.chart (𝒜.chartIndex q)).symm (𝒜.chart (𝒜.chartIndex q) q) ∈ Zᶜ := by
          rw [(𝒜.chart _).left_inv hmem]; exact hq
        filter_upwards [hct.preimage_mem_nhds (hZcl.mem_nhds h1)] with z hz using hzero _ hz
      rw [covariantDeriv_zero_eq_zero_of_eventuallyEq_zero _ hev, norm_zero]; ring

end ScaledBumpFunction
end MonopoleEquations
