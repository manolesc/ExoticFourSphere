import MonopoleEquations.ChartVolumeGradientBounds.BubbleGluingConditions
open scoped ContDiff Topology Real
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace ChartOscillation

theorem oscillation_le_of_norm_fderiv_le {f : RealFourSpace → ℝ} (hcd : ContDiffOn ℝ ∞ f (ball 0 1))
    (hder : ∀ x ∈ ball (0 : RealFourSpace) 1, ‖fderiv ℝ f x‖ ≤ 1 / 10 ^ 6) {ξ : RealFourSpace} (hξ : ξ ∈ ball (0 : RealFourSpace) 1) :
    |f ξ - f 0| ≤ 1 / 10 ^ 6 := by
  have hd : ∀ y ∈ ball (0 : RealFourSpace) 1, DifferentiableAt ℝ f y := fun y hy =>
    ((hcd.differentiableOn (by simp)) y hy).differentiableAt (isOpen_ball.mem_nhds hy)
  have h := (convex_ball (0 : RealFourSpace) 1).norm_image_sub_le_of_norm_fderiv_le hd hder
    (mem_ball_self one_pos) hξ
  rw [sub_zero] at h
  have hn : ‖ξ‖ < 1 := by simpa using hξ
  rw [← Real.norm_eq_abs]
  calc ‖f ξ - f 0‖ ≤ 1 / 10 ^ 6 * ‖ξ‖ := h
    _ ≤ 1 / 10 ^ 6 * 1 := by gcongr
    _ = 1 / 10 ^ 6 := by ring

theorem fullWidth_le_widthAt (a : DeformationData) (hL : 1 ≤ a.depth) {C₁ : ℝ} (ok : a.IsAdmissible C₁) (p : ℝ) (x : RealFourSpace) : a.constantData.fullWidth ≤ a.constantData.widthAt p x := by
  unfold BubblingData.widthAt BubblingData.widthOfDepth
  have hL' : (1 : ℝ) ≤ a.constantData.gluing.depth := hL
  have hML : 0 ≤ a.constantData.fullWidth := by
    have hA := ok.constant_bounds.2.2.2.2.2.2.2.1
    change 0 ≤ 2 * a.depth + 2 * a.lengthOffset; linarith
  have hy : 0 ≤ a.constantData.widthExponent p := by
    unfold BubblingData.widthExponent
    have := Real.log_nonneg hL'
    have := Real.smoothTransition.nonneg p
    positivity
  have he : 0 ≤ a.constantData.widthExponent p * smoothStep (Real.log (a.constantData.kappa * a.constantData.gluing.depth / (a.constantData.constants.lengthOffset + a.constantData.baseDepth x)) / (Real.log a.constantData.gluing.depth / 2)) :=
    mul_nonneg hy (Real.smoothTransition.nonneg _)
  calc a.constantData.fullWidth = a.constantData.fullWidth * 1 := by ring
    _ ≤ _ := by gcongr; exact Real.one_le_exp he

theorem smallOscillationOnCharts_of_one_le_depth (a : DeformationData) (hL : 1 ≤ a.depth) (C₁ : ℝ) (ok : a.IsAdmissible C₁) : SmallOscillationOnCharts a := by
  intro p sg x₀ kv φ e' hq ξ hξ
  obtain ⟨h0, -, hmap, -, -, -, -, -, -, hlam, -⟩ := hq
  have hU : φ ξ ∈ a.constantData.gluingRegion p := hmap hξ
  obtain ⟨hZ, hah, hXX⟩ := hU
  have hbe := ok.lowest_order_estimate.2.2.2 _ hZ
  have hA : 1 ≤ a.lengthOffset := ok.constant_bounds.2.2.2.2.2.2.2.1
  have hML := fullWidth_le_widthAt a hL ok p (φ ξ)
  have hMLe : a.constantData.fullWidth = 2 * a.depth + 2 * a.lengthOffset := rfl
  have hbe0 : 0 ≤ a.constantData.baseDepth (φ ξ) := hbe.2.1
  have hbe1 : a.constantData.baseDepth (φ ξ) ≤ a.depth / 2 := hbe.2.2.1
  have hrp : 0 ≤ a.constantData.gluing.depth ^ (1 / 20 : ℝ) := Real.rpow_nonneg (by change 0 ≤ a.depth; linarith) _
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_, hZ⟩
  · obtain ⟨hcd, -, hder⟩ := hlam i
    have := oscillation_le_of_norm_fderiv_le hcd hder hξ
    simpa [Function.comp, h0] using this
  · exact lt_of_le_of_lt hrp hah
  · show 0 < a.lengthOffset + a.constantData.baseDepth (φ ξ); linarith
  · unfold BubblingData.oppositeHeight
    unfold BubblingData.shiftedHeight at hXX
    linarith
  · linarith

end ChartOscillation

theorem smallOscillationOnChartsHolds : SmallOscillationOnChartsHolds := by
  intro c κ CB Ks C C₁
  refine ⟨1, le_rfl, fun R C₀ η θ => ?_⟩
  refine Filter.Eventually.of_forall fun R₁ => ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL a _ _ _ _ _ _ _ _ _ _ e11 ok
  exact ChartOscillation.smallOscillationOnCharts_of_one_le_depth a (e11 ▸ hL) C₁ ok

instance instFactSmallOscillationOnChartsHolds : Fact SmallOscillationOnChartsHolds := ⟨smallOscillationOnChartsHolds⟩

end MonopoleEquations.BubbleGluing
