import MonopoleEquations.NeckMetricEstimates.ChartBaseBubblingData
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace MidRegionPositivity
open BubbleGluing

variable {A CB : ℝ}

theorem ChartPointData.eventually_mem_ball_zero_one (d : ChartPointData A CB) (x : RealFourSpace) (hx : (realFourSpaceToComplexPair x).2 = d.point) :
    ∀ᶠ y in 𝓝 x, (realFourSpaceToComplexPair y).2 ∈ ball (0 : ℂ) 1 := by
  have hc : Continuous fun y : RealFourSpace => (realFourSpaceToComplexPair y).2 := by
    have : (fun y : RealFourSpace => (realFourSpaceToComplexPair y).2) = fun y => secondComplexCoord y := funext realFourSpaceToComplexPair_snd_eq
    rw [this]; exact secondComplexCoord.continuous
  have := hc.continuousAt (x := x) (isOpen_ball.mem_nhds (hx ▸ d.point_mem_ball))
  exact this

theorem ChartPointData.eventually_baseDepth_nonneg_and_le (hCB : 1 ≤ CB) (d : ChartPointData A CB) (x : RealFourSpace) (hx : (realFourSpaceToComplexPair x).2 = d.point) :
    ∀ᶠ y in 𝓝 x, 0 ≤ d.baseChartBubblingData.baseDepth y ∧ d.baseChartBubblingData.baseDepth y ≤ 11 * (A + CB) := by
  have hsm : IsSmoothNear (fun y : RealFourSpace => d.bubblingData.baseData.depth (d.chartMap (realFourSpaceToComplexPair y).2)) x := isSmoothNear_comp_realFourSpaceToComplexPair_snd (by rw [hx]; exact d.isSmoothNear_depth_chartMap hCB)
  have hc : ContinuousAt (fun y : RealFourSpace => d.bubblingData.baseData.depth (d.chartMap (realFourSpaceToComplexPair y).2)) x :=
    (IsSmoothNearCalculus.contDiffAt_of_isSmoothNear hsm).continuousAt
  have hlt : d.bubblingData.baseData.depth (d.chartMap (realFourSpaceToComplexPair x).2) < 11 * (A + CB) := by
    rw [hx]; have := d.depth_chartMap_point_le; have := d.one_le_lengthOffset; linarith
  filter_upwards [d.eventually_mem_ball_zero_one x hx, hc.eventually_lt continuousAt_const hlt] with y hy h2
  exact ⟨d.depth_chartMap_nonneg _ hy, h2.le⟩

theorem ChartPointData.interpolationWeight_eq_one (hCB : 1 ≤ CB) (d : ChartPointData A CB) (p : ℝ) (x : RealFourSpace) (hx : (realFourSpaceToComplexPair x).2 = d.point)
    (hκ : 0 < d.bubblingData.kappa) (hL1 : 1 < d.bubblingData.gluing.depth) (hroot : 36 * (A + CB) ≤ d.bubblingData.kappa * √d.bubblingData.gluing.depth) :
    d.baseChartBubblingData.interpolationWeight p x = 1 := by
  have hb := (d.eventually_baseDepth_nonneg_and_le hCB x hx).self_of_nhds
  have hA := d.one_le_lengthOffset
  have hs : 0 < √d.bubblingData.gluing.depth := Real.sqrt_pos.mpr (by linarith)
  have hden : 0 < d.bubblingData.kappa * √d.bubblingData.gluing.depth := mul_pos hκ hs
  have hnum : 0 < d.bubblingData.constants.lengthOffset + d.baseChartBubblingData.baseDepth x := by rw [d.constants_lengthOffset_eq]; linarith [hb.1]
  have hbx : d.baseChartBubblingData.baseDepth x ≤ 10 * (A + CB) := by
    show d.bubblingData.baseData.depth (d.chartMap (realFourSpaceToComplexPair x).2) ≤ _; rw [hx]; exact d.depth_chartMap_point_le
  have hr : (d.bubblingData.constants.lengthOffset + d.baseChartBubblingData.baseDepth x) / (d.bubblingData.kappa * √d.bubblingData.gluing.depth) ≤ 11 / 36 := by
    rw [div_le_iff₀ hden, d.constants_lengthOffset_eq]; linarith [hb.2]
  have hlog : Real.log ((d.bubblingData.constants.lengthOffset + d.baseChartBubblingData.baseDepth x) / (d.bubblingData.kappa * √d.bubblingData.gluing.depth)) + 1 ≤ 0 := by
    have := (Real.log_le_iff_le_exp (div_pos hnum hden)).mpr (hr.trans eleven_div_thirtySix_lt_exp_neg_one.le)
    linarith
  have h0 : smoothStep (Real.log ((d.baseChartBubblingData.constants.lengthOffset + d.baseChartBubblingData.baseDepth x) / (d.baseChartBubblingData.kappa * √d.baseChartBubblingData.gluing.depth)) + 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos hlog
  simp only [BubblingData.interpolationWeight, BubblingData.neckCutoff, BubblingData.depthCutoff, h0]
  ring

theorem ChartPointData.fderiv_widthAt_eq_zero (hCB : 1 ≤ CB) (d : ChartPointData A CB) (p : ℝ) (x : RealFourSpace) (hx : (realFourSpaceToComplexPair x).2 = d.point)
    (hκ : 0 < d.bubblingData.kappa) (hL1 : 1 < d.bubblingData.gluing.depth) (hroot : 36 * (A + CB) ≤ d.bubblingData.kappa * √d.bubblingData.gluing.depth) :
    fderiv ℝ (d.baseChartBubblingData.widthAt p) x = 0 := by
  have hA := d.one_le_lengthOffset
  have he : d.baseChartBubblingData.widthAt p =ᶠ[𝓝 x] fun _ => d.bubblingData.widthOfDepth p 0 := by
    filter_upwards [d.eventually_baseDepth_nonneg_and_le hCB x hx] with y hy
    show d.bubblingData.widthOfDepth p (d.baseChartBubblingData.baseDepth y) = d.bubblingData.widthOfDepth p 0
    apply widthOfDepth_eq_widthOfDepth_zero d.bubblingData p _ hL1 hκ (by rw [d.constants_lengthOffset_eq]; linarith) hy.1
    rw [d.constants_lengthOffset_eq]; linarith [hy.2]
  rw [he.fderiv_eq]; simp

theorem ChartPointData.widthShiftedCoframe_eq_coframe (hCB : 1 ≤ CB) (d : ChartPointData A CB) (p : ℝ) (x : RealFourSpace) (hx : (realFourSpaceToComplexPair x).2 = d.point)
    (hκ : 0 < d.bubblingData.kappa) (hL1 : 1 < d.bubblingData.gluing.depth) (hroot : 36 * (A + CB) ≤ d.bubblingData.kappa * √d.bubblingData.gluing.depth) :
    d.baseChartBubblingData.widthShiftedCoframe p 0 x = d.baseChartBubblingData.coframe 0 x := by
  unfold BubblingData.widthShiftedCoframe
  rw [d.fderiv_widthAt_eq_zero hCB p x hx hκ hL1 hroot, smul_zero, ContinuousLinearMap.comp_zero, ofComplexCoords_zero, add_zero]

theorem ChartPointData.blendedMetricMatrix_eq_complexSecondDerivMatrix (hCB : 1 ≤ CB) (d : ChartPointData A CB) (p : ℝ) (x : RealFourSpace) (hx : (realFourSpaceToComplexPair x).2 = d.point)
    (hκ : 0 < d.bubblingData.kappa) (hL1 : 1 < d.bubblingData.gluing.depth) (hroot : 36 * (A + CB) ≤ d.bubblingData.kappa * √d.bubblingData.gluing.depth) :
    d.baseChartBubblingData.blendedMetricMatrix p 0 x = d.baseChartBubblingData.complexSecondDerivMatrix p 0 x := by
  unfold BubblingData.blendedMetricMatrix
  rw [d.interpolationWeight_eq_one hCB p x hx hκ hL1 hroot]
  simp

def ChartPointData.boundedCoframe (d : ChartPointData A CB) : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace) := fun y => shearCoframe 0 (fderiv ℝ (fun w => d.holomorphicCoord (d.parameter, w)) (realFourSpaceToComplexPair y).2)

theorem ChartPointData.baseChartBubblingData_coframe_zero_eq (d : ChartPointData A CB) : d.baseChartBubblingData.coframe 0 = fun y =>
    shearCoframe ((chartBaseData d.holomorphicCoord d.localMap d.chartDensity d.kappaProfile d.parameter).phaseDifferential (realFourSpaceToComplexPair y).2) (fderiv ℝ (fun w => d.holomorphicCoord (d.parameter, w)) (realFourSpaceToComplexPair y).2) := rfl

theorem ChartPointData.coframeComplexSecondDeriv_and_coframeDeriv_eq_boundedCoframe (d : ChartPointData A CB) (x : RealFourSpace) (hx : (realFourSpaceToComplexPair x).2 = d.point) (g : ℂ → ℝ) :
    coframeComplexSecondDeriv (d.baseChartBubblingData.coframe 0) (fun y => g (realFourSpaceToComplexPair y).2) x = coframeComplexSecondDeriv d.boundedCoframe (fun y => g (realFourSpaceToComplexPair y).2) x ∧
    coframeDeriv (d.baseChartBubblingData.coframe 0) (fun y => g (realFourSpaceToComplexPair y).2) x = coframeDeriv d.boundedCoframe (fun y => g (realFourSpaceToComplexPair y).2) x := by
  have hθ : IsFirstPlaneInvariant (d.baseChartBubblingData.coframe 0) := by
    rw [d.baseChartBubblingData_coframe_zero_eq]
    exact isFirstPlaneInvariant_comp_snd (fun w => shearCoframe ((chartBaseData d.holomorphicCoord d.localMap d.chartDensity d.kappaProfile d.parameter).phaseDifferential w) (fderiv ℝ (fun w => d.holomorphicCoord (d.parameter, w)) w))
  have hu : IsFirstPlaneInvariant (fun y => g (realFourSpaceToComplexPair y).2) := isFirstPlaneInvariant_comp_snd g
  have h2 : ∀ y, (realFourSpaceToComplexPair y).2 ∈ ball (0 : ℂ) 1 → ∀ w,
      secondComplexCoord ((d.baseChartBubblingData.coframe 0 y).inverse w) = secondComplexCoord ((d.boundedCoframe y).inverse w) := by
    intro y hy w
    rw [d.baseChartBubblingData_coframe_zero_eq]
    exact secondComplexCoord_shearCoframe_inverse_eq _ 0 _ (d.inj _ hy) w
  refine ⟨coframeComplexSecondDeriv_congr hθ hu x ?_ (h2 x (hx ▸ d.point_mem_ball)), coframeDeriv_congr hu x (h2 x (hx ▸ d.point_mem_ball))⟩
  filter_upwards [d.eventually_mem_ball_zero_one x hx] with y hy
  exact coframeDeriv_congr hu y (h2 y hy)

theorem ChartPointData.boundedCoframe_derivs_apply_eq_zero_of_secondComplexCoord_eq_zero (d : ChartPointData A CB) (x : RealFourSpace) (hx : (realFourSpaceToComplexPair x).2 = d.point) (g : ℂ → ℝ) (t : RealFourSpace) (ht : secondComplexCoord t = 0) :
    coframeComplexSecondDeriv d.boundedCoframe (fun y => g (realFourSpaceToComplexPair y).2) x t = 0 ∧ coframeDeriv d.boundedCoframe (fun y => g (realFourSpaceToComplexPair y).2) x t = 0 := by
  have hθ : IsFirstPlaneInvariant d.boundedCoframe := isFirstPlaneInvariant_comp_snd (fun w => shearCoframe 0 (fderiv ℝ (fun w => d.holomorphicCoord (d.parameter, w)) w))
  have hu : IsFirstPlaneInvariant (fun y => g (realFourSpaceToComplexPair y).2) := isFirstPlaneInvariant_comp_snd g
  have hi : ∀ t, secondComplexCoord t = 0 → (d.boundedCoframe x).inverse t = t := by
    intro t ht
    exact shearCoframe_inverse_apply_of_secondComplexCoord_eq_zero 0 _ (d.inj _ (hx ▸ d.point_mem_ball)) t ht
  refine ⟨coframeComplexSecondDeriv_apply_eq_zero hθ hu x hi t ht, ?_⟩
  simp only [coframeDeriv, ContinuousLinearMap.comp_apply, hi t ht]
  exact fderiv_apply_eq_zero_of_translation_invariant _ t x (hu.apply_add_smul t ht)

theorem abs_apply_le_norm_mul_norm_secondComplexCoord (l : RealFourSpace →L[ℝ] ℝ) (hk : ∀ t, secondComplexCoord t = 0 → l t = 0) (v : RealFourSpace) : |l v| ≤ ‖l‖ * ‖secondComplexCoord v‖ := by
  have e : l v = l (projSecondPlane v) := by
    conv_lhs => rw [← projFirstPlane_add_projSecondPlane v]
    rw [map_add, hk _ (secondComplexCoord_projFirstPlane v), zero_add]
  rw [e, ← norm_projSecondPlane, ← Real.norm_eq_abs]
  exact l.le_opNorm _

theorem abs_inner_apply_self_le_norm_mul_sq_secondComplexCoord (L : RealFourSpace →L[ℝ] RealFourSpace) (hsym : ∀ v w, ⟪L v, w⟫ = ⟪v, L w⟫) (hk : ∀ t, secondComplexCoord t = 0 → L t = 0)
    (v : RealFourSpace) : |⟪L v, v⟫| ≤ ‖L‖ * ‖secondComplexCoord v‖ ^ 2 := by
  have e1 : L v = L (projSecondPlane v) := by
    conv_lhs => rw [← projFirstPlane_add_projSecondPlane v]
    rw [map_add, hk _ (secondComplexCoord_projFirstPlane v), zero_add]
  have e2 : ⟪L v, v⟫ = ⟪L (projSecondPlane v), projSecondPlane v⟫ := by
    rw [e1]
    have hv := projFirstPlane_add_projSecondPlane v
    calc ⟪L (projSecondPlane v), v⟫ = ⟪L (projSecondPlane v), projFirstPlane v + projSecondPlane v⟫ := by rw [hv]
      _ = ⟪L (projSecondPlane v), projSecondPlane v⟫ := by
        rw [inner_add_right, hsym (projSecondPlane v) (projFirstPlane v), hk _ (secondComplexCoord_projFirstPlane v), inner_zero_right, zero_add]
  rw [e2, ← norm_projSecondPlane]
  calc |⟪L (projSecondPlane v), projSecondPlane v⟫| ≤ ‖L (projSecondPlane v)‖ * ‖projSecondPlane v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖L‖ * ‖projSecondPlane v‖ * ‖projSecondPlane v‖ := mul_le_mul_of_nonneg_right (L.le_opNorm _) (norm_nonneg _)
    _ = ‖L‖ * ‖projSecondPlane v‖ ^ 2 := by ring

end MidRegionPositivity
end MonopoleEquations
