import MonopoleEquations.NeckMetricEstimates.ShearCoframeBounds
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace MidRegionPositivity
open BubbleGluing

theorem hasUniformDerivBounds_slice {ι B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] (F : ι → ℝ × ℂ → B) (s : ι → ℝ)
    (z : ι → ℂ) (h : HasUniformDerivBounds 2 (fun i => ({(s i, z i)} : Set (ℝ × ℂ))) 1 F) :
    HasUniformDerivBounds 2 (fun i => ({z i} : Set ℂ)) 1 (fun i y => F i (s i, y)) := by
  let h' : ι → ℂ → ℝ × ℂ := fun i y => (s i, 0) + ContinuousLinearMap.inr ℝ ℝ ℂ y
  have hmaps : ∀ i, MapsTo (h' i) ({z i} : Set ℂ) {(s i, z i)} := by
    intro i y hy
    simp only [mem_singleton_iff] at hy ⊢
    subst hy
    simp [h']
  have hsm : ∀ i, ∀ y ∈ ({z i} : Set ℂ), IsSmoothNear (h' i) y := fun i y _ =>
    IsSmoothNearCalculus.isSmoothNear_of_contDiff (contDiff_const.add (ContinuousLinearMap.inr ℝ ℝ ℂ).contDiff) y
  have hder : HasUniformDerivBounds 1 (fun i => ({z i} : Set ℂ)) 1 (fun i => fderiv ℝ (h' i)) := by
    have : (fun i => fderiv ℝ (h' i)) = fun _ _ => ContinuousLinearMap.inr ℝ ℝ ℂ := by
      funext i y
      simp only [h']
      rw [fderiv_const_add, ContinuousLinearMap.fderiv]
    rw [this]
    exact HasUniformDerivBounds.const 1 _ 1 (fun _ => ContinuousLinearMap.inr ℝ ℝ ℂ) ⟨‖ContinuousLinearMap.inr ℝ ℝ ℂ‖,
      fun _ => by simp⟩ (fun _ => zero_le_one)
  have := (uniformDerivBoundsClosedUnderComp_holds 1 (fun i => ({z i} : Set ℂ)) 1).1 _ F h' h hmaps hsm hder
  refine HasUniformDerivBounds.congr_eventuallyEq this fun i y _ => Filter.Eventually.of_forall fun w => ?_
  simp [h']

theorem hasUniformDerivBounds_of_jetBoundedOn {ι E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup B]
    [NormedSpace ℝ B] (F : ι → E → B) (T : ι → Set E) (p : ι → E) (C : ℝ)
    (h : ∀ i, JetBoundedOn 15 C (T i) (F i)) (hp : ∀ i, p i ∈ T i) (hC : 0 ≤ C) :
    HasUniformDerivBounds 2 (fun i => ({p i} : Set E)) 1 F := by
  refine ⟨fun i y hy => ?_, C, hC, fun i y hy j hj => ?_⟩
  · rw [mem_singleton_iff] at hy; subst hy; exact (h i (p i) (hp i)).1
  · rw [mem_singleton_iff] at hy; subst hy
    simp only [Pi.one_apply, mul_one]; exact (h i (p i) (hp i)).2 j (by omega)

structure ChartPointData (A CB : ℝ) where
  bubblingData : BubblingData
  initialParameter : ℝ
  parameterWindow : Set ℝ
  chartCenter : ℂ
  slope : ℝ
  chartMap : ℂ → ℂ
  holomorphicCoord : ℝ × ℂ → ℂ
  localMap : ℝ × ℂ → ℂ
  chartDensity : ℝ × ℂ → ℝ
  chartDepth : ℝ × ℂ → ℝ
  kappaProfile : ℂ → ℝ
  parameter : ℝ
  point : ℂ
  adaptedChart : AdaptedChart bubblingData.constants bubblingData.gluing bubblingData.baseData CB initialParameter parameterWindow chartCenter slope chartMap holomorphicCoord localMap chartDensity chartDepth kappaProfile
  constants_lengthOffset_eq : bubblingData.constants.lengthOffset = A
  one_le_lengthOffset : 1 ≤ A
  parameter_mem : parameter ∈ parameterWindow
  point_mem_ball : point ∈ ball (0 : ℂ) 1
  depth_nonneg_of_mem_cuspComplement : ∀ w ∈ bubblingData.gluing.cuspComplement, 0 ≤ bubblingData.baseData.depth w
  depth_chartMap_point_le : bubblingData.baseData.depth (chartMap point) ≤ 10 * (A + CB)

theorem ChartPointData.hasUniformDerivBounds_holomorphicCoord {A CB : ℝ} (hCB : 1 ≤ CB) :
    HasUniformDerivBounds 2 (fun d : ChartPointData A CB => ({d.point} : Set ℂ)) 1 (fun d y => d.holomorphicCoord (d.parameter, y)) :=
  hasUniformDerivBounds_slice (fun d : ChartPointData A CB => d.holomorphicCoord) (fun d => d.parameter) (fun d => d.point)
    (hasUniformDerivBounds_of_jetBoundedOn _ (fun d : ChartPointData A CB => d.parameterWindow ×ˢ ball 0 1) (fun d => (d.parameter, d.point)) CB (fun d => d.adaptedChart.jetBound.1)
      (fun d => ⟨d.parameter_mem, d.point_mem_ball⟩) (by linarith))

theorem ChartPointData.inv_mul_norm_le_norm_fderiv_holomorphicCoord {A CB : ℝ} (hCB : 1 ≤ CB) (d : ChartPointData A CB) (v : ℂ) :
    CB⁻¹ * ‖v‖ ≤ ‖fderiv ℝ (fun y => d.holomorphicCoord (d.parameter, y)) d.point v‖ := by
  have h := d.adaptedChart.norm_le_fderiv_coord d.parameter d.parameter_mem d.point d.point_mem_ball v
  rw [inv_mul_le_iff₀ (by linarith)]
  exact h

theorem ChartPointData.hasUniformDerivBounds_re_localMap {A CB : ℝ} (hCB : 1 ≤ CB) :
    HasUniformDerivBounds 2 (fun d : ChartPointData A CB => ({d.point} : Set ℂ)) 1 (fun d y => (d.localMap (d.parameter, y)).re) := by
  have := hasUniformDerivBounds_slice (fun d : ChartPointData A CB => d.localMap) (fun d => d.parameter) (fun d => d.point)
    (hasUniformDerivBounds_of_jetBoundedOn _ (fun d : ChartPointData A CB => d.parameterWindow ×ˢ ball 0 1) (fun d => (d.parameter, d.point)) CB (fun d => d.adaptedChart.jetBound.2.1)
      (fun d => ⟨d.parameter_mem, d.point_mem_ball⟩) (by linarith))
  exact HasUniformDerivBounds.continuousLinearMap_comp Complex.reCLM this

theorem exists_norm_coframeComplexSecondDeriv_re_localMap_le [Fact CoframeComplexSecondDerivCalculus] (A CB : ℝ) (hCB : 1 ≤ CB) : ∃ C, ∀ d : ChartPointData A CB, ∀ x : RealFourSpace, (realFourSpaceToComplexPair x).2 = d.point →
    ‖coframeComplexSecondDeriv (fun y => shearCoframe 0 (fderiv ℝ (fun w => d.holomorphicCoord (d.parameter, w)) (realFourSpaceToComplexPair y).2))
      (fun y => (d.localMap (d.parameter, (realFourSpaceToComplexPair y).2)).re) x‖ ≤ C ∧
    ‖coframeDeriv (fun y => shearCoframe 0 (fderiv ℝ (fun w => d.holomorphicCoord (d.parameter, w)) (realFourSpaceToComplexPair y).2))
      (fun y => (d.localMap (d.parameter, (realFourSpaceToComplexPair y).2)).re) x‖ ≤ C :=
  exists_bound_coframeComplexSecondDeriv_coframeDeriv (fun d : ChartPointData A CB => fun y => d.holomorphicCoord (d.parameter, y)) (fun d y => (d.localMap (d.parameter, y)).re) (fun d => d.point) CB⁻¹
    (by positivity) (ChartPointData.hasUniformDerivBounds_holomorphicCoord hCB) (ChartPointData.inv_mul_norm_le_norm_fderiv_holomorphicCoord hCB) (ChartPointData.hasUniformDerivBounds_re_localMap hCB)

theorem ChartPointData.depth_chartMap_nonneg {A CB : ℝ} (d : ChartPointData A CB) (y : ℂ) (hy : y ∈ ball (0 : ℂ) 1) : 0 ≤ d.bubblingData.baseData.depth (d.chartMap y) :=
  d.depth_nonneg_of_mem_cuspComplement _ (d.adaptedChart.mapsTo_ball hy)

theorem ChartPointData.depth_chartCenter_nonneg {A CB : ℝ} (d : ChartPointData A CB) : 0 ≤ d.bubblingData.baseData.depth d.chartCenter := by
  have := d.depth_chartMap_nonneg 0 (mem_ball_self one_pos)
  rwa [d.adaptedChart.map_zero] at this

theorem ChartPointData.lengthOffset_add_depth_chartCenter_le {A CB : ℝ} (d : ChartPointData A CB) :
    A + d.bubblingData.baseData.depth d.chartCenter ≤ Real.exp CB * (11 * A + 10 * CB) := by
  have hj := (d.adaptedChart.logDepth_jetBound.1 d.point d.point_mem_ball).2 0 (by omega)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, d.constants_lengthOffset_eq] at hj
  have h1 := d.depth_chartMap_nonneg d.point d.point_mem_ball
  have h0 := d.depth_chartCenter_nonneg
  have hA := d.one_le_lengthOffset
  have hlt : Real.log (A + d.bubblingData.baseData.depth d.chartCenter) ≤ Real.log (A + d.bubblingData.baseData.depth (d.chartMap d.point)) + CB := by
    have := neg_abs_le (Real.log (A + d.bubblingData.baseData.depth (d.chartMap d.point)) - Real.log (A + d.bubblingData.baseData.depth d.chartCenter))
    linarith
  have := Real.exp_le_exp.mpr hlt
  rw [Real.exp_log (by linarith), Real.exp_add, Real.exp_log (by linarith)] at this
  have hb := d.depth_chartMap_point_le
  have hpos := Real.exp_pos CB
  nlinarith

theorem ChartPointData.hasUniformDerivBounds_depth_chartMap {A CB : ℝ} (hCB : 1 ≤ CB) :
    HasUniformDerivBounds 2 (fun d : ChartPointData A CB => ({d.point} : Set ℂ)) 1 (fun d y => d.bubblingData.baseData.depth (d.chartMap y)) := by
  let S : ChartPointData A CB → Set ℂ := fun d => {d.point}
  let lb : ChartPointData A CB → ℂ → ℝ := fun d ξ =>
    Real.log (d.bubblingData.constants.lengthOffset + d.bubblingData.baseData.depth (d.chartMap ξ)) - Real.log (d.bubblingData.constants.lengthOffset + d.bubblingData.baseData.depth d.chartCenter)
  have hlb : HasUniformDerivBounds 2 S 1 lb := hasUniformDerivBounds_of_jetBoundedOn lb (fun _ => ball 0 1) (fun d => d.point) CB (fun d => d.adaptedChart.logDepth_jetBound.1)
    (fun d => d.point_mem_ball) (by linarith)
  have he := (uniformDerivBoundsSpecialFunctions_holds 2 S (fun _ => 1) 1 one_pos).2.1 lb hlb
  have hs := HasUniformDerivBounds.smul (fun d : ChartPointData A CB => d.bubblingData.constants.lengthOffset + d.bubblingData.baseData.depth d.chartCenter) he
  have hm : HasUniformDerivBounds 2 S 1 (fun d ξ => (d.bubblingData.constants.lengthOffset + d.bubblingData.baseData.depth d.chartCenter) • Real.exp (lb d ξ)) := by
    refine HasUniformDerivBounds.mono 1 2 S hs le_rfl (fun _ => subset_rfl)
      ⟨Real.exp CB * (11 * |A| + 10 * CB), mul_nonneg (Real.exp_pos _).le (by linarith [abs_nonneg A]), fun d _ => ?_⟩
    have h0 := d.depth_chartCenter_nonneg
    have hA := d.one_le_lengthOffset
    simp only [Pi.one_apply, mul_one, d.constants_lengthOffset_eq]
    rw [abs_of_nonneg (by linarith)]
    refine d.lengthOffset_add_depth_chartCenter_le.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    linarith [le_abs_self A]
  have hc := HasUniformDerivBounds.const 2 S 1 (fun d : ChartPointData A CB => d.bubblingData.constants.lengthOffset) ⟨A, fun d => by
    simp [d.constants_lengthOffset_eq, abs_of_nonneg (show (0 : ℝ) ≤ A by linarith [d.one_le_lengthOffset])]⟩ (fun _ => zero_le_one)
  have hd := HasUniformDerivBounds.sub hm hc
  refine HasUniformDerivBounds.congr_eventuallyEq hd fun d y hy => ?_
  simp only [mem_singleton_iff] at hy
  subst hy
  filter_upwards [isOpen_ball.mem_nhds d.point_mem_ball] with ξ hξ
  have h1 := d.depth_chartMap_nonneg ξ hξ
  have h0 := d.depth_chartCenter_nonneg
  have hA := d.one_le_lengthOffset
  simp only [lb, smul_eq_mul, d.constants_lengthOffset_eq]
  rw [Real.exp_sub, Real.exp_log (by linarith), Real.exp_log (by linarith)]
  field_simp
  ring

theorem exists_norm_coframeComplexSecondDeriv_depth_le [Fact CoframeComplexSecondDerivCalculus] (A CB : ℝ) (hCB : 1 ≤ CB) : ∃ C, ∀ d : ChartPointData A CB, ∀ x : RealFourSpace, (realFourSpaceToComplexPair x).2 = d.point →
    ‖coframeComplexSecondDeriv (fun y => shearCoframe 0 (fderiv ℝ (fun w => d.holomorphicCoord (d.parameter, w)) (realFourSpaceToComplexPair y).2))
      (fun y => d.bubblingData.baseData.depth (d.chartMap (realFourSpaceToComplexPair y).2)) x‖ ≤ C ∧
    ‖coframeDeriv (fun y => shearCoframe 0 (fderiv ℝ (fun w => d.holomorphicCoord (d.parameter, w)) (realFourSpaceToComplexPair y).2))
      (fun y => d.bubblingData.baseData.depth (d.chartMap (realFourSpaceToComplexPair y).2)) x‖ ≤ C :=
  exists_bound_coframeComplexSecondDeriv_coframeDeriv (fun d : ChartPointData A CB => fun y => d.holomorphicCoord (d.parameter, y)) (fun d y => d.bubblingData.baseData.depth (d.chartMap y)) (fun d => d.point) CB⁻¹
    (by positivity) (ChartPointData.hasUniformDerivBounds_holomorphicCoord hCB) (ChartPointData.inv_mul_norm_le_norm_fderiv_holomorphicCoord hCB) (ChartPointData.hasUniformDerivBounds_depth_chartMap hCB)

end MidRegionPositivity
end MonopoleEquations
