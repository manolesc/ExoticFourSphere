import MonopoleEquations.NeckMetricEstimates.ChartPointData
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace MidRegionPositivity
open BubbleGluing

theorem complex_isInvertible_of_injective (T : ℂ →L[ℝ] ℂ) (h : Function.Injective T) : T.IsInvertible := by
  let e : ℂ ≃ₗ[ℝ] ℂ := LinearEquiv.ofInjectiveEndo T.toLinearMap h
  refine ⟨e.toContinuousLinearEquiv, ?_⟩
  ext v; rfl

theorem isSmoothNear_slice {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {F : ℝ × ℂ → B} {s : ℝ} {y : ℂ}
    (h : IsSmoothNear F (s, y)) : IsSmoothNear (fun w => F (s, w)) y := by
  have hc : Continuous fun w : ℂ => (s, w) := continuous_const.prodMk continuous_id
  have : ∀ᶠ w in 𝓝 y, ContDiffAt ℝ ∞ F (s, w) := (hc.continuousAt (x := y)).eventually h
  filter_upwards [this] with w hw
  exact hw.comp w (contDiffAt_const.prodMk contDiffAt_id)

theorem isSmoothNear_comp {E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] {F : A → B} {h : E → A} {x : E}
    (hF : IsSmoothNear F (h x)) (hh : IsSmoothNear h x) : IsSmoothNear (fun y => F (h y)) x := by
  have hc : ContinuousAt h x := (IsSmoothNearCalculus.contDiffAt_of_isSmoothNear hh).continuousAt
  filter_upwards [hh, hh.eventually_nhds.mono fun y hy => hy.self_of_nhds, hc.eventually hF.eventually_nhds] with
    y hy _ hF'
  exact hF'.self_of_nhds.comp y hy

theorem isSmoothNear_comp_realFourSpaceToComplexPair_snd {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {g : ℂ → B} {x : RealFourSpace}
    (h : IsSmoothNear g (realFourSpaceToComplexPair x).2) : IsSmoothNear (fun y : RealFourSpace => g (realFourSpaceToComplexPair y).2) x := by
  have e : (fun y : RealFourSpace => g (realFourSpaceToComplexPair y).2) = fun y => g (secondComplexCoord y) := funext fun y => by rw [realFourSpaceToComplexPair_snd_eq]
  rw [e]
  rw [realFourSpaceToComplexPair_snd_eq] at h
  exact isSmoothNear_comp h (IsSmoothNearCalculus.isSmoothNear_of_contDiff secondComplexCoord.contDiff x)

theorem ChartPointData.inj {A CB : ℝ} (d : ChartPointData A CB) (y : ℂ) (hy : y ∈ ball (0 : ℂ) 1) :
    Function.Injective (fderiv ℝ (fun w => d.holomorphicCoord (d.parameter, w)) y) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have := d.adaptedChart.norm_le_fderiv_coord d.parameter d.parameter_mem y hy v
  rw [hv, norm_zero, mul_zero] at this
  exact norm_le_zero_iff.mp this

theorem ChartPointData.isSmoothNear_kappaProfile_mul_I {A CB : ℝ} (d : ChartPointData A CB) (y : ℂ) (hy : y ∈ ball (0 : ℂ) 1) :
    IsSmoothNear (fun w => ((d.kappaProfile w : ℝ) : ℂ) * Complex.I) y := by
  filter_upwards [isOpen_ball.mem_nhds hy] with w hw
  have h1 : ContDiffAt ℝ ∞ d.kappaProfile w := d.adaptedChart.contDiffOn_shear.contDiffAt (isOpen_ball.mem_nhds hw)
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp w h1).mul contDiffAt_const

theorem ChartPointData.isRegularFibreDataAt_chartBaseData {A CB : ℝ} (d : ChartPointData A CB) (y : ℂ) (hy : y ∈ ball (0 : ℂ) 1) :
    IsRegularFibreDataAt (chartBaseData d.holomorphicCoord d.localMap d.chartDensity d.kappaProfile d.parameter) y := by
  refine ⟨isSmoothNear_slice (d.adaptedChart.jetBound.1 (d.parameter, y) ⟨d.parameter_mem, hy⟩).1, isSmoothNear_slice (d.adaptedChart.jetBound.2.2.1 (d.parameter, y) ⟨d.parameter_mem, hy⟩).1,
    complex_isInvertible_of_injective _ (d.inj y hy), fun w => d.localMap (d.parameter, w) + ((d.kappaProfile w : ℝ) : ℂ) * Complex.I, ?_,
    Filter.Eventually.of_forall fun w => rfl⟩
  exact IsSmoothNearCalculus.isSmoothNear_add (isSmoothNear_slice (d.adaptedChart.jetBound.2.1 (d.parameter, y) ⟨d.parameter_mem, hy⟩).1) (d.isSmoothNear_kappaProfile_mul_I y hy)

def ChartPointData.baseChartBubblingData {A CB : ℝ} (d : ChartPointData A CB) : BubblingData := d.bubblingData.withBaseData (chartBaseData d.holomorphicCoord d.localMap d.chartDensity d.kappaProfile d.parameter) (d.bubblingData.baseData.depth ∘ d.chartMap)

theorem ChartPointData.isSmoothNear_depth_chartMap {A CB : ℝ} (hCB : 1 ≤ CB) (d : ChartPointData A CB) : IsSmoothNear (fun y => d.bubblingData.baseData.depth (d.chartMap y)) d.point :=
  (ChartPointData.hasUniformDerivBounds_depth_chartMap hCB).1 d d.point rfl

theorem ChartPointData.isRegularPoint_of_isAdmissibleHeightDepth {A CB : ℝ} (hCB : 1 ≤ CB) (d : ChartPointData A CB) (p : ℝ) (x : RealFourSpace) (hx : (realFourSpaceToComplexPair x).2 = d.point)
    (hRg : d.bubblingData.IsAdmissibleHeightDepth p (BubblingData.height x) (d.bubblingData.baseData.depth (d.chartMap d.point))) : d.baseChartBubblingData.IsRegularPoint p 0 x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show IsRegularFibreDataAt (chartBaseData d.holomorphicCoord d.localMap d.chartDensity d.kappaProfile d.parameter) (realFourSpaceToComplexPair x).2
    rw [hx]; exact d.isRegularFibreDataAt_chartBaseData d.point d.point_mem_ball
  · show IsSmoothNear (fun y => d.bubblingData.baseData.depth (d.chartMap y)) (realFourSpaceToComplexPair x).2
    rw [hx]; exact d.isSmoothNear_depth_chartMap hCB
  · show ∀ᶠ y in 𝓝 (realFourSpaceToComplexPair x).2, 0 ≤ d.bubblingData.baseData.depth (d.chartMap y)
    rw [hx]
    filter_upwards [isOpen_ball.mem_nhds d.point_mem_ball] with y hy
    exact d.depth_chartMap_nonneg y hy
  · show d.bubblingData.IsAdmissibleHeightDepth p (BubblingData.height x) (d.bubblingData.baseData.depth (d.chartMap (realFourSpaceToComplexPair x).2))
    rw [hx]; exact hRg

theorem widthOfDepth_eq_widthOfDepth_zero (K : BubblingData) (p b : ℝ) (hL : 1 < K.gluing.depth) (hκ : 0 < K.kappa) (hA : 0 < K.constants.lengthOffset) (hb : 0 ≤ b)
    (h : K.constants.lengthOffset + b ≤ K.kappa * √K.gluing.depth) : K.widthOfDepth p b = K.widthOfDepth p 0 := by
  have hL0 : 0 < K.gluing.depth := by linarith
  have hs : 0 < √K.gluing.depth := Real.sqrt_pos.mpr hL0
  have hlog : 0 < Real.log K.gluing.depth := Real.log_pos hL
  have key : ∀ b' : ℝ, 0 ≤ b' → K.constants.lengthOffset + b' ≤ K.kappa * √K.gluing.depth →
      smoothStep (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b')) / (Real.log K.gluing.depth / 2)) = 1 := by
    intro b' hb' h'
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ (by positivity), one_mul, ← Real.log_sqrt hL0.le]
    apply Real.log_le_log hs
    rw [le_div_iff₀ (by linarith)]
    have hss : √K.gluing.depth * √K.gluing.depth = K.gluing.depth := Real.mul_self_sqrt hL0.le
    nlinarith
  unfold BubblingData.widthOfDepth
  rw [key b hb h, key 0 le_rfl (by linarith)]

theorem ofComplexCoords_zero : ofComplexCoords 0 0 = 0 := by
  ext v i; fin_cases i <;> simp [ofComplexCoords_apply]

theorem eleven_div_thirtySix_lt_exp_neg_one : (11 : ℝ) / 36 < Real.exp (-1) := by
  rw [Real.exp_neg]
  have := Real.exp_one_lt_d9
  rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
  linarith

end MidRegionPositivity
end MonopoleEquations
