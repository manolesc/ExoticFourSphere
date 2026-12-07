import MonopoleEquations.NeckMetricEstimates.MidRegionDerivativeCongruence
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace MidRegionPositivity
open BubbleGluing

variable {A CB : ℝ}

theorem continuous_realFourSpaceToComplexPair_snd : Continuous fun y : RealFourSpace => (realFourSpaceToComplexPair y).2 := by
  have : (fun y : RealFourSpace => (realFourSpaceToComplexPair y).2) = fun y => secondComplexCoord y := funext realFourSpaceToComplexPair_snd_eq
  rw [this]; exact secondComplexCoord.continuous

theorem complexPairToRealFourSpace_apply_zero (a b : ℂ) : complexPairToRealFourSpace (a, b) 0 = a.re := by simp [complexPairToRealFourSpace]

theorem ChartPointData.coframeComplexSecondDeriv_height_eq_re_localMap [Fact CoframeComplexSecondDerivCalculus] (d : ChartPointData A CB) (x : RealFourSpace) (hx : (realFourSpaceToComplexPair x).2 = d.point) (ph0 : ℂ → ℂ)
    (hph0 : IsSmoothNear ph0 (realFourSpaceToComplexPair x).2)
    (hα : ∀ᶠ y in 𝓝 (realFourSpaceToComplexPair x).2, (chartBaseData d.holomorphicCoord d.localMap d.chartDensity d.kappaProfile d.parameter).phaseDifferential y = fderiv ℝ ph0 y)
    (hprim : IsCoordinatePrimitive (d.baseChartBubblingData.coframe 0) (fun y => complexPairToRealFourSpace ((realFourSpaceToComplexPair y).1 + ph0 (realFourSpaceToComplexPair y).2, (d.baseChartBubblingData.baseData.baseData 0).coord (realFourSpaceToComplexPair y).2)) x) :
    coframeComplexSecondDeriv (d.baseChartBubblingData.coframe 0) BubblingData.height x = coframeComplexSecondDeriv (d.baseChartBubblingData.coframe 0) (fun y => (d.localMap (d.parameter, (realFourSpaceToComplexPair y).2)).re) x := by
  set Φ : RealFourSpace → RealFourSpace := fun y => complexPairToRealFourSpace ((realFourSpaceToComplexPair y).1 + ph0 (realFourSpaceToComplexPair y).2, (d.baseChartBubblingData.baseData.baseData 0).coord (realFourSpaceToComplexPair y).2) with hΦ
  let ut : RealFourSpace → ℝ := fun w => -(w 0)
  have hut : ut = fun y => 0 + (-(EuclideanSpace.proj (0 : Fin 4) : RealFourSpace →L[ℝ] ℝ)) y := by
    funext w; simp [ut]
  have smut : IsSmoothNear ut (Φ x) := by
    rw [hut]; exact IsSmoothNearCalculus.isSmoothNear_of_contDiff (contDiff_const.add (ContinuousLinearMap.contDiff _)) _
  have e : BubblingData.height = fun y => (fun y => ut (Φ y)) y + (fun y => (ph0 (realFourSpaceToComplexPair y).2).re) y := by
    funext y
    simp only [BubblingData.height, ut, hΦ, complexPairToRealFourSpace_apply_zero, Complex.add_re]
    show -(y 0) = -(y 0 + (ph0 (realFourSpaceToComplexPair y).2).re) + (ph0 (realFourSpaceToComplexPair y).2).re
    ring
  have sm1 : IsSmoothNear (fun y => ut (Φ y)) x := isSmoothNear_comp smut hprim.1
  have smRe : IsSmoothNear (fun y => (ph0 (realFourSpaceToComplexPair y).2).re) x :=
    isSmoothNear_comp_realFourSpaceToComplexPair_snd (IsSmoothNearCalculus.isSmoothNear_continuousLinearMap_comp hph0 Complex.reCLM)
  rw [e, (Fact.out : CoframeComplexSecondDerivCalculus).map_add hprim sm1 smRe]
  have h1 : coframeComplexSecondDeriv (d.baseChartBubblingData.coframe 0) (fun y => ut (Φ y)) x = 0 := by
    have := ((Fact.out : CoframeComplexSecondDerivCalculus).eq_complexSecondDeriv_of_eventuallyEq_comp hprim smut (Filter.EventuallyEq.refl _ _)).1.self_of_nhds.1
    rw [show (fun y => ut (Φ y)) = ut ∘ Φ from rfl, this, hut, complexSecondDerivCalculus_holds.complexSecondDeriv_const_add_linear]
  rw [h1, zero_add]
  apply coframeComplexSecondDeriv_congr_fderiv
  rw [hx] at hph0 hα
  exact eventually_fderiv_comp_snd_eq_of_eventually (eventually_fderiv_re_eq_re_localMap d ph0 hph0 hα) x hx

theorem ChartPointData.sq_norm_div_le_inner_coframeComplexSecondDeriv_chartDensity [Fact CoframeComplexSecondDerivCalculus] (hCB : 1 ≤ CB) (d : ChartPointData A CB) (x : RealFourSpace) (hx : (realFourSpaceToComplexPair x).2 = d.point) (ph0 : ℂ → ℂ)
    (hprim : IsCoordinatePrimitive (d.baseChartBubblingData.coframe 0) (fun y => complexPairToRealFourSpace ((realFourSpaceToComplexPair y).1 + ph0 (realFourSpaceToComplexPair y).2, (d.baseChartBubblingData.baseData.baseData 0).coord (realFourSpaceToComplexPair y).2)) x)
    (v : RealFourSpace) : ‖secondComplexCoord v‖ ^ 2 / (2 * CB) ≤ ⟪coframeComplexSecondDeriv (d.baseChartBubblingData.coframe 0) (fun y => d.chartDensity (d.parameter, (realFourSpaceToComplexPair y).2)) x v, v⟫ := by
  set Φ : RealFourSpace → RealFourSpace := fun y => complexPairToRealFourSpace ((realFourSpaceToComplexPair y).1 + ph0 (realFourSpaceToComplexPair y).2, (d.baseChartBubblingData.baseData.baseData 0).coord (realFourSpaceToComplexPair y).2) with hΦ
  obtain ⟨Ut, hUt, hev, hlap⟩ := d.adaptedChart.divGrad_density_ge_inv d.parameter d.parameter_mem d.point d.point_mem_ball
  have hΦx : (realFourSpaceToComplexPair (Φ x)).2 = d.holomorphicCoord (d.parameter, d.point) := by
    simp only [hΦ, realFourSpaceToComplexPair_complexPairToRealFourSpace, hx]; rfl
  let ut : RealFourSpace → ℝ := fun w => Ut (realFourSpaceToComplexPair w).2
  have smut : IsSmoothNear ut (Φ x) := isSmoothNear_comp_realFourSpaceToComplexPair_snd (by rw [hΦx]; exact hUt)
  have hev' : (fun y => d.chartDensity (d.parameter, (realFourSpaceToComplexPair y).2)) =ᶠ[𝓝 x] fun y => ut (Φ y) := by
    have hc := continuous_realFourSpaceToComplexPair_snd.continuousAt (x := x)
    have hev2 : ∀ᶠ w in 𝓝 (realFourSpaceToComplexPair x).2, d.chartDensity (d.parameter, w) = Ut (d.holomorphicCoord (d.parameter, w)) := by rw [hx]; exact hev
    filter_upwards [hc.eventually hev2] with y hy
    simp only [ut, hΦ, realFourSpaceToComplexPair_complexPairToRealFourSpace]
    exact hy
  have h1 := ((Fact.out : CoframeComplexSecondDerivCalculus).eq_complexSecondDeriv_of_eventuallyEq_comp hprim smut hev').1.self_of_nhds.1
  rw [h1]
  have h2 := (holomorphicMapCalculus_holds.inner_complexSecondDeriv_coord_eq_traceSecondDeriv (g := Ut) (x := Φ x)).2 (by rw [hΦx]; exact hUt) v
  rw [show (fun y => Ut (realFourSpaceToComplexPair y).2) = ut from rfl] at h2
  rw [h2, hΦx, realFourSpaceToComplexPair_snd_eq]
  have hCB0 : 0 < CB := by linarith
  have e2 : ‖secondComplexCoord v‖ ^ 2 / (2 * CB) = CB⁻¹ / 2 * ‖secondComplexCoord v‖ ^ 2 := by field_simp
  rw [e2]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

end MidRegionPositivity
end MonopoleEquations
