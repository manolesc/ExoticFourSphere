import MonopoleEquations.CollarDepthCharts.FoldRelatedBounds
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.GeometricChartDepth
open MonopoleEquations MonopoleEquations.BubbleGluing

section
variable {a : DeformationData} {C₁ : ℝ} (ok : a.IsAdmissible C₁) (hS : ScheduleProperties a) (hH : CollarHeightSpec)
  (hN : LargeParameterInequalities a.constantData.constants.lengthOffset a.constantData.kappa a.boundConstant C₁ a.constantData.gluing.depth)
include ok hS hH hN

theorem schedule_eventually_eq_foldValue_of_isFoldRelated (s : ℝ) {x x' : RealFourSpace} (hx : x ∈ a.domainAwayFromTube) (hx' : x' ∈ a.domainAwayFromTube) (hF : IsFoldRelated a.constantData.gluing x x') :
    a.boundConstant + 1 ≤ a.constantData.baseData.depth (secondComplexCoordinate x) ∨ ∀ᶠ t in 𝓝 (BubblingData.height (a.pathGeometricChart s x)), a.schedule s t = a.foldValue s := by
  obtain ⟨h1, h2, hy⟩ := kappa_bounds_and_widthExponent_nonneg ok hS hN s
  have hD := ok.depth_estimate
  have hA : 1 ≤ a.constantData.constants.lengthOffset := ok.constant_bounds.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, hML, -, -⟩ := collarHeight_half_invTubeRadius_bounds ok hS hH hN
  have hL : 1 < a.constantData.gluing.depth := hN.1
  have hxZ : x ∈ chartCuspComplement a.constantData.gluing := hx.1.1
  have hlow := (shiftedHeight_gt_and_height_gt_of_isFoldRelated ok hS hH hN s hx hx' hF).2.2
  have hMW := lengthScale_le_widthScale hD a.stepFunctions h1 h2 hy hxZ (be := a.constantData.baseData.depth)
  have hh0 := ok.lowest_order_estimate.2.2.2 (secondComplexCoordinate x) hxZ
  have hbe0 := hh0.2.1
  have hSs := hS.2.2.2.2.2.2.2.2.2 s
  by_cases hb : a.boundConstant + 1 ≤ a.constantData.baseData.depth (secondComplexCoordinate x)
  · exact Or.inl hb
  right
  replace hb := not_le.mp hb
  by_cases hs : s < 1 / 6
  · have hp1 : DeformationData.widthParameter s = 1 := (hSs.2.2.2.1 (by linarith)).1
    have hLpos : 0 < a.constantData.gluing.depth := by linarith
    have hlog : 0 < Real.log a.constantData.gluing.depth := Real.log_pos hL
    have hApos : 0 < a.constantData.constants.lengthOffset + a.constantData.baseData.depth (secondComplexCoordinate x) := by linarith
    have hk2 : a.constantData.constants.lengthOffset + a.constantData.baseData.depth (secondComplexCoordinate x) ≤ a.constantData.kappa * √a.constantData.gluing.depth := by
      have := hN.2.2.2.1; linarith
    have hsq : √a.constantData.gluing.depth ≤ a.constantData.kappa * a.constantData.gluing.depth / (a.constantData.constants.lengthOffset + a.constantData.baseData.depth (secondComplexCoordinate x)) := by
      rw [le_div_iff₀ hApos]
      have hs0 := Real.sqrt_nonneg a.constantData.gluing.depth
      have hss := Real.mul_self_sqrt hLpos.le
      have := mul_le_mul_of_nonneg_left hk2 hs0
      nlinarith
    have hstp : smoothStep (Real.log (a.constantData.kappa * a.constantData.gluing.depth / (a.constantData.constants.lengthOffset + a.constantData.baseData.depth (secondComplexCoordinate x))) / (Real.log a.constantData.gluing.depth / 2)) = 1 := by
      apply Real.smoothTransition.one_of_one_le
      rw [le_div_iff₀ (by positivity), one_mul, ← Real.log_sqrt hLpos.le]
      exact Real.log_le_log (Real.sqrt_pos.mpr hLpos) hsq
    have hs1 : smoothStep 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
    have hMWeq : widthScale a.constantData.constants a.constantData.gluing.depth a.constantData.kappa (a.constantData.widthExponent (DeformationData.widthParameter s)) (a.constantData.baseData.depth (secondComplexCoordinate x)) =
        lengthScale a.constantData.constants a.constantData.gluing.depth * a.constantData.gluing.depth ^ 3 := by
      simp only [widthScale, BubblingData.widthExponent]
      rw [hp1, hstp, hs1, mul_one, mul_one]
      congr 1
      rw [show (3 : ℝ) * Real.log a.constantData.gluing.depth = Real.log (a.constantData.gluing.depth ^ 3) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity)]
    rw [hMWeq] at hlow
    have hL3 : 0 ≤ a.constantData.gluing.depth ^ 3 := by positivity
    have : 9 / 20 * (2 * a.constantData.gluing.depth) * a.constantData.gluing.depth ^ 3 ≤ 9 / 20 * lengthScale a.constantData.constants a.constantData.gluing.depth * a.constantData.gluing.depth ^ 3 := by
      have := mul_le_mul_of_nonneg_right hML hL3; linarith
    have hbig : a.constantData.gluing.depth ^ (7 / 2 : ℝ) < BubblingData.height (a.pathGeometricChart s x) := by linarith [hN.2.2.2.2.2.2.2.2]
    filter_upwards [Ioi_mem_nhds hbig] with t ht
    exact (hSs.2.2.1 t).2.2.1 (Or.inl ht.le)
  · have hbig : 2 * a.constantData.gluing.depth ^ (1 / 5 : ℝ) < BubblingData.height (a.pathGeometricChart s x) := by linarith [hN.2.2.2.2.2.2.2.1]
    filter_upwards [Ioi_mem_nhds hbig] with t ht
    exact (hSs.2.2.1 t).2.2.1 (Or.inr ⟨not_lt.mp hs, ht.le⟩)

theorem geometricChart_reflection_eq_foldMap_of_isFoldRelated (s : ℝ) {x x' : RealFourSpace} (hx : x ∈ a.domainAwayFromTube) (hx' : x' ∈ a.domainAwayFromTube) (hF : IsFoldRelated a.constantData.gluing x x') :
    ∀ r : ℂ → ℂ, ∀ᶠ y in 𝓝 x, a.constantData.gluing.IsReflection (secondComplexCoordinate y) (r (secondComplexCoordinate y)) →
      a.pathGeometricChart s (complexPairToRealFourSpace (-conj (realFourSpaceToComplexPair y).1, r (secondComplexCoordinate y))) = a.constantData.foldMap (DeformationData.widthParameter s) r (a.pathGeometricChart s y) := by
  obtain ⟨h1, h2, hy⟩ := kappa_bounds_and_widthExponent_nonneg ok hS hN s
  have hD := ok.depth_estimate
  obtain ⟨-, hHl, -, -, -, -⟩ := collarHeight_half_invTubeRadius_bounds ok hS hH hN
  have habs := abs_bound_of_isFoldRelated ok hS hH hN hx hx' hF
  intro r
  have hc0 : Continuous fun y : RealFourSpace => y 0 := by fun_prop
  have hx0s : |x 0| < a.constantData.gluing.depth / 1000 := habs.trans hHl
  filter_upwards [(hD a.stepFunctions a.constantData.kappa h1 h2).1.mem_nhds hx.1.1,
    (hc0.abs.tendsto x).eventually (Iio_mem_nhds hx0s)] with y' hy'Z hy'0 hR
  obtain ⟨hrZ, hrbe⟩ := ok.baseGeometry.depth_eq_of_isReflection (secondComplexCoordinate y') hy'Z (r (secondComplexCoordinate y')) hR
  set x'' : RealFourSpace := complexPairToRealFourSpace (-conj (realFourSpaceToComplexPair y').1, r (secondComplexCoordinate y')) with hx''
  have hz'' : secondComplexCoordinate x'' = r (secondComplexCoordinate y') := by
    show (realFourSpaceToComplexPair x'').2 = _; rw [hx'', realFourSpaceToComplexPair_complexPairToRealFourSpace]
  have hx''Z : x'' ∈ chartCuspComplement a.constantData.gluing := by show secondComplexCoordinate x'' ∈ a.constantData.gluing.cuspComplement; rw [hz'']; exact hrZ
  have hx''0 : x'' 0 = -y' 0 := by simp [hx'', complexPairToRealFourSpace, realFourSpaceToComplexPair]
  have hx''1 : x'' 1 = y' 1 := by simp [hx'', complexPairToRealFourSpace, realFourSpaceToComplexPair]
  have m1 := add_geometricDepth_add_half_eq_widthScale_mul (S := a.stepFunctions) hD h1 h2 hy hy'Z (abs_div_lengthScale_le_of_abs_lt ok hS hH hN hy'0)
  have m2 := add_geometricDepth_add_half_eq_widthScale_mul (S := a.stepFunctions) hD h1 h2 hy hx''Z (abs_div_lengthScale_le_of_abs_lt ok hS hH hN (by rw [hx''0, abs_neg]; exact hy'0))
  rw [hz'', hrbe, hx''0] at m2
  have key : -(a.constantData.constants.lengthOffset + geometricDepth a.constantData.constants a.constantData.gluing a.constantData.baseData.depth a.stepFunctions a.constantData.kappa (a.constantData.widthExponent (DeformationData.widthParameter s)) x'') =
      -a.constantData.oppositeHeight (DeformationData.widthParameter s) (a.pathGeometricChart s y') := by
    simp only [BubblingData.oppositeHeight]; rw [widthAt_geometricChart, baseDepth_geometricChart, height_geometricChart]
    linear_combination -(m1 + m2)
  have hΘ1 : a.pathGeometricChart s y' 1 = y' 1 := geometricChart_apply_one _ _ _ _ _ _ y'
  show geometricChart a.constantData.constants a.constantData.gluing a.constantData.baseData.depth a.stepFunctions a.constantData.kappa (a.constantData.widthExponent (DeformationData.widthParameter s)) x'' = _
  rw [geometricChart_eq, hz'', hx''1]
  simp only [BubblingData.foldMap]
  rw [← key, hΘ1, snd_realFourSpaceToComplexPair_geometricChart]
end
end MonopoleEquations.GeometricChartDepth
