import MonopoleEquations.ChartVolumeGradientBounds.BubbleGluingConditions
open scoped ContDiff Topology Real
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace TimeFunctionEstimates

theorem tendsto_rpow_quarter_div_self_atTop_zero : Tendsto (fun L : ℝ => L ^ (1 / 4 : ℝ) / L) atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop (y := 3 / 4) (by norm_num)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [← Real.rpow_sub_one hL.ne']; norm_num

def IsLargeEnough (A C R R₁ L : ℝ) : Prop := 1 ≤ L ∧ L ^ (1 / 4 : ℝ) / L ≤ 1 / (2 * 10 ^ 7) ∧
  |A| ≤ L / (2 * 10 ^ 7) ∧ L ^ (1 / 4 : ℝ) / L ≤ Real.exp (-(R₁ + C * (R + 3))) / π

theorem eventually_isLargeEnough (A C R R₁ : ℝ) : ∀ᶠ L in atTop, IsLargeEnough A C R R₁ L := by
  have h1 := (tendsto_order.1 tendsto_rpow_quarter_div_self_atTop_zero).2 (1 / (2 * 10 ^ 7)) (by norm_num)
  have h2 := (tendsto_order.1 tendsto_rpow_quarter_div_self_atTop_zero).2 (Real.exp (-(R₁ + C * (R + 3))) / π) (by positivity)
  filter_upwards [eventually_ge_atTop 1, h1, h2, eventually_ge_atTop (2 * 10 ^ 7 * |A|)] with L a b c d
  refine ⟨a, b.le, ?_, c.le⟩
  rw [le_div_iff₀ (by norm_num)]; linarith

theorem tan_pos_and_le_two_mul {u : ℝ} (h0 : 0 < u) (h1 : u ≤ 1) : 0 < Real.tan u ∧ Real.tan u ≤ 2 * u := by
  have hpi : (1 : ℝ) < π / 2 := by linarith [Real.pi_gt_three]
  refine ⟨Real.tan_pos_of_pos_of_lt_pi_div_two h0 (by linarith), ?_⟩
  have hc : 1 / 2 ≤ Real.cos u := by
    have := Real.one_sub_sq_div_two_le_cos (x := u); nlinarith
  have hs : Real.sin u ≤ u := Real.sin_le h0.le
  rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith)]
  nlinarith

theorem le_add_four_of_softCap_le (rm : CutoffFunctionProperties) {R q : ℝ} (h : softCap R q ≤ R + 4) : q ≤ R + 4 := by
  by_contra hq; rw [not_le] at hq
  obtain ⟨_, mono, hv⟩ := rm.cap_properties R
  have e : softCap R (min q (R + 5)) = min q (R + 5) :=
    (hv _).1 (by have := min_le_right q (R + 5); linarith)
  have h1 := mono (min_le_left q (R + 5))
  have h2 : R + 4 < min q (R + 5) := lt_min hq (by linarith)
  linarith

theorem lengthOffset_add_logConformalFactor_le (rm : CutoffFunctionProperties) (a : DeformationData) {C₁ : ℝ} (ok : a.IsAdmissible C₁) (hL : 0 < a.depth) (x : RealFourSpace)
    (h : -2 ≤ a.initialTimeFunction x) :
    a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x ≤ a.depth ^ (1 / 4 : ℝ) * Real.exp (a.constant * (a.capRadius + 4) + 1) := by
  obtain ⟨_, _, hC, _, hR, _, _, hA, _, _⟩ := ok.constant_bounds
  have hD : a.rampedLogDistance x ≤ a.capRadius + 4 := le_add_four_of_softCap_le rm (by unfold DeformationData.initialTimeFunction at h; linarith)
  unfold DeformationData.rampedLogDistance at hD
  rw [div_le_iff₀ (by linarith)] at hD
  have h2 := (rm.ramp_values (Real.log (a.depth ^ (1 / 10 : ℝ) / (a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x)))).2.2.2.1
  have h3 := (rm.ramp_values (Real.log ((a.lengthOffset + a.constantData.baseData.depth (secondComplexCoordinate x)) / a.depthThreshold))).2.2.2.1
  have h1 := (rm.ramp_values (Real.log ((a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x) / a.depth ^ (1 / 4 : ℝ)))).2.2.2.2.1
  have hP : 0 < a.depth ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hL _
  have hlog : Real.log ((a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x) / a.depth ^ (1 / 4 : ℝ)) ≤ a.constant * (a.capRadius + 4) + 1 := by
    nlinarith
  rcases le_or_gt (a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x) 0 with hy | hy
  · have := mul_pos hP (Real.exp_pos (a.constant * (a.capRadius + 4) + 1)); linarith
  · have hq : (a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x) / a.depth ^ (1 / 4 : ℝ) ≤ Real.exp (a.constant * (a.capRadius + 4) + 1) := by
      calc (a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x) / a.depth ^ (1 / 4 : ℝ)
          = Real.exp (Real.log ((a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x) / a.depth ^ (1 / 4 : ℝ))) :=
            (Real.exp_log (div_pos hy hP)).symm
        _ ≤ _ := Real.exp_le_exp.2 hlog
    calc a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x = a.depth ^ (1 / 4 : ℝ) * ((a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x) / a.depth ^ (1 / 4 : ℝ)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hq hP.le

theorem initialTimeFunction_eq_of_mem_domainAwayFromTube (rm : CutoffFunctionProperties) (a : DeformationData) {C₁ : ℝ} (ok : a.IsAdmissible C₁) (hL : 0 < a.depth) (x : RealFourSpace) (hx : x ∈ a.domainAwayFromTube)
    (h1 : a.depth ^ (1 / 10 : ℝ) ≤ a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x) (h2 : a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x ≤ a.depth ^ (1 / 4 : ℝ))
    (h3 : a.lengthOffset + a.constantData.baseData.depth (secondComplexCoordinate x) ≤ a.depthThreshold) : a.initialTimeFunction x = a.capRadius + 2 := by
  obtain ⟨hCB, _, hC, _, hR, _, _, hA, _, _⟩ := ok.constant_bounds
  have hz : secondComplexCoordinate x ∈ a.constantData.gluing.cuspComplement := hx.1.1
  have hbe : 0 ≤ a.constantData.baseData.depth (secondComplexCoordinate x) := (ok.lowest_order_estimate.2.2.2 (secondComplexCoordinate x) hz).2.1
  have hP : 0 < a.depth ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hL _
  have hQ : 0 < a.depth ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hL _
  have hy : 0 < a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x := lt_of_lt_of_le hQ h1
  have hB : 0 < a.depthThreshold := by unfold DeformationData.depthThreshold; linarith
  have r1 : ramp (Real.log ((a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x) / a.depth ^ (1 / 4 : ℝ))) = 0 :=
    (rm.ramp_values _).1 (Real.log_nonpos (div_nonneg hy.le hP.le) ((div_le_one hP).2 h2))
  have r2 : ramp (Real.log (a.depth ^ (1 / 10 : ℝ) / (a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x))) = 0 :=
    (rm.ramp_values _).1 (Real.log_nonpos (div_nonneg hQ.le hy.le) ((div_le_one hy).2 h1))
  have r3 : ramp (Real.log ((a.lengthOffset + a.constantData.baseData.depth (secondComplexCoordinate x)) / a.depthThreshold)) = 0 :=
    (rm.ramp_values _).1 (Real.log_nonpos (div_nonneg (by linarith) hB.le) ((div_le_one hB).2 h3))
  have hD : a.rampedLogDistance x = 0 := by unfold DeformationData.rampedLogDistance; rw [r1, r2, r3]; simp
  unfold DeformationData.initialTimeFunction; rw [hD, ((rm.cap_properties a.capRadius).2.2 0).1 (by linarith)]; ring

theorem radiusOffset_add_le_geometricHeight (a : DeformationData) {C₁ : ℝ} (ok : a.IsAdmissible C₁) (hn : IsLargeEnough a.lengthOffset a.constant a.capRadius a.radiusOffset a.depth) (x : RealFourSpace)
    (hah : BubblingData.height (a.pathGeometricChart 1 x) = a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x)
    (h1 : a.depth ^ (1 / 10 : ℝ) ≤ a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x) (h2 : a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x ≤ a.depth ^ (1 / 4 : ℝ)) :
    a.radiusOffset + a.constant * (a.capRadius + 3) ≤ a.geometricHeight (-1) (a.pathGeometricChart 1 x) := by
  obtain ⟨_, _, hC, _, hR, _, _, hA, _, _⟩ := ok.constant_bounds
  obtain ⟨hL1, hg1, _, hg2⟩ := hn
  have hL : 0 < a.depth := by linarith
  have s0 : smoothStep (-1) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hM : a.constantData.widthAt (-1) (a.pathGeometricChart 1 x) = 2 * a.depth + 2 * a.lengthOffset := by
    simp only [BubblingData.widthAt, BubblingData.widthOfDepth, BubblingData.widthExponent, s0, mul_zero, zero_mul, Real.exp_zero, mul_one]; rfl
  set g := a.depth ^ (1 / 4 : ℝ) / a.depth with hgdef
  have hQ : 0 < a.depth ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hL _
  have hy : 0 < a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x := lt_of_lt_of_le hQ h1
  have hg0 : 0 ≤ g := div_nonneg (Real.rpow_pos_of_pos hL _).le hL.le
  have hgL : a.depth ^ (1 / 4 : ℝ) = g * a.depth := by rw [hgdef]; field_simp
  have hyg : a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x ≤ g * a.depth := hgL ▸ h2
  unfold DeformationData.geometricHeight; rw [hah, hM]
  set u := π * (a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x) / (2 * (2 * a.depth + 2 * a.lengthOffset)) with hu
  have hden : 0 < 2 * (2 * a.depth + 2 * a.lengthOffset) := by linarith
  have hu0 : 0 < u := div_pos (mul_pos Real.pi_pos hy) hden
  have hu1 : u ≤ π / 4 * g := by
    rw [hu, div_le_iff₀ hden]
    nlinarith [mul_le_mul_of_nonneg_left hyg Real.pi_pos.le, mul_nonneg (mul_nonneg Real.pi_pos.le hg0) (by linarith : (0:ℝ) ≤ a.lengthOffset)]
  have hpi4 : π < 4 := Real.pi_lt_four
  have hu1' : u ≤ 1 := by nlinarith
  obtain ⟨ht0, ht1⟩ := tan_pos_and_le_two_mul hu0 hu1'
  have hK : π * g ≤ Real.exp (-(a.radiusOffset + a.constant * (a.capRadius + 3))) := by
    rw [le_div_iff₀ Real.pi_pos] at hg2; linarith
  have ht2 : Real.tan u ≤ Real.exp (-(a.radiusOffset + a.constant * (a.capRadius + 3))) := by nlinarith
  have := Real.log_le_log ht0 ht2
  rw [Real.log_exp] at this
  linarith

theorem terminalTimeFunction_eq_of_mem_domainAwayFromTube (rm : CutoffFunctionProperties) (a : DeformationData) {C₁ : ℝ} (ok : a.IsAdmissible C₁) (th : DepthMapProperties a) (hn : IsLargeEnough a.lengthOffset a.constant a.capRadius a.radiusOffset a.depth)
    (x : RealFourSpace) (hx : x ∈ a.domainAwayFromTube)
    (h1 : a.depth ^ (1 / 10 : ℝ) ≤ a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x) (h2 : a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x ≤ a.depth ^ (1 / 4 : ℝ)) :
    a.terminalTimeFunction x = a.capRadius + 2 := by
  obtain ⟨_, _, hC, _, hR, _, _, hA, _, _⟩ := ok.constant_bounds
  obtain ⟨hL1, hg1, hAL, _⟩ := id hn
  have hL : 0 < a.depth := by linarith
  have hP : a.depth ^ (1 / 4 : ℝ) ≤ a.depth / (2 * 10 ^ 7) := by
    have := (div_le_iff₀ hL).1 hg1; linarith
  have hlam : logConformalFactor a.constantData.constants a.constantData.gluing x ≤ a.depth / 10 ^ 7 := by
    have := le_abs_self a.lengthOffset; have := neg_abs_le a.lengthOffset; linarith
  have hah := ((th 1).1 x hx).2.2.2.1 (Or.inl hlam)
  have hG := radiusOffset_add_le_geometricHeight a ok hn x hah h1 h2
  have hT := ((rm.timeProfile_properties a hC hR).2.2.2.2 (a.radius x)).2.2.2.2.1
  unfold DeformationData.terminalTimeFunction; apply hT
  unfold DeformationData.radius
  split_ifs with hS
  · have him := Complex.abs_im_le_norm
      (⟨a.constantData.stripCoord (a.deformationTime + 1) hS.choose.1 hS.choose.2 x, a.geometricHeight (-1) (a.pathGeometricChart 1 x)⟩ : ℂ)
    have := le_abs_self (a.geometricHeight (-1) (a.pathGeometricChart 1 x))
    unfold DeformationData.defaultRadius
    simp only at him
    linarith
  · linarith

end TimeFunctionEstimates

open TimeFunctionEstimates in
theorem timeFunctionLocalizationHolds_of_geometricChart [Fact CutoffFunctionProperties] [Fact GeometricChartPropertiesHold] : TimeFunctionLocalizationHolds := by
  have rm : CutoffFunctionProperties := Fact.out
  have hN := HoldsForAdmissibleData.of_eventually_large (N := fun c _ _ _ C _ R _ _ _ R₁ L => IsLargeEnough c.lengthOffset C R R₁ L)
    (fun c _ _ _ C _ R _ _ _ => Eventually.of_forall fun R₁ => eventually_isLargeEnough c.lengthOffset C R R₁)
  have h := (Fact.out : GeometricChartPropertiesHold).and_const hN
  refine h.mono fun a C' C₁ hC' ok hP => ?_
  obtain ⟨th, _, _, hn⟩ := hP
  have hL : 0 < a.depth := by linarith [hn.1]
  intro x hx
  refine ⟨lengthOffset_add_logConformalFactor_le rm a ok hL x, fun h1 h2 h3 => ⟨initialTimeFunction_eq_of_mem_domainAwayFromTube rm a ok hL x hx h1 h2 h3,
    terminalTimeFunction_eq_of_mem_domainAwayFromTube rm a ok th hn x hx h1 h2⟩, hC'⟩

instance instFactLocalizationHolds [Fact CutoffFunctionProperties] [Fact GeometricChartPropertiesHold] : Fact TimeFunctionLocalizationHolds := ⟨timeFunctionLocalizationHolds_of_geometricChart⟩

end MonopoleEquations.BubbleGluing
